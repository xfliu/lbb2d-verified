#!/usr/bin/env python
"""
lbb2d_polygon_pipeline.py  --  FLOATING POINT (NOT CERTIFIED) evaluation of the 2D inf-sup (LBB)
constant of the divergence on a simple polygon, via the multiplier identity in the Bergman space.

    kappa = sup_{f in A2_0} |int f^2| / int |f|^2 ,     beta^2 = (1 - kappa)/2 .

Upper estimate of kappa (lower estimate of beta): steps (1)-(7) of the method specification
  (1) piecewise-linear multiplier m (reflection multiplier of the nearest edge; optimised nodal values
      at the corner fans and on medial-axis nodes), w_T = 1 - dm/dzbar per triangle;
  (2) passive / active split (every boundary-touching triangle is passive);
  (3),(4) Taylor polynomial of degree p at shared centres, remainder with the theta^(p+2) lemma;
  (5) weight c = kappa0 - |w_T| (passive), kappa0 (active);
  (6) Taylor-coefficient functionals, exact disk representers N^-1 psi (z-a)^n, improved by subtracting
      d(chi)/dz (chi continuous P1 or P2 finite elements, zero on the boundary) and a constant; Gram matrix R
      in the 1/c inner product;
  (7) test  lambda + eps <= 1  where  Q(R_up alpha) <= lambda alpha^* R_up alpha.
Lower estimate of kappa (upper estimate of beta): Rayleigh-Ritz on mean-zero holomorphic trial functions
(polynomials plus corner singular functions).

Everything is double precision.  Disk representers are integrated over fine triangles by a Gauss rule
(exact only on triangles not cut by the circle), sparse solves and eigenvalue computations are not enclosed.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = os.environ.get('LBB_THREADS', '1')   # oversubscribed BLAS/OpenMP threads are extremely slow on a shared machine
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spla, scipy.linalg as sla
import time, json, sys
from numpy.polynomial.legendre import leggauss
from scipy.spatial import Delaunay, cKDTree

try:
    from sksparse.cholmod import cho_factor as _cholmod
    HAVE_CHOLMOD = True
except Exception:
    HAVE_CHOLMOD = False

# ----------------------------------------------------------------------------------------------------
# polygon
# ----------------------------------------------------------------------------------------------------
class Poly:
    """simple polygon, vertices as complex numbers (stored counter-clockwise)"""
    def __init__(self, verts):
        V = np.asarray(verts, dtype=complex)
        a = 0.5*np.sum((V.conj()*np.roll(V, -1)).imag)
        if a < 0: V = V[::-1].copy(); a = -a
        self.V, self.n, self.area = V, len(V), a
        self.Vn = np.roll(V, -1); self.L = np.abs(self.Vn - V); self.t = (self.Vn - V)/self.L
        self.nin = 1j*self.t                                              # inward unit normals
        self.omega = np.angle(-np.roll(self.t, 1)/self.t) % (2*np.pi)     # interior opening at vertex v
        self.diam = np.abs(V[:, None]-V[None, :]).max()
        g = self._grid(self.diam/200.); self.inradius = self.bdist(g).max()
    def segdist(self, z):
        z = np.atleast_1d(z)
        s = np.clip(((z[:, None]-self.V[None, :])*self.t.conj()[None, :]).real, 0, self.L[None, :])
        return np.abs(z[:, None] - (self.V[None, :] + s*self.t[None, :]))
    def bdist(self, z):
        z = np.atleast_1d(z); out = np.empty(len(z))
        for i in range(0, len(z), 200000): out[i:i+200000] = self.segdist(z[i:i+200000]).min(axis=1)
        return out
    def sdist(self, z, k):
        return ((z - self.V[k])*np.conj(self.nin[k])).real
    def refl(self, z, k):
        """reflection multiplier of edge k: 2*dist(z, edge line)*conj(inward normal)"""
        return 2*self.sdist(z, k)*np.conj(self.nin[k])
    def inside(self, z):
        z = np.atleast_1d(z); x, y = z.real, z.imag; c = np.zeros(len(z), bool)
        for a, b in zip(self.V, self.Vn):
            cond = (a.imag > y) != (b.imag > y)
            with np.errstate(divide='ignore', invalid='ignore'):
                xi = a.real + (y - a.imag)*(b.real - a.real)/(b.imag - a.imag)
            c ^= cond & (x < xi)
        return c
    def _grid(self, h, centred=True):
        x0, x1, y0, y1 = self.V.real.min(), self.V.real.max(), self.V.imag.min(), self.V.imag.max()
        cx, cy = 0.5*(x0+x1), 0.5*(y0+y1)
        nx, ny = int(np.ceil((x1-x0)/(2*h)))+1, int(np.ceil((y1-y0)/(2*h)))+1
        X, Y = np.meshgrid(cx + h*np.arange(-nx, nx+1), cy + h*np.arange(-ny, ny+1), indexing='ij')
        z = (X + 1j*Y).ravel()
        return z[self.inside(z)]
    def corner_constants(self):
        return np.abs(np.sin(self.omega))/self.omega

DOMAINS = {
    'square':    [-1-1j, 1-1j, 1+1j, -1+1j],
    'rect2x1':   [-1-0.5j, 1-0.5j, 1+0.5j, -1+0.5j],
    'lshape':    [-1-1j, 1-1j, 1+0j, 0+0j, 0+1j, -1+1j],
    'triangle':  [-1+0j, 1+0j, 0+np.sqrt(3)*1j],               # equilateral, side 2
}

# ----------------------------------------------------------------------------------------------------
# small helpers
# ----------------------------------------------------------------------------------------------------
def tri_rule(ng):
    """collapsed Gauss rule on the reference triangle; barycentric points, weights sum to 1"""
    x, w = leggauss(ng); u = (x+1)/2; wu = w/2
    U, Vv = np.meshgrid(u, u, indexing='ij')
    return (1-U).ravel(), (U*(1-Vv)).ravel(), (U*Vv).ravel(), (np.outer(wu*u, wu)).ravel()*2

def tri_quad(nq):
    """symmetric rules: 1 (degree 1), 3 (degree 2), 6 (degree 4), 12 (degree 6)"""
    if nq == 1: return np.array([[1/3, 1/3, 1/3]]), np.array([1.0])
    if nq == 3: return np.array([[2/3, 1/6, 1/6], [1/6, 2/3, 1/6], [1/6, 1/6, 2/3]]), np.full(3, 1/3)
    def perm3(a): return [[1-2*a, a, a], [a, 1-2*a, a], [a, a, 1-2*a]]
    if nq == 6:
        a, b = 0.445948490915965, 0.091576213509771
        return np.array(perm3(a)+perm3(b)), np.array([0.223381589678011]*3+[0.109951743655322]*3)
    if nq == 12:
        a, b = 0.249286745170910, 0.063089014491502; c, d = 0.310352451033785, 0.053145049844816; e = 1-c-d
        pts = perm3(a)+perm3(b)+[[c, d, e], [c, e, d], [d, c, e], [d, e, c], [e, c, d], [e, d, c]]
        return np.array(pts), np.array([0.116786275726379]*3+[0.050844906370207]*3+[0.082851075618374]*6)
    raise ValueError(nq)

def geom(z, tri):
    zt = z[tri]
    area = 0.5*((zt[:, 1]-zt[:, 0]).conj()*(zt[:, 2]-zt[:, 0])).imag
    tri = np.where(area[:, None] < 0, tri[:, ::-1], tri); zt = z[tri]; area = np.abs(area)
    e = np.stack([zt[:, 2]-zt[:, 1], zt[:, 0]-zt[:, 2], zt[:, 1]-zt[:, 0]], axis=1)
    dzb = 1j*e/(4*area[:, None])                        # d(lambda_i)/d(zbar)
    return tri, area, dzb

def boundary_nodes(tri, nn):
    e = np.sort(np.concatenate([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]]), axis=1)
    ue, cnt = np.unique(e, axis=0, return_counts=True)
    onb = np.zeros(nn, bool); onb[ue[cnt == 1].ravel()] = True
    return onb

def red_refine(z, tri):
    e = np.sort(np.concatenate([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]]), axis=1)
    ue, inv = np.unique(e, axis=0, return_inverse=True); inv = inv.reshape(3, -1).T + len(z)
    zn = np.concatenate([z, 0.5*(z[ue[:, 0]]+z[ue[:, 1]])])
    a, b, c = tri.T; ma, mb, mc = inv.T
    tn = np.concatenate([np.c_[a, mc, mb], np.c_[mc, b, ma], np.c_[mb, ma, c], np.c_[ma, mb, mc]])
    return zn, tn, np.tile(np.arange(len(tri)), 4)

def local_refine(z, tri, par, mark):
    """red refinement of the marked triangles with red-green closure (conforming); children inherit par"""
    nt = len(tri)
    e = np.sort(np.concatenate([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]]), axis=1)
    ue, inv = np.unique(e, axis=0, return_inverse=True); te = inv.reshape(3, nt).T        # te[t,i]: edge opposite vertex i
    em = np.zeros(len(ue), bool); em[te[mark].ravel()] = True
    while True:
        cnt = em[te].sum(axis=1); two = cnt == 2
        if not two.any(): break
        em[te[two].ravel()] = True
    cnt = em[te].sum(axis=1); ids = np.where(em)[0]
    mid = -np.ones(len(ue), int); mid[ids] = len(z) + np.arange(len(ids))
    zn = np.concatenate([z, 0.5*(z[ue[ids, 0]] + z[ue[ids, 1]])])
    red, green, keep = cnt == 3, cnt == 1, cnt == 0
    a, b, c = tri[red].T; ma, mb, mc = mid[te[red]].T
    g = np.where(green)[0]; i = em[te[g]].argmax(axis=1); r_ = np.arange(len(g))
    v0, v1, v2, m = tri[g, i], tri[g, (i+1) % 3], tri[g, (i+2) % 3], mid[te[g, i]]
    tn = np.concatenate([tri[keep], np.c_[a, mc, mb], np.c_[mc, b, ma], np.c_[mb, ma, c], np.c_[ma, mb, mc], np.c_[v0, v1, m], np.c_[v0, m, v2]])
    pn = np.concatenate([par[keep], np.tile(par[red], 4), np.tile(par[g], 2)])
    return zn, tn, pn

# ----------------------------------------------------------------------------------------------------
# mesh with corner fans
# ----------------------------------------------------------------------------------------------------
def build_mesh(poly, nsec=16, q90=0.7, rmin=0.02, hc_rel=0.2, fan_frac=0.5, nsec_mode='angle'):
    """Corner fans: at vertex v, n_v equal sectors, geometric rings rmax_v*q_v^j down to <= rmin*rmax_v.
    nsec_mode 'angle': n_v = 2*ceil(nsec*omega_v/pi) (nsec sectors for a right angle); 'equal': n_v = nsec.
    q_v is chosen so that the ring width relative to the distance of the bisector to the boundary is the same
    as for a right angle with ratio q90.  The rest of the polygon: Delaunay on a grid of spacing hc_rel*inradius."""
    V, nv = poly.V, poly.n
    Z = list(V); nfan = [-1]*nv; nring = [-1]*nv; nray = [-1]*nv; ncorner = list(range(nv))
    fans = []; tris = []; tfan = []
    hc = hc_rel*poly.inradius
    for v in range(nv):
        om = poly.omega[v]; vm = (v-1) % nv
        sd = poly.segdist(np.array([V[v]]))[0]; other = [k for k in range(nv) if k not in (v, vm)]
        rmax = min(fan_frac*min(poly.L[v], poly.L[vm]), 0.5*sd[other].min() if other else np.inf)
        n = nsec if nsec_mode == 'equal' else max(4, 2*int(np.ceil(nsec*om/np.pi - 1e-9)))
        q = 1.0/(1.0 + (1.0/q90 - 1.0)*np.sin(min(om, np.pi)/2)/np.sin(np.pi/4))
        nr = int(np.ceil(np.log(rmin)/np.log(q) - 1e-9))
        radii = rmax*q**(nr - np.arange(nr+1.0))                      # ascending; radii[0] innermost
        rays = poly.t[v]*np.exp(1j*om*np.arange(n+1)/n)
        idx = np.zeros((nr+1, n+1), int)
        for j in range(nr+1):
            for l in range(n+1):
                idx[j, l] = len(Z); Z.append(V[v] + radii[j]*rays[l]); nfan.append(v); nring.append(j); nray.append(l); ncorner.append(-1)
        ctri = []
        for l in range(n):
            ctri.append(len(tris)); tris.append((v, idx[0, l], idx[0, l+1])); tfan.append(v)
        for j in range(nr):
            for l in range(n):
                a, b, c, d = idx[j, l], idx[j+1, l], idx[j+1, l+1], idx[j, l+1]
                if 2*l < n: tris += [(a, b, d), (b, c, d)]
                else:       tris += [(a, b, c), (a, c, d)]
                tfan += [v, v]
        fans.append(dict(v=v, omega=om, n=n, q=q, nr=nr, radii=radii, rmax=rmax, idx=idx, ctri=np.array(ctri)))
    nfanpts = len(Z)
    # outer region points: outer arcs, boundary points between fans, interior grid
    outer = [f['idx'][f['nr'], :] for f in fans]
    for k in range(nv):
        g = poly.L[k] - fans[k]['rmax'] - fans[(k+1) % nv]['rmax']
        if g > 1e-9*poly.diam:
            m = max(1, int(round(g/hc)))
            for i in range(1, m):
                Z.append(V[k] + (fans[k]['rmax'] + g*i/m)*poly.t[k]); nfan.append(-1); nring.append(-1); nray.append(-1); ncorner.append(-1)
    zg = poly._grid(hc); keep = poly.bdist(zg) >= 0.5*hc
    for f in fans: keep &= np.abs(zg - V[f['v']]) >= f['rmax'] + 0.3*hc
    for zz in zg[keep]:
        Z.append(zz); nfan.append(-1); nring.append(-1); nray.append(-1); ncorner.append(-1)
    Z = np.array(Z)
    oidx = np.concatenate([np.concatenate(outer), np.arange(nfanpts, len(Z))])
    # merge coincident outer points (adjacent fans touching at an edge point)
    remap = np.arange(len(Z)); tree = cKDTree(np.c_[Z[oidx].real, Z[oidx].imag])
    for i, j in tree.query_pairs(1e-9*poly.diam):
        a, b = sorted((oidx[i], oidx[j])); remap[b] = remap[a]
    ou = np.unique(remap[oidx])
    dl = Delaunay(np.c_[Z[ou].real, Z[ou].imag]).simplices
    zc = Z[ou][dl].mean(axis=1); ok = poly.inside(zc)
    for f in fans:                                                    # drop triangles inside a fan polygon
        u = (zc - V[f['v']])/poly.t[f['v']]; ang = np.angle(u) % (2*np.pi); d = f['omega']/f['n']
        l = np.floor(ang/d); mid = (l+0.5)*d
        infan = (ang <= f['omega']) & ((u*np.exp(-1j*mid)).real < f['rmax']*np.cos(d/2))
        ok &= ~infan
    a3 = Z[ou][dl]; ar = 0.5*np.abs(((a3[:, 1]-a3[:, 0]).conj()*(a3[:, 2]-a3[:, 0])).imag)
    ok &= ar > 1e-12*poly.diam**2
    tri = np.concatenate([remap[np.array(tris)], ou[dl[ok]]]); tfan = np.concatenate([tfan, -np.ones(ok.sum(), int)])
    # compress node numbering
    used = np.unique(tri); new = -np.ones(len(Z), int); new[used] = np.arange(len(used))
    tri = new[tri]; Z = Z[used]
    nfan, nring, nray, ncorner = (np.array(x)[used] for x in (nfan, nring, nray, ncorner))
    for f in fans: f['idx'] = new[remap[f['idx']]]
    tri, area, dzb = geom(Z, tri)
    assert abs(area.sum() - poly.area) < 1e-9*poly.area, ('mesh does not tile the polygon', area.sum(), poly.area)
    onb = boundary_nodes(tri, len(Z))
    assert np.all(poly.bdist(Z[onb]) < 1e-9*poly.diam) and np.all(poly.bdist(Z[~onb]) > 1e-12*poly.diam)
    return dict(poly=poly, z=Z, tri=tri, area=area, dzb=dzb, onb=onb, fans=fans, nfan=nfan, nring=nring, nray=nray,
                ncorner=ncorner, tfan=tfan, hc=hc)

def node_labels(mesh):
    """nominal edge label per node (nearest edge; angular rule inside fans and behind re-entrant vertices),
    tie flag (node equidistant from two edges), and edge membership of boundary nodes."""
    poly, z = mesh['poly'], mesh['z']; nv = poly.n; nn = len(z)
    sd = poly.segdist(z); order = np.argsort(sd, axis=1); k1, k2 = order[:, 0], order[:, 1]
    d1, d2 = sd[np.arange(nn), k1], sd[np.arange(nn), k2]
    label = k1.copy(); tie = np.abs(d1 - d2) < 1e-9*poly.diam
    # ties caused by a shared (re-entrant) vertex being the nearest boundary point: angular rule
    for i in np.where(tie & (mesh['nfan'] < 0) & ~mesh['onb'])[0]:
        a, b = sorted((k1[i], k2[i]))
        v = b if b == a+1 else (a if (a == 0 and b == nv-1) else None)   # shared vertex index (outgoing edge v)
        if v is None: continue
        if abs(abs(z[i]-poly.V[v]) - d1[i]) < 1e-9*poly.diam:            # nearest point is the vertex itself
            ang = np.angle((z[i]-poly.V[v])/poly.t[v]) % (2*np.pi); om = poly.omega[v]
            if abs(ang - om/2) > 1e-9: tie[i] = False; label[i] = v if ang < om/2 else (v-1) % nv
    # fan nodes: by ray index
    for f in mesh['fans']:
        v, n = f['v'], f['n']; s = (mesh['nfan'] == v) & (mesh['nring'] >= 0)
        l = mesh['nray'][s]
        label[s] = np.where(2*l <= n, v, (v-1) % nv); tie[s] = (2*l == n)
    tie &= ~mesh['onb']
    onedge = sd < 1e-9*poly.diam                                         # (node, edge) incidence for boundary nodes
    return label, tie, onedge

# ----------------------------------------------------------------------------------------------------
# multiplier
# ----------------------------------------------------------------------------------------------------
def build_multiplier(mesh, nfree=2, npass=3, slack=1e-7, weighting='scale', wtol=1e-8, verbose=False):
    """m = reflection multiplier of the nominal edge at fixed interior nodes, 0 on the boundary,
    optimised (SOCP) at free nodes = tie nodes and fan nodes on the nfree innermost rings.
    Passive: boundary-touching triangles; fan triangles with all vertices on the npass innermost rings
    that neither contain a tie node nor straddle the bisector; and triangles with |w| < wtol."""
    import cvxpy as cp
    poly, z, tri, area, dzb, onb = (mesh[k] for k in ('poly', 'z', 'tri', 'area', 'dzb', 'onb'))
    nn, nt, nv = len(z), len(tri), poly.n
    label, tie, onedge = node_labels(mesh)
    infan = (mesh['nfan'] >= 0) & (mesh['nring'] >= 0)
    free = (~onb) & (tie | (infan & (mesh['nring'] < nfree)))
    mfix = np.where(onb, 0, np.array([poly.refl(z[i], label[i]) for i in range(nn)]))
    # triangles on which m is exactly one reflection multiplier (w = 0 exactly)
    comp = np.zeros((nn, nv), bool); comp[np.arange(nn), label] = True; comp[onb] = onedge[onb]; comp[free] = False
    clean = (comp[tri[:, 0]] & comp[tri[:, 1]] & comp[tri[:, 2]]).any(axis=1)
    bt = onb[tri].any(axis=1)
    # corner zones
    zone = -np.ones(nt, int)
    cornerv = mesh['ncorner']
    for f in mesh['fans']:
        v = f['v']; inz = ((mesh['nfan'] == v) & (mesh['nring'] >= 0) & (mesh['nring'] < npass)) | (cornerv == v)
        zone[inz[tri].all(axis=1)] = v
    lab_t = label[tri]; int_t = ~onb[tri]
    mixed = np.zeros(nt, bool)
    for t in np.where(zone >= 0)[0]:
        ls = set(lab_t[t][int_t[t]]); mixed[t] = len(ls) > 1
    bis = tie[tri].any(axis=1) | mixed
    pas = bt | ((zone >= 0) & ~bis)
    # affine dependence of w on the (scaled) free values
    fi = np.where(free)[0]; pos = -np.ones(nn, int); pos[fi] = np.arange(len(fi))
    w0 = 1 - np.sum(dzb*np.where(free[tri], 0, mfix[tri]), axis=1); w0[clean] = 0
    dcor = np.abs(z[:, None] - poly.V[None, :]).min(axis=1)
    sc = np.where(infan, dcor, 1.0)[fi]
    rows = np.where(free[tri].any(axis=1))[0]; rpos = -np.ones(nt, int); rpos[rows] = np.arange(len(rows))
    D = np.zeros((len(rows), len(fi)), complex)
    for c in range(3):
        sel = free[tri[rows, c]]; D[np.where(sel)[0], pos[tri[rows[sel], c]]] -= dzb[rows[sel], c]*sc[pos[tri[rows[sel], c]]]
    zcen = z[tri].mean(axis=1); dc = np.abs(zcen[:, None] - poly.V[None, :]); near = dc.argmin(axis=1)
    wgt = area/(dc.min(axis=1)**2) if weighting == 'scale' else area.copy()
    rp, ra = rows[pas[rows]], rows[~pas[rows]]
    u = cp.Variable(len(fi), complex=True); tv = cp.Variable(nv)
    wexpr = w0[rows] + D @ u
    cons = [cp.abs(wexpr[rpos[rp]]) <= tv[near[rp]]]
    cp.Problem(cp.Minimize(cp.sum(tv)), cons).solve(solver=cp.CLARABEL)
    kbv = np.array(tv.value).ravel()
    cap = kbv*(1+slack)
    obj = cp.sum(cp.multiply(wgt[ra], cp.square(cp.abs(wexpr[rpos[ra]])))) + 100*cp.sum(cp.multiply(wgt[rp], cp.abs(wexpr[rpos[rp]])))
    pr = cp.Problem(cp.Minimize(obj), [cp.abs(wexpr[rpos[rp]]) <= cap[near[rp]]]); pr.solve(solver=cp.CLARABEL)
    m = mfix.astype(complex).copy(); m[fi] = np.array(u.value).ravel()*sc
    w = 1 - np.sum(dzb*m[tri], axis=1); w[clean] = 0
    aw = np.abs(w)
    pas = pas | (aw < wtol)
    act = ~pas
    kb = aw[pas].max()
    out = dict(mesh)
    out.update(m=m, w=w, pas=pas, act=act, kb=float(kb), kb_corner=kbv, free=free, label=label, tie=tie, zone=zone,
               clean=clean, bt=bt, max_w_passive_outside_zones=float(aw[pas & (zone < 0)].max()) if (pas & (zone < 0)).any() else 0.0,
               socp_status=pr.status, nfree=nfree, npass=npass)
    if verbose:
        print(f"  multiplier: {nt} triangles, {len(fi)} free nodes, kb={kb:.6f}, per-corner {np.round(kbv, 6)}, "
              f"active {act.sum()}, max|w| active {aw[act].max():.3f}, PZ(w!=0) area {area[pas & (aw > 0)].sum():.3e}", flush=True)
    return out

def identity_defect(M, deg=6, seed=0):
    """max relative defect of  int f^2 = int w f^2  over random polynomials (sanity check of the multiplier)"""
    z, tri, area, w = M['z'], M['tri'], M['area'], M['w']
    l0, l1, l2, wr = tri_rule(deg+2); zq = z[tri[:, 0]][:, None]*l0 + z[tri[:, 1]][:, None]*l1 + z[tri[:, 2]][:, None]*l2
    rng = np.random.default_rng(seed); worst = 0
    for _ in range(5):
        c = rng.normal(size=deg+1) + 1j*rng.normal(size=deg+1); f2 = np.polyval(c, zq)**2
        I = (f2*wr).sum(axis=1)*area
        worst = max(worst, abs(I.sum() - (w*I).sum())/np.abs(I).sum())
    return worst

# ----------------------------------------------------------------------------------------------------
# active cells and shared Taylor centres
# ----------------------------------------------------------------------------------------------------
def build_cells(M, theta_max=0.4, max_split=3):
    """Cells = active triangles (sub-divided if no admissible centre exists).  Greedy set cover: every cell T
    gets a centre a with T inside the closed disk D(a, r_a), r_a <= theta_max*R_a, R_a = dist(a, boundary)."""
    poly, z, tri, w = M['poly'], M['z'], M['tri'], M['w']
    ia = np.where(M['act'])[0]
    cz = z[tri[ia]]; cw = w[ia]; cpar = ia.copy(); nsplit = 0
    while True:
        cand = np.concatenate([cz.mean(axis=1), 0.5*(cz[:, 0]+cz[:, 1]), 0.5*(cz[:, 1]+cz[:, 2]), 0.5*(cz[:, 2]+cz[:, 0]), cz.ravel()])
        cand = np.unique(np.round(cand, 14)); Rc = poly.bdist(cand); cand, Rc = cand[Rc > 0], Rc[Rc > 0]
        dmax = np.zeros((len(cand), len(cz)))
        for k in range(3): dmax = np.maximum(dmax, np.abs(cand[:, None] - cz[None, :, k]))
        th = dmax/Rc[:, None]; cov = th <= theta_max
        bad = ~cov.any(axis=0)
        if bad.any() and nsplit < max_split:
            a, b, c = cz[bad, 0], cz[bad, 1], cz[bad, 2]; ab, bc, ca = (a+b)/2, (b+c)/2, (c+a)/2
            new = np.concatenate([np.c_[a, ab, ca], np.c_[ab, b, bc], np.c_[ca, bc, c], np.c_[ab, bc, ca]])
            cz = np.concatenate([cz[~bad], new]); cw = np.concatenate([cw[~bad], np.tile(cw[bad], 4)])
            cpar = np.concatenate([cpar[~bad], np.tile(cpar[bad], 4)]); nsplit += 1; continue
        break
    if bad.any():                                    # still not coverable: use the best available centre
        for t in np.where(bad)[0]: cov[th[:, t].argmin(), t] = True
    unc = np.ones(len(cz), bool); sel = []
    while unc.any():
        cnt = cov[:, unc].sum(axis=1); best = cnt.max()
        ties = np.where(cnt == best)[0]
        i = ties[np.argmin([th[j, unc & cov[j]].max() for j in ties])] if len(ties) < 50 else ties[0]
        sel.append(i); unc &= ~cov[i]
    sel = np.array(sel)
    ths = np.where(cov[sel], th[sel], np.inf); own = ths.argmin(axis=0)
    used = np.unique(own); remap = -np.ones(len(sel), int); remap[used] = np.arange(len(used)); own = remap[own]; sel = sel[used]
    a = cand[sel]; R = Rc[sel]
    r = np.array([dmax[sel[k], own == k].max() for k in range(len(sel))])
    return dict(cz=cz, cw=cw, cpar=cpar, own=own, a=a, R=R, r=r, theta=r/R, nsplit=nsplit)

# ----------------------------------------------------------------------------------------------------
# corrector mesh: multiplier mesh, optional geometric rings into the corner tips, red refinement
# ----------------------------------------------------------------------------------------------------
def corrector_mesh(M, nref=3, tip_rings=0, tip_q=0.5, nloc=0):
    """nref uniform red refinements; tip_rings extra geometric rings inside the corner triangles; nloc further
    local (red-green) refinements of the passive zone with w != 0 and a shrinking neighbourhood of it."""
    z, tri = M['z'].copy(), M['tri'].copy(); par = np.arange(len(tri)); poly = M['poly']
    zones = []
    if nloc > 0:
        cur = M['pas'] & (np.abs(M['w']) > 0)
        for _ in range(nloc):
            nodes = np.zeros(len(z), bool); nodes[tri[cur].ravel()] = True
            cur = nodes[tri].any(axis=1); zones.append(cur.copy())             # zones[k]: PZ plus k+1 layers
    if tip_rings > 0:
        zl = list(z); newt = []; newp = []; drop = np.zeros(len(tri), bool)
        for f in M['fans']:
            v, n = f['v'], f['n']; inner = f['idx'][0]
            ring = [inner]
            for i in range(1, tip_rings+1):
                ids = np.arange(len(zl), len(zl)+n+1)
                zl.extend(list(poly.V[v] + (z[inner]-poly.V[v])*tip_q**i)); ring.append(ids)
            for l in range(n):
                T = f['ctri'][l]; drop[T] = True
                for i in range(tip_rings):
                    a, b, c, d = ring[i+1][l], ring[i][l], ring[i][l+1], ring[i+1][l+1]     # inner l, outer l, outer l+1, inner l+1
                    newt += ([(a, b, d), (b, c, d)] if 2*l < n else [(a, b, c), (a, c, d)]); newp += [T, T]
                newt.append((v, ring[tip_rings][l], ring[tip_rings][l+1])); newp.append(T)
        z = np.array(zl); tri = np.concatenate([tri[~drop], np.array(newt)]); par = np.concatenate([par[~drop], np.array(newp)])
    for _ in range(nref):
        z, tri, pp = red_refine(z, tri); par = par[pp]
    for j in range(nloc):
        z, tri, par = local_refine(z, tri, par, zones[nloc-1-j][par])
    tri, area, dzb = geom(z, tri)
    onb = boundary_nodes(tri, len(z))
    assert abs(area.sum() - poly.area) < 1e-9*poly.area
    return dict(z=z, tri=tri, area=area, dzb=dzb, par=par, onb=onb)

# ----------------------------------------------------------------------------------------------------
# kappa0-independent setup
# ----------------------------------------------------------------------------------------------------
def setup(M, p=12, nref=3, tip_rings=0, nloc=0, theta_max=0.4, nq=3, bump=1, rep_frac=1.0, fe_order=1, qfac=0.0, qmaxlev=4, verbose=False):
    t0 = time.time()
    poly, z, tri, w = M['poly'], M['z'], M['tri'], M['w']; aw = np.abs(w)
    C = build_cells(M, theta_max=theta_max); nc = len(C['a']); nb = p+1; N = nc*nb; n = np.arange(nb)
    F = corrector_mesh(M, nref=nref, tip_rings=tip_rings, nloc=nloc)
    zf, tf, af, dzf, par = F['z'], F['tri'], F['area'], F['dzb'], F['par']; nf = len(tf)
    # --- cell forms in normalised monomials ((z-a)/r_a)^n, summed over the cells of each centre
    l0, l1, l2, wr = tri_rule(p+2)
    Sw = np.zeros((nc, nb, nb), complex); Gw = np.zeros((nc, nb, nb), complex)
    cz = C['cz']; carea = 0.5*np.abs(((cz[:, 1]-cz[:, 0]).conj()*(cz[:, 2]-cz[:, 0])).imag)
    for t in range(len(cz)):
        k = C['own'][t]; vq = (cz[t, 0]*l0 + cz[t, 1]*l1 + cz[t, 2]*l2 - C['a'][k])/C['r'][k]
        Fm = vq[None, :]**n[:, None]
        Sw[k] += C['cw'][t]*((Fm*wr) @ Fm.T)*carea[t]; Gw[k] += abs(C['cw'][t])*((Fm.conj()*wr) @ Fm.T)*carea[t]
    # --- disk representers at quadrature points of the fine triangles.
    #     Each fine triangle carries the nq-point rule on 4^lev congruent sub-triangles, lev chosen so that the
    #     sub-triangle size is at most (smallest radius of a representer disk meeting the triangle)/qfac  (qfac=0: lev=0).
    bq0, wq0 = tri_quad(nq)
    zc = zf[tf].mean(axis=1); hs = np.abs(zf[tf] - zc[:, None]).max(axis=1)
    Rp = C['R']*rep_frac; thp = C['r']/Rp
    hits = [np.where(np.abs(zc - C['a'][k]) < Rp[k] + hs)[0] for k in range(nc)]
    lev = np.zeros(nf, int)
    if qfac > 0:
        Rmin = np.full(nf, np.inf)
        for k in range(nc): Rmin[hits[k]] = np.minimum(Rmin[hits[k]], Rp[k])
        lev = np.clip(np.ceil(np.log2(np.maximum(qfac*hs/Rmin, 1e-300))), 0, qmaxlev).astype(int)
    def sub_bary(l):                                   # barycentric coordinates of the 4^l sub-triangles' quadrature points
        T = np.eye(3)[None]
        for _ in range(l):
            a, b, c = T[:, 0], T[:, 1], T[:, 2]; ab, bc, ca = (a+b)/2, (b+c)/2, (c+a)/2
            T = np.concatenate([np.stack([a, ab, ca], 1), np.stack([ab, b, bc], 1), np.stack([ca, bc, c], 1), np.stack([ab, bc, ca], 1)])
        return np.einsum('qi,tij->tqj', bq0, T).reshape(-1, 3), np.tile(wq0, len(T))/len(T)
    rules = {l: sub_bary(l) for l in np.unique(lev)}
    npt = np.array([len(rules[l][1]) for l in range(max(rules)+1)] if len(rules) else [nq])
    npt_s = np.array([len(rules[l][1]) for l in lev]); rstart = np.concatenate([[0], np.cumsum(npt_s)]); nrow = int(rstart[-1])
    wrow = np.empty(nrow); bary = np.empty((nrow, 3)); rtri = np.repeat(np.arange(nf), npt_s)
    for l, (bl, wl) in rules.items():
        ss = np.where(lev == l)[0]; rr = (rstart[ss][:, None] + np.arange(len(wl))[None, :]).ravel()
        wrow[rr] = (af[ss][:, None]*wl[None, :]).ravel(); bary[rr] = np.tile(bl, (len(ss), 1))
    zrow = (zf[tf[rtri]]*bary).sum(axis=1)
    if bump == 0:   coef = (n+1)/np.pi;                     psi = lambda t: np.ones_like(t)
    elif bump == 1: coef = (n+1)*(n+2)/np.pi;               psi = lambda t: 1-t
    elif bump == 2: coef = (n+1)*(n+2)*(n+3)/(2*np.pi);     psi = lambda t: (1-t)**2
    else: raise ValueError(bump)
    data, indices, indptr = [], [], [0]; defect = 0.0
    for k in range(nc):
        s_ = hits[k]; rr = np.concatenate([np.arange(rstart[t], rstart[t+1]) for t in s_]) if len(s_) else np.zeros(0, int)
        u = (zrow[rr] - C['a'][k])/Rp[k]; t2 = np.abs(u)**2; msk = t2 < 1; rr = rr[msk]; um = u[msk]
        un = um[:, None]**n[None, :]; kn = (coef/Rp[k]**2)[None, :]*psi(t2[msk])[:, None]*un
        # representer identity at the quadrature level: int phi_m conj(k_n) = delta_mn
        # (test functions and functionals normalised to unit norm in A2(D(a,R')): relative defect)
        dm = (kn.conj()*wrow[rr][:, None]).T @ un*np.sqrt((n[None, :]+1)/(n[:, None]+1)) - np.eye(nb)
        defect = max(defect, np.abs(dm).max())
        vals = kn*(thp[k]**n)[None, :]
        for j in range(nb):
            data.append(vals[:, j]); indices.append(rr); indptr.append(indptr[-1]+len(rr))
    Kq = sp.csc_matrix((np.concatenate(data), np.concatenate(indices).astype(np.int32), np.array(indptr)), shape=(nrow, N))
    del data, indices
    Wq = sp.diags(wrow)
    Gplain = (Kq.conj().T @ (Wq @ Kq)).toarray()                   # int conj(k_a) k_b     (weight 1)
    # --- passive zone with w != 0 (weight differs from kappa0 there)
    pz = M['pas'] & (aw > 0); rows_pz = np.where(pz[par][rtri])[0]
    Kpz_s = Kq.tocsr()[rows_pz]; cols_pz = np.unique(Kpz_s.indices); Kpz = Kpz_s[:, cols_pz].toarray()
    wpz = wrow[rows_pz]; awpz = aw[par[rtri[rows_pz]]]
    # --- corrector space: continuous P1 or P2 on the fine mesh, zero on the boundary.
    #     Dq[j, (s,q)] = d(phi_j)/d(zbar) at quadrature point q of fine triangle s  (= conj of d(phi_j)/dz)
    nvert = len(zf)
    dofv = -np.ones(nvert, int); dofv[~F['onb']] = np.arange((~F['onb']).sum()); nd = int((~F['onb']).sum())
    rall = np.arange(nrow)
    if fe_order == 1:
        r_ = dofv[tf[rtri]].T.ravel(); c_ = np.tile(rall, 3); v_ = dzf[rtri].T.ravel()
    elif fe_order == 2:
        assert nq >= 3, 'P2 correctors need a quadrature rule of degree >= 2'
        e = np.sort(np.concatenate([tf[:, [1, 2]], tf[:, [2, 0]], tf[:, [0, 1]]]), axis=1)
        ue, inv, cnt = np.unique(e, axis=0, return_inverse=True, return_counts=True); te = inv.reshape(3, nf).T    # edge opposite vertex i
        dofe = -np.ones(len(ue), int); dofe[cnt == 2] = nd + np.arange((cnt == 2).sum()); nd = nd + int((cnt == 2).sum())
        rl, cl, vl = [], [], []; dzr = dzf[rtri]
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            rl.append(dofv[tf[rtri, i]]); cl.append(rall); vl.append((4*bary[:, i]-1)*dzr[:, i])
            rl.append(dofe[te[rtri, i]]); cl.append(rall); vl.append(4*(bary[:, j]*dzr[:, k] + bary[:, k]*dzr[:, j]))
        r_, c_, v_ = np.concatenate(rl), np.concatenate(cl), np.concatenate(vl)
    else: raise ValueError(fe_order)
    ok = r_ >= 0
    Dq = sp.csr_matrix((v_[ok], (r_[ok], c_[ok])), shape=(nd, nrow))
    Aplain = (Dq @ Wq @ Dq.conj().T).tocsc()
    Bplain = (Dq @ Wq @ Kq).tocsc()
    Dpz = Dq.tocsc()[:, rows_pz].tocsr()
    b1plain = np.asarray(Dq @ wrow).ravel()
    g1plain = np.asarray(Kq.conj().T @ wrow).ravel()
    del Kq, Dq
    # --- disks hitting multiplier triangles (for eps)
    zb = z[tri].mean(axis=1); rb = np.abs(z[tri]-zb[:, None]).max(axis=1)
    hit = np.abs(zb[:, None]-C['a'][None, :]) <= (C['R'][None, :]+rb[:, None])
    wsum = np.array([np.abs(C['cw'][C['own'] == k]).sum() for k in range(nc)])
    S = dict(M=M, C=C, p=p, nb=nb, N=N, nc=nc, nd=nd, nf=nf, par=par, af=af, Sw=Sw, Gw=Gw, Gplain=Gplain,
             Kpz=Kpz, Kpz_s=Kpz_s.tocsc(), cols_pz=cols_pz, wpz=wpz, awpz=awpz, Aplain=Aplain, Bplain=Bplain, Dpz=Dpz,
             b1plain=b1plain, g1plain=g1plain, hit=hit, wsum=wsum, rep_defect=float(defect), fe_order=fe_order,
             theta_max=float(C['theta'].max()), nq=nq, nquad=nrow, t_setup=time.time()-t0)
    if verbose:
        print(f"  setup: {nc} centres, {len(cz)} cells (split rounds {C['nsplit']}), N={N}, theta max {C['theta'].max():.3f}, "
              f"fine triangles {nf}, quadrature points {nrow}, P{fe_order} dofs {nd}, representer defect {defect:.2e}, {S['t_setup']:.1f}s", flush=True)
    return S

# ----------------------------------------------------------------------------------------------------
# test of a candidate kappa0
# ----------------------------------------------------------------------------------------------------
def test_kappa0(S, k0, use_fe=True, chunk=256, return_parts=False):
    """returns dict(lam0, mu, E, total, passed).  Criterion (7):  Q(R alpha) <= (1-eps) alpha^* R alpha, where
    Q(l) = sum Re(w l^T S l) + eta sum |w| l^* G l <= (lam0 + eta*mu) l^* R^-1 l,  eps = (1+1/eta) E;
    eta is chosen to minimise lam0 + eta*mu + (1+1/eta) E."""
    t0 = time.time()
    M = S['M']; aw = np.abs(M['w']); pas = M['pas']
    c = np.where(pas, k0 - aw, k0)
    if c.min() <= 0: return dict(k0=k0, passed=False, total=np.inf, lam0=np.inf, mu=np.inf, E=np.inf, reason='c<=0')
    af = S['af']; N = S['N']
    # Gram matrix of the disk representers in the 1/c inner product  (1/c = 1/k0 + dpz on the passive zone with w != 0)
    G = S['Gplain']/k0
    dpz = S['wpz']*(1.0/(k0 - S['awpz']) - 1.0/k0)
    cp_ = S['cols_pz']; G[np.ix_(cp_, cp_)] += S['Kpz'].conj().T @ (dpz[:, None]*S['Kpz'])
    g1 = S['g1plain']/k0 + np.asarray(S['Kpz_s'].conj().T @ dpz).ravel()               # int (1/c) conj(k_a)
    g11 = (af/c[S['par']]).sum()
    if use_fe:
        Dd = S['Dpz'] @ sp.diags(dpz)
        A = (S['Aplain']/k0 + Dd @ S['Dpz'].conj().T).tocsc()
        Bs = (S['Bplain']/k0 + Dd @ S['Kpz_s']).tocsc()
        b1 = S['b1plain']/k0 + np.asarray(S['Dpz'] @ dpz).ravel(); solve = None
        if HAVE_CHOLMOD:
            try:        # (the simplicial complex path of this wrapper is unreliable: force supernodal, and check a residual)
                fac = _cholmod(A, supernodal_mode='supernodal'); x1 = fac.solve(b1)
                if np.abs(A @ x1 - b1).max() <= 1e-8*np.abs(b1).max(): solve = fac.solve
            except Exception:
                solve = None
        if solve is None:
            solve = spla.splu(A).solve
        for j0 in range(0, N, chunk):
            Bc = Bs[:, j0:j0+chunk].toarray(); X = solve(Bc)
            G[:, j0:j0+chunk] -= Bs.conj().T @ X
        x1 = solve(b1); g1 = g1 - Bs.conj().T @ x1; g11 = g11 - np.vdot(b1, x1).real
    Rm = G - np.outer(g1, g1.conj())/g11; Rm = (Rm + Rm.conj().T)/2
    # R_up = R + ridge*I >= R,  R_up = Lf Lf^*  (Cholesky; the ridge is increased until the factorisation succeeds)
    ridge = 1e-11*np.abs(np.diag(Rm)).max()
    while True:
        try:
            Lf = np.linalg.cholesky(Rm + ridge*np.eye(N)); break
        except np.linalg.LinAlgError:
            ridge *= 10
    nb, nc = S['nb'], S['nc']
    SL = np.einsum('kij,kjm->kim', S['Sw'], Lf.reshape(nc, nb, -1)).reshape(N, -1)
    Mm = Lf.T @ SL                                                                  # complex symmetric
    GL = np.einsum('kij,kjm->kim', S['Gw'], Lf.reshape(nc, nb, -1)).reshape(N, -1)
    H = Lf.conj().T @ GL; H = (H + H.conj().T)/2
    if N <= 800:
        lam0 = np.linalg.norm(Mm, 2); mu = np.linalg.eigvalsh(H)[-1]
    else:                                                                           # Lanczos (values are then inflated by 1e-6 relative)
        op = spla.LinearOperator((N, N), matvec=lambda x: Mm.conj().T @ (Mm @ x), dtype=complex)
        lam0 = np.sqrt(spla.eigsh(op, k=1, which='LA', tol=1e-9, return_eigenvectors=False)[0])*(1+1e-6)
        mu = spla.eigsh(H, k=1, which='LA', tol=1e-8, return_eigenvectors=False)[0]*(1+1e-6)
    E = ((S['hit'] @ (S['wsum']*S['C']['theta']**(2*S['p']+4)))/c).max()
    eta = np.sqrt(E/mu) if E > 0 else 0.0
    total = lam0 + 2*np.sqrt(E*mu) + E
    out = dict(k0=float(k0), lam0=float(lam0), mu=float(mu), E=float(E), eta=float(eta), eps=float((1+1/eta)*E) if eta > 0 else 0.0,
               total=float(total), passed=bool(total <= 1.0), ridge=float(ridge), t=time.time()-t0)
    if return_parts: out['R'] = Rm
    return out

def find_kappa0(S, tol=2.5e-4, kmax=0.995, verbose=False, log=None):
    """smallest passing kappa0 (to tolerance tol) by an upward ladder followed by bisection"""
    kb = S['M']['kb']; hist = []
    def T(k0):
        r = test_kappa0(S, k0); hist.append(r)
        if verbose: print(f"    kappa0={k0:.5f} lam0={r['lam0']:.5f} mu={r['mu']:.3e} E={r['E']:.2e} total={r['total']:.5f} {'PASS' if r['passed'] else 'fail'} ({r.get('t', 0):.1f}s)", flush=True)
        return r['passed']
    lo, hi, step = kb, None, 0.002
    while hi is None:
        k = min(kb + step, kmax)
        if T(k): hi = k
        else:
            lo = k
            if k >= kmax: return dict(kappa0=None, hist=hist)
            step *= 2
    while hi - lo > tol:
        mid = 0.5*(lo+hi)
        if T(mid): hi = mid
        else: lo = mid
    return dict(kappa0=float(hi), last_fail=float(lo), hist=hist)

# ----------------------------------------------------------------------------------------------------
# Rayleigh-Ritz lower estimate of kappa (upper estimate of beta)
# ----------------------------------------------------------------------------------------------------
def ritz_quadrature(poly, ng=14, nsec_q=4, q=0.5, rmin=1e-2, U=300.0, ngu=8, du=2.0):
    """quadrature on the polygon: collapsed Gauss on a ring mesh; on the triangles touching a corner a
    Duffy rule with the radial variable t = exp(-u), u in [0,U] (composite Gauss, panels of width du),
    which integrates |z-v|^(-2+2 delta) up to a relative tail exp(-2 delta U)."""
    mesh = build_mesh(poly, nsec=nsec_q, q90=q, rmin=rmin, hc_rel=0.5)
    z, tri, area = mesh['z'], mesh['tri'], mesh['area']
    corner_t = (mesh['ncorner'][tri] >= 0).any(axis=1)
    l0, l1, l2, wr = tri_rule(ng)
    T = tri[~corner_t]
    zq = [(z[T[:, 0]][:, None]*l0 + z[T[:, 1]][:, None]*l1 + z[T[:, 2]][:, None]*l2).ravel()]
    wq = [(area[~corner_t][:, None]*wr[None, :]).ravel()]
    xg, wg = leggauss(ngu); npan = int(np.ceil(U/du))
    u = (np.arange(npan)[:, None]*du + (xg[None, :]+1)*du/2).ravel(); wu = np.tile(wg*du/2, npan)
    xs, ws = leggauss(ng); s = (xs+1)/2; ws = ws/2
    tt = np.exp(-u); cid = [-np.ones(len(zq[0]), int)]; off = [np.zeros(len(zq[0]), complex)]
    for t in np.where(corner_t)[0]:
        k = int(np.where(mesh['ncorner'][tri[t]] >= 0)[0][0]); v, a, b = z[tri[t, k]], z[tri[t, (k+1) % 3]], z[tri[t, (k+2) % 3]]
        dz = (tt[:, None]*((a - v)[None, None] + s[None, :]*(b - a))).ravel()        # offset from the corner (kept separately:
        zq.append(v + dz); wq.append((2*area[t]*(tt**2*wu)[:, None]*ws[None, :]).ravel())   #  v + dz == v in floating point near the tip)
        cid.append(np.full(len(dz), mesh['ncorner'][tri[t, k]])); off.append(dz)
    return np.concatenate(zq), np.concatenate(wq), np.concatenate(cid), np.concatenate(off)

def ritz_kappa(poly, deg=32, deltas=(0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9), quad=None, **qkw):
    """max over a trial space of mean-zero holomorphic functions of |int f^2| / int |f|^2:
    polynomials of degree <= deg and corner functions (z - v)^(-1+delta) at every vertex.
    The value is a LOWER estimate of kappa (floating point; the quadrature is not enclosed)."""
    zq, wq, cid, off = quad if quad is not None else ritz_quadrature(poly, **qkw)
    sw = np.sqrt(wq); cen = (zq*wq).sum()/wq.sum(); zeta = (zq - cen)/poly.diam*2
    cols = [sw/np.sqrt(wq.sum())]
    def add(v):
        for _ in range(2):
            for c in cols: v = v - c*np.vdot(c, v)
        nrm = np.linalg.norm(v)
        return v/nrm, nrm
    for k in range(deg):                                    # Arnoldi (Stieltjes) orthogonal polynomials
        v, _ = add(zeta*cols[-1]); cols.append(v)
    npoly = len(cols)
    if deltas is not None and len(deltas):
        for v in range(poly.n):
            phi = np.angle(poly.t[v]) + poly.omega[v]/2      # bisector direction; branch cut along the outward bisector
            for k in range(poly.n):                          # the cut must not meet the closed polygon again
                if k in (v, (v-1) % poly.n): continue
                a, b = (poly.V[k]-poly.V[v])*np.exp(-1j*phi), (poly.Vn[k]-poly.V[v])*np.exp(-1j*phi)
                if (a.imag > 0) != (b.imag > 0):
                    x = a.real + (0 - a.imag)*(b.real - a.real)/(b.imag - a.imag)
                    assert x > 0, 'branch cut of a corner function re-enters the polygon'
            lg = np.log(np.where(cid == v, off, zq - poly.V[v])*np.exp(-1j*phi)/poly.diam)
            for d in deltas:
                f = np.exp((-1+d)*lg)*sw; f = f/np.linalg.norm(f)
                v2, nrm = add(f)
                if nrm > 1e-9: cols.append(v2)
    Q = np.array(cols[1:]).T                                 # drop the constant: mean-zero trial space
    Sm = Q.T @ Q
    return dict(kappa_ritz=float(np.linalg.norm(Sm, 2)), ndim=Q.shape[1], npoly=npoly-1, nquad=len(zq))

# ----------------------------------------------------------------------------------------------------
# drivers
# ----------------------------------------------------------------------------------------------------
DEFAULT = dict(nsec=16, q90=0.7, rmin=0.02, hc_rel=0.2, nfree=2, npass=3, p=12, nref=3, tip_rings=0, nloc=0, fe_order=1, qfac=0.0,
               theta_max=0.4, nq=3, bump=1, tol=2.5e-4)

def run_config(domain, verbose=True, **kw):
    cfg = dict(DEFAULT); cfg.update(kw); t0 = time.time()
    poly = Poly(DOMAINS[domain]) if isinstance(domain, str) else Poly(domain)
    mesh = build_mesh(poly, nsec=cfg['nsec'], q90=cfg['q90'], rmin=cfg['rmin'], hc_rel=cfg['hc_rel'])
    M = build_multiplier(mesh, nfree=cfg['nfree'], npass=cfg['npass'], verbose=verbose)
    aw = np.abs(M['w'])
    res = dict(domain=domain if isinstance(domain, str) else 'custom', config=cfg,
               corner_constants=poly.corner_constants().tolist(), corner_const_max=float(poly.corner_constants().max()),
               kappa_b=M['kb'], kb_corner=M['kb_corner'].tolist(),
               kb_closed_form=[float(abs(np.sin(f['omega']))/(f['n']*np.sin(f['omega']/f['n']))) for f in M['fans']],
               n_tri=len(M['tri']), n_active=int(M['act'].sum()), max_w_active=float(aw[M['act']].max()),
               pz_area=float(M['area'][M['pas'] & (aw > 0)].sum()), pz_radius=[float(f['radii'][cfg['npass']-1]) for f in M['fans']],
               rmin_abs=[float(f['radii'][0]) for f in M['fans']], n_rings=[int(f['nr']) for f in M['fans']],
               identity_defect=float(identity_defect(M)), max_w_passive_outside_zones=M['max_w_passive_outside_zones'])
    S = setup(M, p=cfg['p'], nref=cfg['nref'], tip_rings=cfg['tip_rings'], nloc=cfg['nloc'], theta_max=cfg['theta_max'], nq=cfg['nq'],
              bump=cfg['bump'], fe_order=cfg['fe_order'], qfac=cfg['qfac'], verbose=verbose)
    res.update(n_centres=S['nc'], n_cells=len(S['C']['cz']), N=S['N'], fe_dofs=S['nd'], theta_max=S['theta_max'], rep_defect=S['rep_defect'])
    fk = find_kappa0(S, tol=cfg['tol'], verbose=verbose)
    res.update(kappa0=fk['kappa0'], last_fail=fk.get('last_fail'), tests=[{k: v for k, v in h.items()} for h in fk['hist']],
               runtime_s=time.time()-t0)
    if fk['kappa0'] is not None:
        res.update(beta2_lower=(1-fk['kappa0'])/2, beta_lower=float(np.sqrt((1-fk['kappa0'])/2)))
    return res

def main(argv):
    import argparse
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run', help='upper estimate of kappa: smallest passing kappa0')
    r.add_argument('--domain', default='square'); r.add_argument('--out', required=True); r.add_argument('--tag', default='')
    for k, v in DEFAULT.items(): r.add_argument('--'+k, type=type(v), default=v)
    q = sub.add_parser('ritz', help='lower estimate of kappa by Rayleigh-Ritz')
    q.add_argument('--domain', default='square'); q.add_argument('--out', required=True)
    q.add_argument('--degs', default='8,16,24,32,48'); q.add_argument('--ng', type=int, default=14)
    c = sub.add_parser('collect', help='collect JSON results into one CSV'); c.add_argument('--dir', default='runs'); c.add_argument('--out', default='lbb2d_runs.csv')
    a = ap.parse_args(argv)
    if a.cmd == 'run':
        kw = {k: getattr(a, k) for k in DEFAULT}
        res = run_config(a.domain, **kw); res['tag'] = a.tag
        json.dump(res, open(a.out, 'w'), indent=1)
        print('RESULT', a.domain, a.tag, 'kappa_b', res['kappa_b'], 'kappa0', res['kappa0'], 'runtime', round(res['runtime_s'], 1))
    elif a.cmd == 'ritz':
        poly = Poly(DOMAINS[a.domain]); out = []
        for ng in (a.ng, a.ng+6):
            quad = ritz_quadrature(poly, ng=ng)
            for deg in [int(x) for x in a.degs.split(',')]:
                for sing in (False, True):
                    t0 = time.time(); rr = ritz_kappa(poly, deg=deg, deltas=None if not sing else ritz_kappa.__defaults__[1], quad=quad)
                    rr.update(domain=a.domain, deg=deg, singular=sing, ng=ng, runtime_s=time.time()-t0); out.append(rr)
                    print(rr, flush=True)
        json.dump(out, open(a.out, 'w'), indent=1)
    elif a.cmd == 'collect':
        collect(a.dir, a.out)

def collect(d, out):
    import csv, glob
    ritz = {}
    for f in sorted(glob.glob(os.path.join(d, 'ritz_*.json'))):
        for r in json.load(open(f)): ritz.setdefault(r['domain'], []).append(r)
    best = {dom: max(rs, key=lambda r: (r['ng'], r['kappa_ritz'])) for dom, rs in ritz.items()}
    best = {dom: max([r for r in rs if r['ng'] == best[dom]['ng']], key=lambda r: r['kappa_ritz']) for dom, rs in ritz.items()}
    cols = ['kind', 'domain', 'study', 'tag', 'nsec', 'q90', 'rmin', 'n_rings', 'pz_radius', 'nfree', 'npass', 'fe_order', 'nref', 'tip_rings', 'nloc', 'p', 'nq', 'qfac',
            'theta_max', 'n_tri', 'n_active', 'n_centres', 'N_functionals', 'fe_dofs', 'rep_defect', 'identity_defect', 'max_abs_w_active',
            'corner_constants', 'fan_closed_form_per_corner', 'kb_per_corner', 'corner_const_max', 'kappa_b',
            'kappa0_pass', 'kappa0_last_fail', 'gap_kappa0_minus_kappa_b', 'lambda_at_pass', 'eps_at_pass', 'beta2_lower', 'beta_lower',
            'ritz_deg', 'ritz_singular', 'ritz_ng', 'ritz_ndim', 'kappa_ritz', 'beta2_upper_ritz', 'beta_upper_ritz', 'status', 'runtime_s', 'machine']
    rows = []
    for f in sorted(glob.glob(os.path.join(d, 'run_*.json'))):
        r = json.load(open(f)); c = r['config']; b = best.get(r['domain'])
        tp = [t for t in r['tests'] if t['passed']]; tp = min(tp, key=lambda t: t['k0']) if tp else None
        rows.append(dict(kind='multiplier_upper', domain=r['domain'], study=r.get('tag', '').split(':')[0], tag=r.get('tag', ''),
            nsec=c['nsec'], q90=c['q90'], rmin=c['rmin'], n_rings=max(r['n_rings']), pz_radius=max(r['pz_radius']), nfree=c['nfree'], npass=c['npass'],
            nref=c['nref'], tip_rings=c['tip_rings'], nloc=c.get('nloc', 0), fe_order=c.get('fe_order', 1), p=c['p'], nq=c['nq'], qfac=c.get('qfac', 0.0), theta_max=r['theta_max'], n_tri=r['n_tri'], n_active=r['n_active'],
            n_centres=r['n_centres'], N_functionals=r['N'], fe_dofs=r['fe_dofs'], rep_defect=r['rep_defect'], identity_defect=r['identity_defect'],
            max_abs_w_active=r['max_w_active'], corner_constants=' '.join(f'{x:.5f}' for x in r['corner_constants']),
            fan_closed_form_per_corner=' '.join(f'{x:.5f}' for x in r['kb_closed_form']), kb_per_corner=' '.join(f'{x:.5f}' for x in r['kb_corner']),
            corner_const_max=r['corner_const_max'],
            kappa_b=r['kappa_b'], kappa0_pass=r['kappa0'], kappa0_last_fail=r.get('last_fail'),
            gap_kappa0_minus_kappa_b=(r['kappa0']-r['kappa_b']) if r['kappa0'] else None,
            lambda_at_pass=tp['lam0'] if tp else None, eps_at_pass=(tp['total']-tp['lam0']) if tp else None,
            beta2_lower=r.get('beta2_lower'), beta_lower=r.get('beta_lower'),
            ritz_deg=b['deg'] if b else None, ritz_singular=b['singular'] if b else None, ritz_ng=b['ng'] if b else None, ritz_ndim=b['ndim'] if b else None,
            kappa_ritz=b['kappa_ritz'] if b else None, beta2_upper_ritz=(1-b['kappa_ritz'])/2 if b else None,
            beta_upper_ritz=float(np.sqrt((1-b['kappa_ritz'])/2)) if b else None,
            status='pass found' if r['kappa0'] else 'FAILED: no kappa0 below 0.995 passes', runtime_s=r['runtime_s'], machine=r.get('machine', 'lab')))
    for dom, rs in ritz.items():
        for r in rs:
            rows.append(dict(kind='ritz_lower', domain=dom, study='ritz', tag=f"deg{r['deg']}_{'sing' if r['singular'] else 'poly'}_ng{r['ng']}",
                ritz_deg=r['deg'], ritz_singular=r['singular'], ritz_ng=r['ng'], ritz_ndim=r['ndim'], kappa_ritz=r['kappa_ritz'],
                beta2_upper_ritz=(1-r['kappa_ritz'])/2, beta_upper_ritz=float(np.sqrt((1-r['kappa_ritz'])/2)),
                corner_const_max=float(Poly(DOMAINS[dom]).corner_constants().max()), status='floating point', runtime_s=r['runtime_s']))
    # reproduction of the prototype (square only, sampled representers), parsed from its log if present
    plog = os.path.join(d, 'prototype_reproduction.log')
    if os.path.exists(plog):
        import re
        for ln in open(plog):
            mm = re.match(r'^([0-9.]+) \(np\.float64\(([0-9.e+-]+)\), np\.float64\(([0-9.e+-]+)\)\) ([0-9.]+)', ln)
            if mm:
                k0, lam, eps, t = (float(x) for x in mm.groups()); ok = lam + eps <= 1
                rows.append(dict(kind='prototype_test', domain='square', study='prototype', tag=f'prototype kappa0={k0}', nsec=16, q90=0.7, rmin=0.02,
                    nfree=2, npass=3, fe_order=1, nref=3, p=12, nq=1, N_functionals=2704, fe_dofs=49793, kappa0_pass=k0 if ok else None,
                    kappa0_last_fail=None if ok else k0, lambda_at_pass=lam, eps_at_pass=eps, beta2_lower=(1-k0)/2 if ok else None,
                    beta_lower=float(np.sqrt((1-k0)/2)) if ok else None, status='pass' if ok else 'fail', runtime_s=t))
    # reference values quoted from the literature / closed forms (not computed by this pipeline)
    rows.append(dict(kind='reference', domain='square', study='reference', tag='Horgan-Payne lower bound beta^2 >= sin^2(pi/8)',
                     beta2_lower=float(np.sin(np.pi/8)**2), beta_lower=float(np.sin(np.pi/8)), status='closed form'))
    for dom in DOMAINS:
        cc = float(Poly(DOMAINS[dom]).corner_constants().max())
        rows.append(dict(kind='reference', domain=dom, study='reference', tag='corner (essential spectrum) bound: kappa >= max |sin omega|/omega',
                         corner_const_max=cc, beta2_upper_ritz=(1-cc)/2, beta_upper_ritz=float(np.sqrt((1-cc)/2)), status='closed form'))
    with open(out, 'w', newline='') as fh:
        wr = csv.DictWriter(fh, fieldnames=cols); wr.writeheader()
        for r in rows: wr.writerow({k: r.get(k) for k in cols})
    print('wrote', out, len(rows), 'rows')

if __name__ == '__main__':
    main(sys.argv[1:])
