#!/usr/bin/env python
"""lbb_polygon_build_data.py (version 2, + rectangle family rect_r<p>_<q> = (0,2)x(0,2p/q)) -- floating-point ORACLE producing certificate data for lbb_polygon_certify.py.
NOT on the proof path: the verifier re-checks every property of the data exactly.

Version 2: (a) domains with holes (boundary = outer polygon, counter-clockwise, plus holes, clockwise);
           (b) multipliers of class Z (homogeneous corner fans with two edge sectors carrying the reflection multiplier).
Mesh / multiplier construction of the designs 'two-ring' / 'three-ring' follows lbb2d_polygon_pipeline.py (colleague's
floating-point pipeline, needs cvxpy + CLARABEL); the mesh generator is re-implemented here for several boundary components.
Restricted to boundaries with axis-parallel sides and dyadic vertices (the verifier accepts any dyadic polygons and nodal values).

Output (npz): K, Km, p, eta_log2, nref; poly (integer vertices of all boundary components, units 2^-K), poly_len (number of
vertices of each component; component 0 = outer boundary); mesh P (units 2^-K), tri; multiplier Mre + i*Mim (units 2^-Km);
passive flags pas; active cells as (parent triangle cell_par, red-refinement path cell_path); Taylor centres cen, the centre of
each cell (assign), normalisation radii r_int, disk radii R_int <= dist(centre, boundary), representer radii Rrep.
Class Z only (used by lbb_polygon_check_classz.py, not by the verifier): cz_corner, cz_idx_<i>, cz_jz, cz_n, cz_gamma.
"""
import sys, os, math, argparse
import numpy as np
from fractions import Fraction
from scipy.spatial import Delaunay, cKDTree
import scipy.sparse as sp, scipy.sparse.linalg as spla
import lbb2d_polygon_pipeline as pp

DOMAINS = {'square': [[(-1, -1), (1, -1), (1, 1), (-1, 1)]],
           'rect2x1': [[(0, 0), (2, 0), (2, 1), (0, 1)]],
           'lshape': [[(-1, -1), (1, -1), (1, 0), (0, 0), (0, 1), (-1, 1)]],
           'sqhole': [[(-1, -1), (1, -1), (1, 1), (-1, 1)], [(-0.5, -0.5), (-0.5, 0.5), (0.5, 0.5), (0.5, -0.5)]]}

# rectangle family R_r = (0,1) x (0,r), scaled by 2: (0,2) x (0,2r), dyadic r (added for the rectangle-family study)
from fractions import Fraction as _F
for _r in ('1', '7/8', '3/4', '5/8', '9/16', '1/2', '3/8', '1/4'):
    _h = float(2*_F(_r)); _f = _F(_r)
    DOMAINS['rect_r%d_%d' % (_f.numerator, _f.denominator)] = [[(0, 0), (2, 0), (2, _h), (0, _h)]]
    DOMAINS['rectc_r%d_%d' % (_f.numerator, _f.denominator)] = [[(-1, -_h/2), (1, -_h/2), (1, _h/2), (-1, _h/2)]]   # centred copy (-1,1)x(-r,r): |coordinates| <= 1 (int64 range at nref 3)

class MPoly(pp.Poly):
    """polygonal domain with holes: component 0 counter-clockwise, holes clockwise (Omega on the left of every side)"""
    def __init__(self, comps):
        V = []; nxt = []; prv = []; o = 0
        for c in comps:
            n = len(c); V += list(c); nxt += [o + (i+1) % n for i in range(n)]; prv += [o + (i-1) % n for i in range(n)]; o += n
        V = np.asarray(V, dtype=complex); self.nxt = np.array(nxt); self.prv = np.array(prv)
        self.V, self.n = V, len(V); self.Vn = V[self.nxt]
        self.area = 0.5*np.sum((V.conj()*self.Vn).imag); assert self.area > 0
        self.L = np.abs(self.Vn - V); self.t = (self.Vn - V)/self.L; self.nin = 1j*self.t
        self.omega = np.angle(-self.t[self.prv]/self.t) % (2*np.pi)
        self.diam = np.abs(V[:, None]-V[None, :]).max()
        g = self._grid(self.diam/200.); self.inradius = self.bdist(g).max()

def inpoly(z, verts):
    x, y = z.real, z.imag; c = np.zeros(len(z), bool)
    for a, b in zip(verts, np.roll(verts, -1)):
        cond = (a.imag > y) != (b.imag > y)
        with np.errstate(divide='ignore', invalid='ignore'):
            xi = a.real + (y - a.imag)*(b.real - a.real)/(b.imag - a.imag)
        c ^= cond & (x < xi)
    return c

def build_mesh(poly, nsec=16, q90=0.7, rmin=0.02, hc_rel=0.2, fan_frac=0.5, nsec_mode='angle', cz=None, S=None):
    """as lbb2d_polygon_pipeline.build_mesh, for several boundary components; cz = dict(n, gamma, q, r0, R1, B): class-Z fans with
    rays through dyadic direction vectors (grid 2^-B) and dyadic ring scales (grid 2^-(K-B)): fan nodes = corner + s_j * D_l."""
    V, nv = poly.V, poly.n
    Z = list(V); nfan = [-1]*nv; nring = [-1]*nv; nray = [-1]*nv; ncorner = list(range(nv))
    fans = []; tris = []; tfan = []
    hc = hc_rel*poly.inradius
    for v in range(nv):
        om = poly.omega[v]; vm = poly.prv[v]
        sd = poly.segdist(np.array([V[v]]))[0]; other = [k for k in range(nv) if k not in (v, vm)]
        rmax = min(fan_frac*min(poly.L[v], poly.L[vm]), 0.5*sd[other].min() if other else np.inf)
        if cz is None:
            n = nsec if nsec_mode == 'equal' else max(4, 2*int(np.ceil(nsec*om/np.pi - 1e-9)))
            q = 1.0/(1.0 + (1.0/q90 - 1.0)*np.sin(min(om, np.pi)/2)/np.sin(np.pi/4))
            nr = int(np.ceil(np.log(rmin)/np.log(q) - 1e-9))
            radii = rmax*q**(nr - np.arange(nr+1.0))                      # ascending; radii[0] innermost
            rays = poly.t[v]*np.exp(1j*om*np.arange(n+1)/n)
        else:
            B = cz['B']; Bs = int(round(math.log2(S))) - B; n = cz['n'] + 2; q = cz['q']; g = cz['gamma']
            th = np.concatenate([[0.0], g + (om - 2*g)*np.arange(cz['n']+1)/cz['n'], [om]])
            d = (np.rint(np.cos(th)*2**B) + 1j*np.rint(np.sin(th)*2**B))/2**B
            rays = poly.t[v]*d
            rmax = min(rmax, cz['R1'])
            nr = int(np.ceil(np.log(cz['r0']/rmax)/np.log(q) - 1e-9))
            radii = np.rint(rmax*q**(nr - np.arange(nr+1.0))*2**Bs)/2**Bs
            assert np.all(np.diff(radii) > 0) and radii[0] > 0
            rmax = radii[-1]
        idx = np.zeros((nr+1, n+1), int)
        for j in range(nr+1):
            for l in range(n+1):
                idx[j, l] = len(Z); Z.append(V[v] + radii[j]*rays[l]); nfan.append(v); nring.append(j); nray.append(l); ncorner.append(-1)
        ctri = []
        for l in range(n):
            ctri.append(len(tris)); tris.append((v, idx[0, l], idx[0, l+1])); tfan.append(v)
        for j in range(nr):
            for l in range(n):
                a, b, c, d_ = idx[j, l], idx[j+1, l], idx[j+1, l+1], idx[j, l+1]
                if 2*l < n: tris += [(a, b, d_), (b, c, d_)]
                else:       tris += [(a, b, c), (a, c, d_)]
                tfan += [v, v]
        fans.append(dict(v=v, omega=om, n=n, q=q, nr=nr, radii=radii, rmax=rmax, idx=idx, ctri=np.array(ctri), rays=rays))
    nfanpts = len(Z)
    outer = [f['idx'][f['nr'], :] for f in fans]
    for k in range(nv):
        g = poly.L[k] - fans[k]['rmax'] - fans[poly.nxt[k]]['rmax']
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
    remap = np.arange(len(Z)); tree = cKDTree(np.c_[Z[oidx].real, Z[oidx].imag])
    for i, j in tree.query_pairs(1e-9*poly.diam):
        a, b = sorted((oidx[i], oidx[j])); remap[b] = remap[a]
    ou = np.unique(remap[oidx])
    dl = Delaunay(np.c_[Z[ou].real, Z[ou].imag]).simplices
    zc = Z[ou][dl].mean(axis=1); ok = poly.inside(zc)
    for f in fans:                                                    # drop triangles inside a fan polygon
        ok &= ~inpoly(zc, np.concatenate([[V[f['v']]], Z[f['idx'][f['nr'], :]]]))
    a3 = Z[ou][dl]; ar = 0.5*np.abs(((a3[:, 1]-a3[:, 0]).conj()*(a3[:, 2]-a3[:, 0])).imag)
    ok &= ar > 1e-12*poly.diam**2
    tri = np.concatenate([remap[np.array(tris)], ou[dl[ok]]]); tfan = np.concatenate([tfan, -np.ones(ok.sum(), int)])
    used = np.unique(tri); new = -np.ones(len(Z), int); new[used] = np.arange(len(used))
    tri = new[tri]; Z = Z[used]
    nfan, nring, nray, ncorner = (np.array(x)[used] for x in (nfan, nring, nray, ncorner))
    for f in fans: f['idx'] = new[remap[f['idx']]]
    tri, area, dzb = pp.geom(Z, tri)
    assert abs(area.sum() - poly.area) < 1e-9*poly.area, ('mesh does not tile the domain', area.sum(), poly.area)
    onb = pp.boundary_nodes(tri, len(Z))
    assert np.all(poly.bdist(Z[onb]) < 1e-9*poly.diam) and np.all(poly.bdist(Z[~onb]) > 1e-12*poly.diam)
    return dict(poly=poly, z=Z, tri=tri, area=area, dzb=dzb, onb=onb, fans=fans, nfan=nfan, nring=nring, nray=nray,
                ncorner=ncorner, tfan=tfan, hc=hc)

def node_labels(mesh):
    """as lbb2d_polygon_pipeline.node_labels, for several boundary components"""
    poly, z = mesh['poly'], mesh['z']; nv = poly.n; nn = len(z)
    sd = poly.segdist(z); order = np.argsort(sd, axis=1); k1, k2 = order[:, 0], order[:, 1]
    d1, d2 = sd[np.arange(nn), k1], sd[np.arange(nn), k2]
    label = k1.copy(); tie = np.abs(d1 - d2) < 1e-9*poly.diam
    for i in np.where(tie & (mesh['nfan'] < 0) & ~mesh['onb'])[0]:
        a, b = k1[i], k2[i]
        v = b if poly.prv[b] == a else (a if poly.prv[a] == b else None)   # shared vertex (start of side v)
        if v is None: continue
        if abs(abs(z[i]-poly.V[v]) - d1[i]) < 1e-9*poly.diam:            # nearest point is the vertex itself
            ang = np.angle((z[i]-poly.V[v])/poly.t[v]) % (2*np.pi); om = poly.omega[v]
            if abs(ang - om/2) > 1e-9: tie[i] = False; label[i] = v if ang < om/2 else poly.prv[v]
    for f in mesh['fans']:
        v, n = f['v'], f['n']; s = (mesh['nfan'] == v) & (mesh['nring'] >= 0)
        l = mesh['nray'][s]
        label[s] = np.where(2*l <= n, v, poly.prv[v]); tie[s] = (2*l == n)
    tie &= ~mesh['onb']
    onedge = sd < 1e-9*poly.diam
    return label, tie, onedge

def fan_values(D):
    """generalised fan of the convergence note (sectors need not be equal): D = direction vectors of the rays (complex).
    Returns M_l = m(D_l) (complex), the sector values w_l (l = 1..len(D)-1) and kappa_fan = |E_last - E_0| / sum_middle |E_l - E_{l-1}|."""
    E = np.conj(D)/D; dE = np.diff(E); mid = np.arange(1, len(dE)-1)
    kf = abs(E[-1]-E[0])/np.abs(dE[mid]).sum(); u = (E[-1]-E[0])/abs(E[-1]-E[0])
    w = np.zeros(len(dE), complex); w[mid] = kf*u*np.conj(dE[mid])/np.abs(dE[mid])
    N = np.concatenate([[0], np.cumsum((1-w)*dE)])
    assert abs(N[-1]) < 1e-12
    return D*N, w, kf

def build_multiplier_cz(mesh, cz, S, free_mode='tie', verbose=True):
    """class Z: fan values on rings 0..jz of every corner fan; interior nodes adjacent to a boundary node: reflection multiplier of
    that side; remaining nodes: free (free_mode 'all') or reflection multiplier of the nearest side except tie nodes and the fan
    nodes beyond ring jz (free_mode 'tie'); free values by weighted least squares of |w|.  Passive = triangles meeting the boundary."""
    poly, z, tri, area, dzb, onb = (mesh[k] for k in ('poly', 'z', 'tri', 'area', 'dzb', 'onb'))
    nn, nt, nv = len(z), len(tri), poly.n
    label, tie, onedge = node_labels(mesh)
    kind = np.zeros(nn, int)                    # 0 boundary, 1 fan (class Z), 2 reflection (side = lab), 3 free
    lab = label.copy(); m = np.zeros(nn, complex); fanM = {}
    kind[~onb] = 3
    kfs = []
    for f in mesh['fans']:
        v = f['v']; jz = f['nr'] - cz['trans']; assert jz >= 0
        Mv, wv, kf = fan_values(f['rays']); kfs.append(kf)
        Bm = cz['Bm']; Mr = (np.rint(Mv.real*2**Bm) + 1j*np.rint(Mv.imag*2**Bm))/2**Bm
        f['jz'] = jz; f['Mint'] = np.c_[np.rint(Mv.real*2**Bm), np.rint(Mv.imag*2**Bm)].astype(np.int64); f['kf'] = kf; f['wsec'] = wv
        for j in range(jz+1):
            for l in range(1, f['n']):
                i = f['idx'][j, l]
                if l == 1: kind[i] = 2; lab[i] = v
                elif l == f['n']-1: kind[i] = 2; lab[i] = poly.prv[v]
                else: kind[i] = 1; m[i] = f['radii'][j]*Mr[l]; fanM[i] = (v, j, l)
    # interior nodes adjacent to a boundary node (not a corner): reflection multiplier of its side
    adjside = [set() for _ in range(nn)]
    iscorner = mesh['ncorner'] >= 0
    for T in tri:
        for a in T:
            if onb[a] and not iscorner[a]:
                ks = np.where(onedge[a])[0]; assert len(ks) == 1
                for b in T:
                    if not onb[b]: adjside[b].add(int(ks[0]))
    for i in range(nn):
        if onb[i] or not adjside[i]: continue
        assert len(adjside[i]) == 1, 'interior node adjacent to two sides outside the fans'
        k = adjside[i].pop()
        if kind[i] == 1: raise AssertionError('class-Z fan node on a middle ray is adjacent to the boundary')
        if kind[i] == 2: assert lab[i] == k
        kind[i] = 2; lab[i] = k
    if free_mode == 'tie':
        outer = np.zeros(nn, bool)
        for f in mesh['fans']: outer[f['idx'][f['jz']+1:, :].ravel()] = True
        fr = (kind == 3) & (tie | outer)
        kind[(kind == 3) & ~fr] = 2                                   # reflection multiplier of the nearest side (lab = label)
    r2 = kind == 2
    m[r2] = np.array([poly.refl(z[i], lab[i]) for i in np.where(r2)[0]]).ravel() if r2.any() else 0
    free = kind == 3
    fi = np.where(free)[0]; pos = -np.ones(nn, int); pos[fi] = np.arange(len(fi))
    w0 = 1 - np.sum(dzb*np.where(free[tri], 0, m[tri]), axis=1)
    dc = np.abs(z[tri].mean(axis=1)[:, None] - poly.V[None, :]).min(axis=1)
    wgt = area/dc**2
    rows = np.where(free[tri].any(axis=1))[0]
    if len(fi):
        I = []; J = []; Vv = []
        for c in range(3):
            sel = free[tri[rows, c]]
            I += list(np.where(sel)[0]); J += list(pos[tri[rows[sel], c]]); Vv += list(-dzb[rows[sel], c])
        A = sp.csr_matrix((Vv, (I, J)), shape=(len(rows), len(fi)), dtype=complex)
        Wd = sp.diags(wgt[rows])
        u = spla.spsolve((A.conj().T @ Wd @ A).tocsc(), -(A.conj().T @ (wgt[rows]*w0[rows])))
        m[fi] = u
    w = 1 - np.sum(dzb*m[tri], axis=1)
    bt = onb[tri].any(axis=1); pas = bt.copy()
    aw = np.abs(w)
    out = dict(mesh)
    out.update(m=m, w=w, pas=pas, act=~pas, kb=float(aw[pas].max()), free=free, label=lab, kind=kind, fanM=fanM, kfs=kfs)
    if verbose:
        print(f"  class-Z multiplier: {nt} triangles, {len(fi)} free nodes, kappa_fan per corner {np.round(kfs, 6)}, max|w| passive {aw[pas].max():.6f}, "
              f"max|w| not passive {aw[~pas].max():.4f}, triangles with |w|>1e-9 not passive: {(~pas & (aw > 1e-9)).sum()}", flush=True)
    return out

def children(T):
    a, b, c = T; ab = (a+b)/2; bc = (b+c)/2; ca = (c+a)/2
    return [(a, ab, ca), (ab, b, bc), (ca, bc, c), (ab, bc, ca)]

def build(domain, K=24, Km=44, nsec=16, rmin=0.02, nfree=2, npass=3, theta_max=0.4, p=12, eta_log2=12, nref=1, repfac=0.97, max_split=3,
          hc_rel=0.2, cz=None, free_mode='tie', fan_frac=0.5, q90=0.7):
    S = 1 << K
    comps = DOMAINS[domain]
    Vint = np.array([(int(round(x*S)), int(round(y*S))) for c in comps for (x, y) in c], dtype=np.int64)
    plen = np.array([len(c) for c in comps], dtype=np.int64)
    poly = MPoly([[complex(x, y) for (x, y) in c] for c in comps])
    assert np.allclose(poly.V, (Vint[:, 0] + 1j*Vint[:, 1])/S)
    mesh = build_mesh(poly, nsec=nsec, rmin=rmin, hc_rel=hc_rel, cz=cz, S=S, fan_frac=fan_frac, q90=q90)
    Pint = np.c_[np.rint(mesh['z'].real*S), np.rint(mesh['z'].imag*S)].astype(np.int64)
    zr = (Pint[:, 0] + 1j*Pint[:, 1])/S
    if cz is not None:
        for f in mesh['fans']: assert np.abs(zr[f['idx']] - mesh['z'][f['idx']]).max() == 0, 'class-Z fan nodes must be grid points'
    tri, area, dzb = pp.geom(zr, mesh['tri'])
    assert (tri == mesh['tri']).all()
    mesh.update(z=zr, area=area, dzb=dzb)
    nv = len(Vint); Sm = 1 << Km
    if cz is None:
        lab3 = node_labels(mesh)
        pp.node_labels = lambda m_: lab3
        M = pp.build_multiplier(mesh, nfree=nfree, npass=npass, verbose=True)
        label = lab3[0]; isfree = M['free']; isrefl = ~M['free'] & ~M['onb']; fanM = {}
    else:
        M = build_multiplier_cz(mesh, cz, S, free_mode=free_mode)
        label = M['label']; isfree = M['kind'] == 3; isrefl = M['kind'] == 2; fanM = M['fanM']
    Mre = np.zeros(len(zr), dtype=object); Mim = np.zeros(len(zr), dtype=object)
    fan_by_v = {f['v']: f for f in mesh['fans']}
    for i in range(len(zr)):
        if M['onb'][i]: Mre[i] = 0; Mim[i] = 0; continue
        if isfree[i]:
            Mre[i] = int(round(M['m'][i].real*Sm)); Mim[i] = int(round(M['m'][i].imag*Sm)); continue
        if i in fanM:
            v, j, l = fanM[i]; f = fan_by_v[v]; Bs = K - cz['B']
            s_int = int(round(f['radii'][j]*2**Bs)); sh = Km - Bs - cz['Bm']; assert sh >= 0
            Mre[i] = s_int*int(f['Mint'][l, 0])*(1 << sh); Mim[i] = s_int*int(f['Mint'][l, 1])*(1 << sh); continue
        assert isrefl[i]
        k = label[i]; x0, y0 = Vint[k]; x1, y1 = Vint[poly.nxt[k]]
        sx = int(np.sign(x1-x0)); sy = int(np.sign(y1-y0)); assert (sx == 0) != (sy == 0), 'axis-parallel sides only'
        d = -(int(Pint[i, 0])-int(x0))*sy + (int(Pint[i, 1])-int(y0))*sx          # signed distance (units 2^-K), inward normal n=(-sy,sx)
        Mre[i] = 2*d*(-sy)*(1 << (Km-K)); Mim[i] = 2*d*(-sx)*(1 << (Km-K))        # 2 d conj(n)
    assert max(abs(int(v)) for v in Mre) < 2**62 and max(abs(int(v)) for v in Mim) < 2**62
    Mre = Mre.astype(np.int64); Mim = Mim.astype(np.int64)
    nz = np.zeros(len(tri), bool)
    for t, T in enumerate(tri):
        x = [int(Pint[v, 0]) for v in T]; y = [int(Pint[v, 1]) for v in T]
        sr = 0; si = 0
        for i in range(3):
            ex = x[(i+2) % 3]-x[(i+1) % 3]; ey = y[(i+2) % 3]-y[(i+1) % 3]
            sr += int(Mre[T[i]])*ex - int(Mim[T[i]])*ey; si += int(Mre[T[i]])*ey + int(Mim[T[i]])*ex
        cross = (x[1]-x[0])*(y[2]-y[0]) - (y[1]-y[0])*(x[2]-x[0])
        nz[t] = not (sr == 0 and si == -2*cross*(1 << (Km-K)))
    pas = M['pas'].copy()
    act = np.where(nz & ~pas)[0]
    # ---- cells (red-refinement paths) and greedy cover by Taylor centres
    cz_ = [tuple(zr[tri[t]]) for t in act]; cpar = list(act); cpath = [() for _ in act]; nsplit = 0
    while True:
        Z = np.array(cz_)
        cand = np.concatenate([Z.mean(axis=1), 0.5*(Z[:, 0]+Z[:, 1]), 0.5*(Z[:, 1]+Z[:, 2]), 0.5*(Z[:, 2]+Z[:, 0]), Z.ravel()])
        cand = np.unique(np.rint(cand.real*S) + 1j*np.rint(cand.imag*S))/S
        Rc = (np.floor(poly.bdist(cand)*S) - 1)/S; cand, Rc = cand[Rc > 0], Rc[Rc > 0]
        dmax = np.zeros((len(cand), len(Z)), dtype=np.float32)
        for k in range(3): np.maximum(dmax, np.abs(cand[:, None] - Z[None, :, k]).astype(np.float32), out=dmax)
        th = dmax/Rc[:, None].astype(np.float32); cov = th <= theta_max
        bad = ~cov.any(axis=0)
        if bad.any() and nsplit < max_split:
            nz_, np_, nq_ = [], [], []
            for i in range(len(cz_)):
                if bad[i]:
                    for j, ch in enumerate(children(cz_[i])): nz_.append(ch); np_.append(cpar[i]); nq_.append(cpath[i] + (j,))
                else: nz_.append(cz_[i]); np_.append(cpar[i]); nq_.append(cpath[i])
            cz_, cpar, cpath = nz_, np_, nq_; nsplit += 1; continue
        break
    if bad.any():
        for t in np.where(bad)[0]: cov[th[:, t].argmin(), t] = True
    unc = np.ones(len(cz_), bool); sel = []
    while unc.any():
        cnt = cov[:, unc].sum(axis=1); best = cnt.max(); ties = np.where(cnt == best)[0]
        i = ties[np.argmin([th[j, unc & cov[j]].max() for j in ties])] if len(ties) < 50 else ties[0]
        sel.append(i); unc &= ~cov[i]
    sel = np.array(sel)
    ths = np.where(cov[sel], th[sel], np.inf); own = ths.argmin(axis=0)
    used = np.unique(own); remap = -np.ones(len(sel), int); remap[used] = np.arange(len(used)); own = remap[own]; sel = sel[used]
    cen = np.c_[np.rint(cand[sel].real*S), np.rint(cand[sel].imag*S)].astype(np.int64)
    R_int = np.rint(Rc[sel]*S).astype(np.int64)
    Zc = np.array(cz_)
    r_int = np.array([int(math.ceil(np.abs(Zc[own == k] - cand[sel[k]]).max()*S)) + 1 for k in range(len(sel))], dtype=np.int64)
    Rrep = np.floor(repfac*R_int).astype(np.int64)
    Rrep = np.maximum(Rrep - (37*np.arange(len(Rrep)) % 101), (Rrep+1)//2)   # generic radii: symmetric centre pairs would otherwise produce
                                                                             # circle intersections exactly on mesh edges (verifier: 'Ambiguous')
    L = max(len(q) for q in cpath) if cpath else 0
    path = -np.ones((len(cpath), max(L, 1)), dtype=np.int8)
    for i, q in enumerate(cpath): path[i, :len(q)] = q
    out = dict(K=K, Km=Km, p=p, eta_log2=eta_log2, nref=nref, poly=Vint, poly_len=plen, P=Pint, tri=tri.astype(np.int64), Mre=Mre, Mim=Mim, pas=pas,
               cell_par=np.array(cpar, dtype=np.int64), cell_path=path, cen=cen, assign=own.astype(np.int64), r_int=r_int, R_int=R_int, Rrep=Rrep)
    if cz is not None:
        out.update(cz_corner=np.array([f['v'] for f in mesh['fans']], dtype=np.int64), cz_jz=np.array([f['jz'] for f in mesh['fans']], dtype=np.int64),
                   cz_n=np.int64(cz['n']), cz_gamma=np.float64(cz['gamma']))
        for i, f in enumerate(mesh['fans']): out['cz_idx_%d' % i] = f['idx'].astype(np.int64)
    info = dict(domain=domain, n_tri=len(tri), n_active=len(act), n_cells=len(cz_), n_centres=len(cen), N=len(cen)*(p+1),
                theta_max=float((r_int/R_int).max()), kb_float=M['kb'], nsplit=nsplit, max_w_active=float(np.abs(M['w'][act]).max()) if len(act) else 0.0)
    return out, info

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--domain', default='square'); ap.add_argument('--out', required=True)
    for k, v in dict(K=24, Km=44, nsec=16, rmin=0.02, nfree=2, npass=3, theta_max=0.4, p=12, eta_log2=12, nref=1, hc_rel=0.2, max_split=3).items():
        ap.add_argument('--'+k, type=type(v), default=v)
    ap.add_argument('--classz', default=None, help='n,gamma,q,r0,R1  (class-Z fans: n middle sectors, edge sector angle gamma, ring ratio q, tip radius r0, fan radius R1)')
    ap.add_argument('--cz_B', type=int, default=10); ap.add_argument('--cz_Bm', type=int, default=36); ap.add_argument('--cz_trans', type=int, default=1)
    ap.add_argument('--free_mode', default='tie')
    ap.add_argument('--fan_frac', type=float, default=0.5); ap.add_argument('--q90', type=float, default=0.7)   # rectangle-family study: fan radius / ring ratio (defaults = previous behaviour)
    a = ap.parse_args()
    cz = None
    if a.classz:
        n_, g_, q_, r0_, R1_ = a.classz.split(',')
        cz = dict(n=int(n_), gamma=float(g_), q=float(q_), r0=float(r0_), R1=float(R1_), B=a.cz_B, Bm=a.cz_Bm, trans=a.cz_trans)
    out, info = build(a.domain, K=a.K, Km=a.Km, nsec=a.nsec, rmin=a.rmin, nfree=a.nfree, npass=a.npass, theta_max=a.theta_max, p=a.p,
                      eta_log2=a.eta_log2, nref=a.nref, hc_rel=a.hc_rel, max_split=a.max_split, cz=cz, free_mode=a.free_mode,
                      fan_frac=a.fan_frac, q90=a.q90)
    np.savez_compressed(a.out, **out)
    print('written', a.out, info)
