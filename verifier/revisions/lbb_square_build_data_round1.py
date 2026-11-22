#!/usr/bin/env python
"""lbb_square_build_data.py -- floating-point ORACLE that produces the certificate data file read by lbb_square_certify.py.
NOT on the proof path: the verifier re-checks every property of these data exactly.  (Needs numpy, scipy, cvxpy+CLARABEL.)

Output (npz): integer mesh vertices P (units 2^-K), triangles, integer multiplier nodal values Mre+i*Mim (units 2^-Km),
passive flags, Taylor centres cen (units 2^-K), the centre assigned to each active cell, covering radii r_int and
representer radii Rrep (units 2^-K), Taylor degree p, eta = 2^-eta_log2, corrector refinement level nref.
"""
import numpy as np, math, argparse
from fractions import Fraction

def build_mesh(K=20, nsec=16, q=0.7, rmin=0.02, rmax=1.0, hc=0.2):
    from scipy.spatial import Delaunay
    S = 1 << K
    nr = int(math.ceil(math.log(rmin/rmax)/math.log(q)))
    off = set()
    for j in range(nr+1):
        r = rmax*q**j
        for l in range(nsec//2 + 1):
            t = 0.5*math.pi*l/nsec
            X = int(round(S*r*math.cos(t))); Y = int(round(S*r*math.sin(t)))
            if l == nsec//2: Y = X
            off.add((X, Y)); off.add((Y, X))
    pts = set([(0, 0)])
    for (X, Y) in off | {(0, 0)}:
        x, y = -S + X, -S + Y
        for _ in range(4):
            pts.add((x, y)); x, y = -y, x
    n = int(round(1/hc))
    g = [int(round(k*hc*S)) for k in range(-n, n+1)]
    for x in g:
        for y in g:
            dmin = min(math.hypot(x - cx*S, y - cy*S) for cx in (-1, 1) for cy in (-1, 1))/S
            if dmin > rmax*1.05: pts.add((x, y))
    P = np.array(sorted(pts), dtype=np.int64)
    tri = Delaunay(P.astype(float)/S).simplices.astype(np.int64)
    a = P[tri]; d1 = a[:, 1]-a[:, 0]; d2 = a[:, 2]-a[:, 0]
    cr = d1[:, 0]*d2[:, 1] - d1[:, 1]*d2[:, 0]
    tri = tri[cr != 0]; cr = cr[cr != 0]
    tri = np.where(cr[:, None] < 0, tri[:, ::-1], tri)
    return P, tri

def optimise_multiplier(P, tri, K, Km=40, nfree_rings=2, npass_rings=3, slack=1e-7):
    """m = reflection multiplier 2*dist*conj(inward normal) of the nearest edge, except at free nodes (corner bisectors and
    the innermost rings) where it is optimised (second-order cone programmes); values rounded to the grid 2^-Km."""
    import cvxpy as cp
    S = 1 << K
    z = (P[:, 0] + 1j*P[:, 1])/float(S); zt = z[tri]
    area = 0.5*((zt[:, 1]-zt[:, 0]).conj()*(zt[:, 2]-zt[:, 0])).imag
    e = np.stack([zt[:, 2]-zt[:, 1], zt[:, 0]-zt[:, 2], zt[:, 1]-zt[:, 0]], axis=1)
    dzb = 1j*e/(4*area[:, None])
    x, y = P[:, 0], P[:, 1]
    d = np.stack([y+S, S-x, S-y, x+S], axis=1)
    k = d.argmin(axis=1); ds = np.sort(d, axis=1)
    onb = ds[:, 0] == 0; onbis = ds[:, 0] == ds[:, 1]
    nin = np.array([1j, -1, -1j, 1])
    CORN = np.array([-1-1j, 1-1j, 1+1j, -1+1j])
    rc = np.abs(z[:, None]-CORN[None, :]).min(axis=1)
    rs = np.sort(rc[rc > 1e-9]); rings = rs[np.concatenate([[True], np.diff(rs) > 1e-2*rs[1:]])]
    rfree, rpass = rings[nfree_rings-1], rings[npass_rings-1]
    rho = 2*d[np.arange(len(z)), k]/S*np.conj(nin[k])
    free = (~onb) & (onbis | (rc <= rfree*(1+1e-2)))
    mfix = np.where(onb, 0, rho)
    bt = onb[tri].any(axis=1)
    pas = bt | ((rc[tri].max(axis=1) <= rpass*(1+1e-2)) & ~onbis[tri].any(axis=1))
    ib, ii = np.where(pas)[0], np.where(~pas)[0]
    fi = np.where(free)[0]; pos = -np.ones(len(z), int); pos[fi] = np.arange(len(fi))
    w0 = 1 - np.sum(dzb*np.where(free[tri], 0, mfix[tri]), axis=1)
    Dm = np.zeros((len(tri), len(fi)), complex)
    for c in range(3):
        sel = free[tri[:, c]]; Dm[np.where(sel)[0], pos[tri[sel, c]]] -= dzb[sel, c]
    mf = cp.Variable(len(fi), complex=True); t = cp.Variable(); w = w0 + Dm @ mf
    cp.Problem(cp.Minimize(t), [cp.abs(w[ib]) <= t]).solve(solver=cp.CLARABEL); kb = float(t.value)
    cap = kb*(1+slack)
    cp.Problem(cp.Minimize(cp.sum(cp.multiply(area[ii], cp.square(cp.abs(w[ii])))) + 100*cp.sum(cp.multiply(area[ib], cp.abs(w[ib])))),
               [cp.abs(w[ib]) <= cap]).solve(solver=cp.CLARABEL)
    mv = mfix.astype(complex).copy(); mv[fi] = mf.value
    Sm = float(1 << Km)
    Mre = [int(round(v.real*Sm)) for v in mv]; Mim = [int(round(v.imag*Sm)) for v in mv]
    cn = [(0, -1), (-1, 0), (0, 1), (1, 0)]
    for j in range(len(z)):
        if not free[j]:
            if onb[j]: Mre[j] = 0; Mim[j] = 0
            else:
                v = 2*int(d[j, k[j]])*(1 << (Km-K)); Mre[j] = v*cn[k[j]][0]; Mim[j] = v*cn[k[j]][1]
    return np.array(Mre, dtype=np.int64), np.array(Mim, dtype=np.int64), pas, kb

def exact_w_nonzero(P, tri, Mre, Mim):
    out = []
    for T in tri:
        x = [int(P[v, 0]) for v in T]; y = [int(P[v, 1]) for v in T]
        sr = 0; si = 0
        for i in range(3):
            ex = x[(i+2) % 3]-x[(i+1) % 3]; ey = y[(i+2) % 3]-y[(i+1) % 3]
            sr += int(Mre[T[i]])*ex - int(Mim[T[i]])*ey; si += int(Mre[T[i]])*ey + int(Mim[T[i]])*ex
        cross = (x[1]-x[0])*(y[2]-y[0]) - (y[1]-y[0])*(x[2]-x[0])
        # w = 1 - i*(sr+i si)*2^(K-Km)/(2 cross): zero iff si = -2 cross 2^(Km-K) and sr = 0   (K, Km fixed below)
        out.append((sr, si, cross))
    return out

def choose_centres(P, tri, act, K, s0=0.023, ratio=1.45, nper=12, repfac=0.97):
    S = 1 << K
    cen = [(0, 0)]
    for k in range(nper):
        t = int(round(S*s0*ratio**k/math.sqrt(2)))
        if t >= S: break
        x, y = -S + t, -S + t
        for _ in range(4):
            cen.append((x, y)); x, y = -y, x
    cen = np.array(cen, dtype=np.int64)
    V = P[tri[act]].astype(np.float64)
    Rint = S - np.abs(cen).max(axis=1)
    d = np.sqrt(((V[:, :, None, :] - cen[None, None, :, :])**2).sum(axis=3)).max(axis=1)
    assign = (d/Rint[None, :]).argmin(axis=1)
    used = np.unique(assign)
    remap = -np.ones(len(cen), int); remap[used] = np.arange(len(used))
    cen = cen[used]; Rint = Rint[used]; assign = remap[assign]
    r_int = np.zeros(len(cen), dtype=np.int64)
    for a in range(len(cen)):
        dd = P[tri[act[assign == a]]].reshape(-1, 2) - cen[a]
        m2 = max(int(x)*int(x) + int(y)*int(y) for x, y in dd)
        r = math.isqrt(m2); r_int[a] = r + (r*r < m2)
    return cen, assign, r_int, np.floor(repfac*Rint).astype(np.int64)

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--out', default='lbb_square_cert_data.npz')
    ap.add_argument('--p', type=int, default=10); ap.add_argument('--nref', type=int, default=3); ap.add_argument('--eta_log2', type=int, default=12)
    args = ap.parse_args()
    K, Km = 20, 40
    P, tri = build_mesh(K=K)
    Mre, Mim, pas, kb = optimise_multiplier(P, tri, K, Km)
    nz = np.array([not (sr == 0 and si == -2*cr*(1 << (Km-K))) for sr, si, cr in exact_w_nonzero(P, tri, Mre, Mim)])
    act = np.where(nz & ~pas)[0]
    cen, assign, r_int, Rrep = choose_centres(P, tri, act, K)
    np.savez_compressed(args.out, K=K, Km=Km, nref=args.nref, p=args.p, eta_log2=args.eta_log2, P=P, tri=tri, Mre=Mre, Mim=Mim, pas=pas,
                        cen=cen, assign=assign, r_int=r_int, Rrep=Rrep)
    print('written', args.out, ': vertices', len(P), 'triangles', len(tri), 'active', len(act), 'centres', len(cen), 'float kb', kb)
