#!/usr/bin/env python
"""lbb_polygon_build_data.py -- floating-point ORACLE producing certificate data for lbb_polygon_certify.py.
NOT on the proof path: the verifier re-checks every property of the data exactly.
Uses mesh / multiplier construction of lbb2d_polygon_pipeline.py (colleague's floating-point pipeline; needs cvxpy+CLARABEL).
Restricted to polygons with axis-parallel sides and dyadic vertices (the verifier itself accepts any simple polygon
with dyadic vertices and any dyadic nodal values).

Output (npz): K, Km, p, eta_log2, nref; poly (integer vertices, units 2^-K, ccw); mesh P, tri; multiplier Mre+i*Mim
(units 2^-Km); passive flags; active cells as (parent triangle, red-refinement path); Taylor centres cen, the centre
of each cell (assign), normalisation radii r_int, disk radii R_int <= dist(centre, boundary), representer radii Rrep.
"""
import sys, os, math, argparse
import numpy as np
from fractions import Fraction
import lbb2d_polygon_pipeline as pp

DOMAINS = {'square': [(-1, -1), (1, -1), (1, 1), (-1, 1)],
           'rect2x1': [(0, 0), (2, 0), (2, 1), (0, 1)],
           'lshape': [(-1, -1), (1, -1), (1, 0), (0, 0), (0, 1), (-1, 1)]}

def children(T):
    a, b, c = T; ab = (a+b)/2; bc = (b+c)/2; ca = (c+a)/2
    return [(a, ab, ca), (ab, b, bc), (ca, bc, c), (ab, bc, ca)]

def build(domain, K=24, Km=44, nsec=16, rmin=0.02, nfree=2, npass=3, theta_max=0.4, p=12, eta_log2=12, nref=1, repfac=0.97, max_split=3):
    S = 1 << K
    Vint = np.array(DOMAINS[domain], dtype=np.int64)*S
    poly = pp.Poly([complex(x, y)/S for x, y in Vint])
    assert np.allclose(poly.V, (Vint[:, 0] + 1j*Vint[:, 1])/S), 'vertex order changed'
    mesh = pp.build_mesh(poly, nsec=nsec, rmin=rmin)
    label, tie, onedge = pp.node_labels(mesh)
    # round the vertices to the grid 2^-K (boundary nodes stay on their axis-parallel sides)
    Pint = np.c_[np.rint(mesh['z'].real*S), np.rint(mesh['z'].imag*S)].astype(np.int64)
    zr = (Pint[:, 0] + 1j*Pint[:, 1])/S
    tri, area, dzb = pp.geom(zr, mesh['tri'])
    assert (tri == mesh['tri']).all()
    mesh.update(z=zr, area=area, dzb=dzb)
    pp.node_labels = lambda m: (label, tie, onedge)
    M = pp.build_multiplier(mesh, nfree=nfree, npass=npass, verbose=True)
    # exact nodal values: fixed interior nodes = reflection multiplier of the nominal edge, boundary nodes 0, free nodes rounded
    nv = len(Vint); Sm = 1 << Km
    Mre = np.zeros(len(zr), dtype=np.int64); Mim = np.zeros(len(zr), dtype=np.int64)
    for i in range(len(zr)):
        if M['onb'][i]: continue
        if M['free'][i]:
            Mre[i] = int(round(M['m'][i].real*Sm)); Mim[i] = int(round(M['m'][i].imag*Sm)); continue
        k = label[i]; x0, y0 = Vint[k]; x1, y1 = Vint[(k+1) % nv]
        sx = int(np.sign(x1-x0)); sy = int(np.sign(y1-y0)); assert (sx == 0) != (sy == 0), 'axis-parallel sides only'
        d = -(int(Pint[i, 0])-int(x0))*sy + (int(Pint[i, 1])-int(y0))*sx          # signed distance (units 2^-K), inward normal n=(-sy,sx)
        Mre[i] = 2*d*(-sy)*(1 << (Km-K)); Mim[i] = 2*d*(-sx)*(1 << (Km-K))        # 2 d conj(n)
    # exact w to fix the active set exactly as the verifier will see it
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
    # ---- cells (red-refinement paths) and greedy cover by Taylor centres (adapted from the colleague's build_cells)
    cz = [tuple(zr[tri[t]]) for t in act]; cpar = list(act); cpath = [() for _ in act]; nsplit = 0
    while True:
        Z = np.array(cz)
        cand = np.concatenate([Z.mean(axis=1), 0.5*(Z[:, 0]+Z[:, 1]), 0.5*(Z[:, 1]+Z[:, 2]), 0.5*(Z[:, 2]+Z[:, 0]), Z.ravel()])
        cand = np.unique(np.rint(cand.real*S) + 1j*np.rint(cand.imag*S))/S              # centres on the grid 2^-K
        Rc = (np.floor(poly.bdist(cand)*S) - 1)/S; cand, Rc = cand[Rc > 0], Rc[Rc > 0]
        dmax = np.zeros((len(cand), len(Z)))
        for k in range(3): dmax = np.maximum(dmax, np.abs(cand[:, None] - Z[None, :, k]))
        th = dmax/Rc[:, None]; cov = th <= theta_max
        bad = ~cov.any(axis=0)
        if bad.any() and nsplit < max_split:
            nz_, np_, nq_ = [], [], []
            for i in range(len(cz)):
                if bad[i]:
                    for j, ch in enumerate(children(cz[i])): nz_.append(ch); np_.append(cpar[i]); nq_.append(cpath[i] + (j,))
                else: nz_.append(cz[i]); np_.append(cpar[i]); nq_.append(cpath[i])
            cz, cpar, cpath = nz_, np_, nq_; nsplit += 1; continue
        break
    if bad.any():
        for t in np.where(bad)[0]: cov[th[:, t].argmin(), t] = True
    unc = np.ones(len(cz), bool); sel = []
    while unc.any():
        cnt = cov[:, unc].sum(axis=1); best = cnt.max(); ties = np.where(cnt == best)[0]
        i = ties[np.argmin([th[j, unc & cov[j]].max() for j in ties])] if len(ties) < 50 else ties[0]
        sel.append(i); unc &= ~cov[i]
    sel = np.array(sel)
    ths = np.where(cov[sel], th[sel], np.inf); own = ths.argmin(axis=0)
    used = np.unique(own); remap = -np.ones(len(sel), int); remap[used] = np.arange(len(used)); own = remap[own]; sel = sel[used]
    cen = np.c_[np.rint(cand[sel].real*S), np.rint(cand[sel].imag*S)].astype(np.int64)
    R_int = np.rint(Rc[sel]*S).astype(np.int64)
    r_int = np.array([int(math.ceil(dmax[sel[k], own == k].max()*S)) + 1 for k in range(len(sel))], dtype=np.int64)
    Rrep = np.floor(repfac*R_int).astype(np.int64)
    L = max(len(q) for q in cpath) if cpath else 0
    path = -np.ones((len(cpath), max(L, 1)), dtype=np.int8)
    for i, q in enumerate(cpath): path[i, :len(q)] = q
    out = dict(K=K, Km=Km, p=p, eta_log2=eta_log2, nref=nref, poly=Vint, P=Pint, tri=tri.astype(np.int64), Mre=Mre, Mim=Mim, pas=pas,
               cell_par=np.array(cpar, dtype=np.int64), cell_path=path, cen=cen, assign=own.astype(np.int64), r_int=r_int, R_int=R_int, Rrep=Rrep)
    info = dict(domain=domain, n_tri=len(tri), n_active=len(act), n_cells=len(cz), n_centres=len(cen), N=len(cen)*(p+1),
                theta_max=float((r_int/R_int).max()), kb_float=M['kb'], nsplit=nsplit)
    return out, info

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--domain', default='square'); ap.add_argument('--out', required=True)
    for k, v in dict(K=24, Km=44, nsec=16, rmin=0.02, nfree=2, npass=3, theta_max=0.4, p=12, eta_log2=12, nref=1).items():
        ap.add_argument('--'+k, type=type(v), default=v)
    a = ap.parse_args()
    out, info = build(a.domain, K=a.K, Km=a.Km, nsec=a.nsec, rmin=a.rmin, nfree=a.nfree, npass=a.npass, theta_max=a.theta_max, p=a.p,
                      eta_log2=a.eta_log2, nref=a.nref)
    np.savez_compressed(a.out, **out)
    print('written', a.out, info)
