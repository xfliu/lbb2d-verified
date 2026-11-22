#!/usr/bin/env python
"""Independent floating-point quadrature check of sample entries of the Gram matrix R_up enclosed by lbb_polygon_certify.py
(P2 correctors).  Not part of the proof; shares no integration code with the verifier (only the mesh/node numbering convention).
    R[a,b] = ∫ (1/c) conj(k_a) k_b ,   k_a = D_a - d(chi_a)/dz - gamma_a ,  gamma_a = (∫ (1/c)(D_a - d chi_a/dz)) / ∫ (1/c)
d(chi)/dz is evaluated pointwise from the P2 basis functions; Gauss rules on fine triangles; triangles cut by a disk rim are
subdivided until every piece lies inside or outside each disk (centroid rule on the remaining rim pieces at the last level).
Usage: python lbb_polygon_check_gram.py --data cert_data.npz --dump dump.npz
"""
import numpy as np, argparse, math, sys
from numpy.polynomial.legendre import leggauss

def red_refine_int(P, tri):
    e = np.sort(np.concatenate([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]]), axis=1)
    ue, inv = np.unique(e, axis=0, return_inverse=True); inv = inv.reshape(3, -1).T + len(P)
    Pn = np.vstack([2*P, P[ue[:, 0]] + P[ue[:, 1]]])
    a, b, c = tri.T; ma, mb, mc = inv.T
    tn = np.concatenate([np.c_[a, mc, mb], np.c_[mc, b, ma], np.c_[mb, ma, c], np.c_[ma, mb, mc]])
    return Pn, tn, np.tile(np.arange(len(tri)), 4)

def p2_nodes(Pf, tf):
    e = np.sort(np.concatenate([tf[:, [1, 2]], tf[:, [2, 0]], tf[:, [0, 1]]]), axis=1)
    ue, inv = np.unique(e, axis=0, return_inverse=True); inv = inv.reshape(3, -1).T + len(Pf)
    return np.vstack([2*Pf, Pf[ue[:, 0]] + Pf[ue[:, 1]]]), np.concatenate([tf, inv], axis=1)

def gauss_tri(ng):
    x, w = leggauss(ng); u = (x+1)/2; wu = w/2
    U, V = np.meshgrid(u, u, indexing='ij')
    return (1-U).ravel(), (U*(1-V)).ravel(), (U*V).ravel(), (np.outer(wu*u, wu)).ravel()*2

def integrate(fun, Z, disks, ng, depth, nout):
    """sum over the triangles Z (n,3) of ∫ fun(z, owner): returns array (nout,) of totals"""
    l0, l1, l2, wr = gauss_tri(ng)
    tot = np.zeros(nout, complex)
    cur = Z; owner = np.arange(len(Z))
    for lev in range(depth+1):
        if len(cur) == 0: break
        area = 0.5*((cur[:, 1]-cur[:, 0]).conj()*(cur[:, 2]-cur[:, 0])).imag
        hmax = np.max(np.abs(cur - np.roll(cur, 1, axis=1)), axis=1)
        cutany = np.zeros(len(cur), bool)
        for (c, R) in disks:
            d = np.abs(cur - c)
            inside = (d < R).all(axis=1); outside = d.min(axis=1) > R + hmax
            cutany |= ~(inside | outside)
        good = np.where(~cutany)[0]
        for c0 in range(0, len(good), 4000):
            ss = good[c0:c0+4000]
            zq = cur[ss, 0, None]*l0 + cur[ss, 1, None]*l1 + cur[ss, 2, None]*l2
            v = fun(zq.ravel(), np.repeat(owner[ss], len(wr))).reshape(nout, len(ss), len(wr))
            tot += ((v*wr[None, None, :]).sum(axis=2)*area[ss][None, :]).sum(axis=1)
        rest = np.where(cutany)[0]
        if lev == depth:
            zc = cur[rest].mean(axis=1)
            tot += (fun(zc, owner[rest])*area[rest][None, :]).sum(axis=1)
            break
        a, b, c = cur[rest, 0], cur[rest, 1], cur[rest, 2]; ab = (a+b)/2; bc = (b+c)/2; ca = (c+a)/2
        cur = np.concatenate([np.stack([a, ab, ca], 1), np.stack([ab, b, bc], 1), np.stack([ca, bc, c], 1), np.stack([ab, bc, ca], 1)])
        owner = np.tile(owner[rest], 4)
    return tot

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--data', required=True); ap.add_argument('--dump', required=True)
    ap.add_argument('--depth', type=int, default=8); ap.add_argument('--tol', type=float, default=5e-6); ap.add_argument('--npairs', type=int, default=12); ap.add_argument('--pairs', default=None, help='explicit list a:b,a:b,...')
    args = ap.parse_args()
    D = np.load(args.data); Z = np.load(args.dump)
    K = int(D['K']); Km = int(D['Km']); nref = int(Z['nref']); p = int(D['p']); nb = p+1
    k0 = float(Z['kappa0'])
    P = D['P']; tri = D['tri']
    z = (P[:, 0] + 1j*P[:, 1])/2.0**K; zt = z[tri]
    areaT = 0.5*((zt[:, 1]-zt[:, 0]).conj()*(zt[:, 2]-zt[:, 0])).imag
    m = (D['Mre'] + 1j*D['Mim'])/2.0**Km
    e = np.stack([zt[:, 2]-zt[:, 1], zt[:, 0]-zt[:, 2], zt[:, 1]-zt[:, 0]], axis=1)
    w = 1 - np.sum(m[tri]*1j*e/(4*areaT[:, None]), axis=1)
    aw = np.abs(w); nz = aw > 1e-13
    cT = np.where(D['pas'] & nz, k0 - aw, k0)
    mw = ('weight' in Z.files) and (str(Z['weight']) == 'matrix')
    lossyT = D['pas'] & nz
    alT = np.where(lossyT, k0/(k0**2 - aw**2), 1/k0); omT = np.where(lossyT, w/(k0**2 - aw**2), 0)      # matrix weight: C^-1 = al I + W_om
    Pf, tf, par = P.copy(), tri.copy(), np.arange(len(tri))
    for _ in range(nref):
        Pf, tf, pp = red_refine_int(Pf, tf); par = par[pp]
    Pg, n6 = p2_nodes(Pf, tf)
    Kg = K + nref + 1
    zg = (Pg[:, 0] + 1j*Pg[:, 1])*2.0**-Kg
    ztf = zg[n6[:, :3]]
    area = 0.5*((ztf[:, 1]-ztf[:, 0]).conj()*(ztf[:, 2]-ztf[:, 0])).imag
    cf = cT[par]
    cen = D['cen']/2.0**K; za = cen[:, 0] + 1j*cen[:, 1]; rr = D['r_int']/2.0**K; Rp = D['Rrep']/2.0**K
    Xr, Xi, sx, e_sc, Rmid = Z['Xr'], Z['Xi'], Z['sx'], Z['e_sc'], Z['Rmid']
    nc = len(za); N = nc*nb
    # d(lambda_i)/dz on each fine triangle and the affine form  lambda_i(z) = li0 + 2 Re(dl_i (z - z_i)) ... evaluated pointwise below
    ef = np.stack([ztf[:, 2]-ztf[:, 1], ztf[:, 0]-ztf[:, 2], ztf[:, 1]-ztf[:, 0]], axis=1)
    dl = np.conj(1j*ef/(4*area[:, None]))                                  # d lambda_i / dz
    def kfun(al, col=None, cs=1.0):
        """returns function (zz, owner) -> cs*D_al - d chi_col/dz  (pointwise, P2 basis derivatives); scalar weight: col = al, cs = 1"""
        a, n = divmod(al, nb)
        if col is None: col = al
        kap = 2.0**e_sc[al]*rr[a]**n*(n+1)*(n+2)/(math.pi*Rp[a]**(2*n+2))
        X = (Xr[:, col] + 1j*Xi[:, col])*2.0**(-int(sx[col]))
        Xv = X[n6[:, :3]]; Xm = X[n6[:, 3:]]                               # vertex and midpoint values per triangle
        def f(zz, ow):
            lam = [1 + 2*np.real(dl[ow, i]*(zz - ztf[ow, i])) for i in range(3)]          # barycentric coordinates
            g = np.zeros(len(zz), complex)
            for i in range(3):
                g += Xv[ow, i]*(4*lam[i] - 1)*dl[ow, i]                                   # d/dz of lambda_i (2 lambda_i - 1)
            for i in range(3):                                                             # midpoint m_i: edge (j,l), phi = 4 lambda_j lambda_l
                j = (i+1) % 3; l = (i+2) % 3
                g += Xm[ow, i]*4*(lam[j]*dl[ow, l] + lam[l]*dl[ow, j])
            u = zz - za[a]; r2 = np.abs(u)**2
            Dv = np.where(r2 < Rp[a]**2, kap*(1 - r2/Rp[a]**2)*u**n, 0)
            return cs*Dv - g
        return f
    rng = np.random.default_rng(11)
    order = np.argsort(D['Rrep'])
    cs, cs2, cm_, cb_ = int(order[0]), int(order[min(4, nc-1)]), int(order[nc//2]), int(order[-1])
    pairs = [(cs*nb, cs*nb), (cs*nb+1, cs*nb+3), (cs*nb, cs2*nb), (cm_*nb+p, cm_*nb+p), (cb_*nb, cb_*nb+2)]
    if args.pairs: pairs = [tuple(int(v) for v in q.split(':')) for q in args.pairs.split(',')]
    while len(pairs) < args.npairs and not args.pairs:
        al = int(rng.integers(N)); a = al//nb
        near = [b for b in range(nc) if abs(za[a]-za[b]) < Rp[a]+Rp[b]]
        pairs.append((al, int(rng.choice(near))*nb + int(rng.integers(nb))))
    if mw:
        # ---- matrix weight: real functionals j = s*N + al, K_j = c_s D_al - d chi_j/dz, R[j,l] = ∫ K_j^T C^-1 K_l - U_j^T G11^-1 U_l
        alf = alT[par]; omf = omT[par]
        G11 = np.array([[(area*(alf + omf.real)).sum(), -(area*omf.imag).sum()], [-(area*omf.imag).sum(), (area*(alf - omf.real)).sum()]])
        Gi = np.linalg.inv(G11)
        pj = [(0, 0), (N, N), (0, N), (cs*nb, N + cs*nb), (N + cs*nb + 1, cs*nb + 3), (cm_*nb + p, N + cm_*nb + p), (N + cb_*nb, N + cb_*nb + 2)]
        if args.pairs: pj = pairs
        while len(pj) < args.npairs and not args.pairs:
            al = int(rng.integers(N)); a = al//nb
            near = [b for b in range(nc) if abs(za[a]-za[b]) < Rp[a]+Rp[b]]
            pj.append((int(rng.integers(2))*N + al, int(rng.integers(2))*N + int(rng.choice(near))*nb + int(rng.integers(nb))))
        worst = 0.0
        print('MATRIX WEIGHT. pair (j,l) [part,centre,degree]            quadrature           verifier midpoint      rel.diff')
        for (j, l) in pj:
            sj, al = divmod(j, N); sl, be = divmod(l, N); a = al//nb; b = be//nb
            fa = kfun(al, j, 1j if sj else 1.0); fb = kfun(be, l, 1j if sl else 1.0)
            def fun(zz, ow):
                ka = fa(zz, ow); kb = fb(zz, ow); A_ = alf[ow]; O_ = omf[ow]
                return np.array([A_*np.real(np.conj(ka)*kb) + np.real(O_*ka*kb), A_*ka + np.conj(O_*ka), A_*kb + np.conj(O_*kb)])
            tot = integrate(fun, ztf, [(za[a], Rp[a]), (za[b], Rp[b])], p+4, args.depth, 3)
            Uj = np.array([tot[1].real, tot[1].imag]); Ul = np.array([tot[2].real, tot[2].imag])
            Rq = tot[0].real - Uj @ Gi @ Ul
            Rv = Rmid[j, l]
            scale = math.sqrt(abs(Rmid[j, j]*Rmid[l, l]))
            rel = abs(Rq - Rv)/scale; worst = max(worst, rel)
            print('(%4d,%4d) [%s,%3d,%2d]x[%s,%3d,%2d]  %+.12e   %+.12e   %.2e' % (j, l, 'Im' if sj else 'Re', a, al % nb, 'Im' if sl else 'Re', b, be % nb, Rq, Rv, rel), flush=True)
        print('worst |R_quad - R_verifier| / sqrt(R_jj R_ll) = %.3e   (tolerance %.1e)  ->  %s' % (worst, args.tol, 'CONSISTENT' if worst < args.tol else 'INCONSISTENT'))
        sys.exit(0 if worst < args.tol else 1)
    g11 = (area/cf).sum()
    worst = 0.0
    print('pair (alpha,beta) [centre,degree]            quadrature                          verifier midpoint                   rel.diff')
    icf = 1/cf
    for (al, be) in pairs:
        fa = kfun(al); fb = kfun(be); a = al//nb; b = be//nb
        def fun(zz, ow):
            ka = fa(zz, ow); kb = fb(zz, ow); wgt = icf[ow]
            return np.array([np.conj(ka)*kb*wgt, ka*wgt, kb*wgt])
        tot = integrate(fun, ztf, [(za[a], Rp[a]), (za[b], Rp[b])], p+4, args.depth, 3)
        Rq = tot[0] - np.conj(tot[1])*tot[2]/g11
        Rv = Rmid[al, be]
        scale = math.sqrt(abs(Rmid[al, al]*Rmid[be, be]))
        rel = abs(Rq - Rv)/scale; worst = max(worst, rel)
        print('(%4d,%4d) [%3d,%2d]x[%3d,%2d]  %+.10e%+.10ej   %+.10e%+.10ej   %.2e' % (al, be, a, al % nb, b, be % nb, Rq.real, Rq.imag, Rv.real, Rv.imag, rel), flush=True)
    print('worst |R_quad - R_verifier| / sqrt(R_aa R_bb) = %.3e   (tolerance %.1e)  ->  %s' % (worst, args.tol, 'CONSISTENT' if worst < args.tol else 'INCONSISTENT'))
    sys.exit(0 if worst < args.tol else 1)

if __name__ == '__main__':
    main()
