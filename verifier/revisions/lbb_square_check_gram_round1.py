#!/usr/bin/env python
"""Independent floating-point quadrature check of sample entries of the Gram matrix R_up enclosed by lbb_square_certify.py.
Not part of the proof.  It shares NO integration code with the verifier: representers and correctors are evaluated
pointwise and integrated with Gauss rules on fine triangles; triangles cut by a disk rim are subdivided adaptively.
    R[α,β] = ∫ (1/c) conj(k_α) k_β ,   k_α = D_α - dχ_α/dz - γ_α ,  γ_α = (∫ (1/c)(D_α - dχ_α/dz)) / ∫(1/c)
Usage: python lbb_square_check_gram.py --data lbb_square_cert_data.npz --dump dump.npz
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

def gauss_tri(ng):
    x, w = leggauss(ng); u = (x+1)/2; wu = w/2
    U, V = np.meshgrid(u, u, indexing='ij')
    return (1-U).ravel(), (U*(1-V)).ravel(), (U*V).ravel(), (np.outer(wu*u, wu)).ravel()*2      # weights sum to 1

def integrate(fun, Z, disks, ng, depth):
    """∫ fun over each triangle of Z (n,3 complex); fun(z)->(k,...) array of k integrands that are polynomial inside
    the intersection of the disks and 0 outside.  Returns (n,k)."""
    l0, l1, l2, wr = gauss_tri(ng)
    n = len(Z)
    out = None
    cur = Z; owner = np.arange(n)
    for lev in range(depth+1):
        if len(cur) == 0: break
        area = 0.5*((cur[:, 1]-cur[:, 0]).conj()*(cur[:, 2]-cur[:, 0])).imag
        hmax = np.max(np.abs(cur - np.roll(cur, 1, axis=1)), axis=1)
        allin = np.ones(len(cur), bool); out_ = np.zeros(len(cur), bool)
        for (c, R) in disks:
            d = np.abs(cur - c)
            allin &= (d < R).all(axis=1)
            out_ |= (d.min(axis=1) > R + hmax)
        sel = np.where(allin)[0]
        if lev == depth:                                    # last level: centroid rule on the remaining rim pieces
            rest = np.where(~allin & ~out_)[0]
            zc = cur[rest].mean(axis=1)
            ins = np.ones(len(rest), bool)
            for (c, R) in disks: ins &= np.abs(zc - c) < R
            v = fun(zc)*(area[rest]*ins)[None, :]
            if out is None: out = np.zeros((n, v.shape[0]), complex)
            np.add.at(out, owner[rest], v.T)
        for c0 in range(0, len(sel), 20000):                 # Gauss rule (exact for the polynomial integrands) in chunks
            ss = sel[c0:c0+20000]
            zq = cur[ss, 0, None]*l0 + cur[ss, 1, None]*l1 + cur[ss, 2, None]*l2             # (m,nq)
            v = (fun(zq.ravel()).reshape(-1, len(ss), len(wr))*wr[None, None, :]).sum(axis=2)*area[ss][None, :]
            if out is None: out = np.zeros((n, v.shape[0]), complex)
            np.add.at(out, owner[ss], v.T)
        rest = np.where(~allin & ~out_)[0]
        if lev == depth: break
        a, b, c = cur[rest, 0], cur[rest, 1], cur[rest, 2]; ab = (a+b)/2; bc = (b+c)/2; ca = (c+a)/2
        cur = np.concatenate([np.stack([a, ab, ca], 1), np.stack([ab, b, bc], 1), np.stack([ca, bc, c], 1), np.stack([ab, bc, ca], 1)])
        owner = np.tile(owner[rest], 4)
    if out is None: out = np.zeros((n, 1), complex)
    return out

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--data', default='lbb_square_cert_data.npz'); ap.add_argument('--dump', required=True)
    ap.add_argument('--depth', type=int, default=9); ap.add_argument('--tol', type=float, default=2e-6)
    args = ap.parse_args()
    D = np.load(args.data); Z = np.load(args.dump)
    K = int(D['K']); Km = int(D['Km']); nref = int(D['nref']); p = int(D['p']); nb = p+1
    k0 = float(Z['kappa0'])
    P = D['P']; tri = D['tri']
    # float multiplier data
    z = (P[:, 0] + 1j*P[:, 1])/2.0**K; zt = z[tri]
    areaT = 0.5*((zt[:, 1]-zt[:, 0]).conj()*(zt[:, 2]-zt[:, 0])).imag
    m = (D['Mre'] + 1j*D['Mim'])/2.0**Km
    e = np.stack([zt[:, 2]-zt[:, 1], zt[:, 0]-zt[:, 2], zt[:, 1]-zt[:, 0]], axis=1)
    w = 1 - np.sum(m[tri]*1j*e/(4*areaT[:, None]), axis=1)
    aw = np.abs(w); nz = aw > 1e-13
    cT = np.where(D['pas'] & nz, k0 - aw, k0)
    Pf, tf, par = P.copy(), tri.copy(), np.arange(len(tri))
    for _ in range(nref):
        Pf, tf, pp = red_refine_int(Pf, tf); par = par[pp]
    Kf = K + nref; h = 2.0**-Kf
    zf = (Pf[:, 0] + 1j*Pf[:, 1])*h; ztf = zf[tf]
    area = 0.5*((ztf[:, 1]-ztf[:, 0]).conj()*(ztf[:, 2]-ztf[:, 0])).imag
    ef = np.stack([ztf[:, 2]-ztf[:, 1], ztf[:, 0]-ztf[:, 2], ztf[:, 1]-ztf[:, 0]], axis=1)
    dz_phi = np.conj(1j*ef/(4*area[:, None]))                 # d phi_j / dz on each fine triangle
    cf = cT[par]
    cen = D['cen']/2.0**K; za = cen[:, 0] + 1j*cen[:, 1]; rr = D['r_int']/2.0**K; Rp = D['Rrep']/2.0**K
    Xr, Xi, sx, e_sc, Rmid = Z['Xr'], Z['Xi'], Z['sx'], Z['e_sc'], Z['Rmid']
    nc = len(za); N = nc*nb
    def Dfun(al):
        a, n = divmod(al, nb)
        kap = 2.0**e_sc[al]*rr[a]**n*(n+1)*(n+2)/(math.pi*Rp[a]**(2*n+2))
        return lambda zz: kap*(1 - np.abs(zz - za[a])**2/Rp[a]**2)*(zz - za[a])**n
    def grad(al):
        X = (Xr[:, al] + 1j*Xi[:, al])*2.0**(-int(sx[al]))
        return np.sum(X[tf]*dz_phi, axis=1)                    # d chi_al/dz on each fine triangle
    rng = np.random.default_rng(7)
    order = np.argsort(D['Rrep'])
    c_small = int(order[0]); c_small2 = int(order[4]); c_mid = int(order[nc//2]); c_big = int(order[-1])
    pairs = [(c_small*nb, c_small*nb), (c_small*nb+1, c_small*nb+3), (c_small*nb, c_small2*nb), (c_small*nb+2, c_small2*nb+1),
             (c_mid*nb, c_mid*nb+2), (c_mid*nb+4, c_big*nb+1), (c_big*nb, c_big*nb), (c_big*nb+p, c_big*nb+p), (c_mid*nb+p, c_small2*nb+p-1)]
    for _ in range(7):
        al = int(rng.integers(N)); a = al//nb
        near = [b for b in range(nc) if abs(za[a]-za[b]) < Rp[a]+Rp[b]]
        pairs.append((al, int(rng.choice(near))*nb + int(rng.integers(nb))))
    g11 = (area/cf).sum()
    cache = {}
    def single(al):
        if al in cache: return cache[al]
        a = al//nb; g = grad(al)
        sel = np.where(np.abs(ztf.mean(axis=1) - za[a]) < Rp[a] + 2*np.max(np.abs(ztf - ztf.mean(axis=1)[:, None]), axis=1))[0]
        f = Dfun(al)
        ID = np.zeros(len(tf), complex)
        ID[sel] = integrate(lambda zz: f(zz)[None, :], ztf[sel], [(za[a], Rp[a])], p+4, args.depth)[:, 0]
        u = (ID/cf).sum() - (area*g/cf).sum()
        cache[al] = (g, ID, u, sel)
        return cache[al]
    worst = 0.0
    print('pair (alpha,beta) [centre,degree]            quadrature                          verifier midpoint                   rel.diff')
    for (al, be) in pairs:
        ga, IDa, ua, sa = single(al); gb, IDb, ub, sb = single(be)
        a = al//nb; b = be//nb
        both = np.intersect1d(sa, sb)
        fa = Dfun(al); fb = Dfun(be)
        dd = integrate(lambda zz: (np.conj(fa(zz))*fb(zz))[None, :], ztf[both], [(za[a], Rp[a]), (za[b], Rp[b])], p+4, args.depth)[:, 0]
        R0 = (dd/cf[both]).sum() - (np.conj(ga)*IDb/cf).sum() - (gb*np.conj(IDa)/cf).sum() + (area*np.conj(ga)*gb/cf).sum()
        Rq = R0 - np.conj(ua)*ub/g11
        Rv = Rmid[al, be]
        scale = math.sqrt(abs(Rmid[al, al]*Rmid[be, be]))
        rel = abs(Rq - Rv)/scale
        worst = max(worst, rel)
        print('(%4d,%4d) [%2d,%2d]x[%2d,%2d]  %+.10e%+.10ej   %+.10e%+.10ej   %.2e' % (al, be, a, al % nb, b, be % nb, Rq.real, Rq.imag, Rv.real, Rv.imag, rel))
    print('worst |R_quad - R_verifier| / sqrt(R_aa R_bb) = %.3e   (tolerance %.1e)  ->  %s' % (worst, args.tol, 'CONSISTENT' if worst < args.tol else 'INCONSISTENT'))
    sys.exit(0 if worst < args.tol else 1)

if __name__ == '__main__':
    main()
