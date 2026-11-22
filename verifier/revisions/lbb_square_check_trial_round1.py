#!/usr/bin/env python
"""Sanity check with explicit trial functions (floating point; NOT part of the proof).
For f in a trial space (polynomials and bounded corner powers ((z-z_c)/dir)^(s+it), s>=0, at two opposite corners,
mean removed; quadrature graded towards the corners) it evaluates
  (i)   the scaled Taylor functionals l(f) and the weighted norms ||f||_c^2,   and checks  l(f)^* R_up^{-1} l(f) <= ||f||_c^2
        (must hold for every f if R_up dominates the Gram matrix of the functionals; a violation would expose an error);
  (ii)  a LOWER bound for sup_f sum_{active} Re(w_T ∫_T f^2)/||f||_c^2  (must not exceed the certified Lambda_up);
  (iii) a LOWER bound for kappa itself (must not exceed kappa0).
Usage: python lbb_square_check_trial.py --data lbb_square_cert_data.npz --dump dump.npz
"""
import numpy as np, argparse, math, sys
import scipy.linalg as sl
from numpy.polynomial.legendre import leggauss

ap = argparse.ArgumentParser(); ap.add_argument('--data', default='lbb_square_cert_data.npz'); ap.add_argument('--dump', required=True); ap.add_argument('--tol', type=float, default=1e-6)
args = ap.parse_args()
D = np.load(args.data); Z = np.load(args.dump)
K = int(D['K']); Km = int(D['Km']); p = int(D['p']); nb = p+1; k0 = float(Z['kappa0'])
P = D['P']; tri = D['tri']; S_ = 1 << K
z = (P[:, 0] + 1j*P[:, 1])/2.0**K; zt = z[tri]
areaT = 0.5*((zt[:, 1]-zt[:, 0]).conj()*(zt[:, 2]-zt[:, 0])).imag
m = (D['Mre'] + 1j*D['Mim'])/2.0**Km
e = np.stack([zt[:, 2]-zt[:, 1], zt[:, 0]-zt[:, 2], zt[:, 1]-zt[:, 0]], axis=1)
w = 1 - np.sum(m[tri]*1j*e/(4*areaT[:, None]), axis=1); aw = np.abs(w); nz = aw > 1e-13
lossy = D['pas'] & nz; active = ~D['pas'] & nz
cT = np.where(lossy, k0 - aw, k0)
# quadrature (graded towards the corners on triangles that contain a corner)
ng = 16; q = 8
x, wg = leggauss(ng); u = (x+1)/2; wu = wg/2
U, V = np.meshgrid(u, u, indexing='ij'); WU, WV = np.meshgrid(wu, wu, indexing='ij')
Ug = U**q; WUg = WU*q*U**(q-1)
iscorner = (np.abs(P[:, 0]) == S_) & (np.abs(P[:, 1]) == S_)
pts, wts, tid, off, offc = [], [], [], [], []
for T in range(len(tri)):
    v = tri[T].copy(); cv = np.where(iscorner[v])[0]
    if len(cv): v = np.roll(v, -cv[0]); UU, WW = Ug, WUg
    else: UU, WW = U, WU
    z0, z1, z2 = z[v]; A2 = abs(((z1-z0).conjugate()*(z2-z0)).imag)
    pts.append((z0*(1-UU) + z1*UU*(1-V) + z2*UU*V).ravel()); wts.append((A2*UU*WW*WV).ravel()); tid.append(np.full(UU.size, T))
    off.append((UU*((z1-z0)*(1-V) + (z2-z0)*V)).ravel()); offc.append(np.full(UU.size, z0 if len(cv) else np.nan + 0j))
zq = np.concatenate(pts); wq = np.concatenate(wts); tq = np.concatenate(tid); dzq = np.concatenate(off); zcq = np.concatenate(offc)
CORN = np.array([-1-1j, 1-1j, 1+1j, -1+1j])
sig = [0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0]; taus = [-6, -4, -2, -1, 0, 1, 2, 4, 6]; polydeg = 14
cen = D['cen']/2.0**K; za = cen[:, 0] + 1j*cen[:, 1]; ra = D['r_int']/2.0**K; nc = len(za)
sc = 2.0**Z['e_sc']
def cbinom(al, n):
    r = 1.0 + 0j
    for k in range(n): r *= (al-k)/(k+1)
    return r
Fq = []; Lc = []
for zc in CORN[[0, 2]]:
    dirn = -zc/abs(zc); lv = np.log(np.where(zcq == zc, dzq, zq-zc)/dirn); lva = np.log((za-zc)/dirn)
    for s in sig:
        for t in taus:
            al = s + 1j*t
            Fq.append(np.exp(al*lv))
            col = np.zeros(nc*nb, complex)
            for n in range(nb): col[n::nb] = cbinom(al, n)*np.exp((al-n)*lva)/dirn**n*ra**n
            Lc.append(col)
for k in range(1, polydeg+1):
    Fq.append(zq**k)
    col = np.zeros(nc*nb, complex)
    for n in range(min(k, p)+1): col[n::nb] = math.comb(k, n)*za**(k-n)*ra**n
    Lc.append(col)
Fq = np.array(Fq); L = np.array(Lc).T
mean = (Fq*wq).sum(axis=1)/4
Fq -= mean[:, None]; L[0::nb, :] -= mean[None, :]
L = L*sc[:, None]                                   # scaled functionals  s*c_n*r^n
Nc = (Fq.conj()*(wq*cT[tq])) @ Fq.T; Nc = (Nc + Nc.conj().T)/2
N1 = (Fq.conj()*wq) @ Fq.T; N1 = (N1 + N1.conj().T)/2
sel = active[tq]
As = (Fq[:, sel]*(wq[sel]*w[tq[sel]])) @ Fq[:, sel].T
A1 = (Fq*wq) @ Fq.T
d, Uv = np.linalg.eigh(Nc); keep = d > args.tol*d.max(); Wh = Uv[:, keep]/np.sqrt(d[keep])
Rm = Z['Rmid']; Rm = (Rm + Rm.conj().T)/2
Lw = L @ Wh
ev = np.linalg.eigvalsh(Lw.conj().T @ np.linalg.solve(Rm, Lw))
lam_low = np.linalg.norm(Wh.T @ As @ Wh, 2)
d1, U1 = np.linalg.eigh(N1); k1 = d1 > args.tol*d1.max(); W1 = U1[:, k1]/np.sqrt(d1[k1])
kap_low = np.linalg.norm(W1.T @ A1 @ W1, 2)
print('trial space: %d functions (%d numerically independent)' % (len(Fq), keep.sum()))
print('(i)   max over trial f of  l(f)^* R_up^-1 l(f) / ||f||_c^2 = %.6f   (must be <= 1)' % ev.max())
print('(ii)  lower bound for sup sum_active Re(w ∫ f^2)/||f||_c^2 = %.6f   (certified upper bound Lambda_up = %.6f)' % (lam_low, float(Z['Lam'])))
print('(iii) lower bound for kappa from the trial space          = %.6f   (kappa0 = %.6f)' % (kap_low, k0))
ok = ev.max() <= 1 + 1e-6 and lam_low <= float(Z['Lam']) + 1e-6 and kap_low <= k0 + 1e-6
print('->', 'CONSISTENT' if ok else 'INCONSISTENT'); sys.exit(0 if ok else 1)
