#!/usr/bin/env python
"""
lbb_square_certify.py -- computer-assisted proof of  kappa(Omega) <= kappa0  for the square Omega=[-1,1]^2,
hence  beta(Omega)^2 >= (1-kappa0)/2  for the inf-sup (LBB) constant of the divergence (2D).

    kappa := sup_{f in A2_0(Omega)} |int f^2| / int |f|^2        (A2_0: L2 holomorphic functions with mean zero)
    beta^2 = (1-kappa)/2                                          (Costabel-Dauge, arXiv:1303.6141; taken as given)

Usage:  python lbb_square_certify.py --data lbb_square_cert_data.npz --kappa0 33/50 [--procs 8] [--log run.log]

Arithmetic on the proof path:
  * exact integers / rationals (Python int, fractions.Fraction, FLINT fmpz_mat), and
  * ball arithmetic (Arb via python-flint: arb, acb, arb_mat, acb_mat, acb_poly); every ball operation returns a
    rigorous enclosure; every comparison used for a decision is a certified ball comparison.
Floating point (numpy/scipy) is used ONLY as an oracle: to propose corrector coefficients, scalings, an approximate
factor F and an approximate eigenbasis V.  These enter the proof as exact dyadic numbers and everything derived
from them is recomputed in exact / ball arithmetic.   See the accompanying proof-audit file.
"""
import sys, os, math, time, argparse, hashlib
from fractions import Fraction
from math import comb, isqrt
import numpy as np
from flint import arb, acb, acb_poly, arb_mat, acb_mat, fmpz_mat, ctx

PREC = 384
ctx.prec = PREC
_G = {}                     # data shared with forked worker processes
_LOG = [None]

def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    if _LOG[0] is not None:
        _LOG[0].write(s + '\n'); _LOG[0].flush()

class Ambiguous(Exception):
    """a branch decision could not be certified in ball arithmetic -> the run aborts (never a silent guess)"""

class CheckFailed(Exception):
    """an exact hypothesis of the proof is violated by the data"""

def require(cond, msg):
    if not cond: raise CheckFailed(msg)

# =====================================================================================================================
# 1.  Rigorous moments of  G = (convex polygon) ∩ (disks)          mu[i][j] = ∫_G (z-z0)^i conj(z-z0)^j dA
#     Green:  ∫_G dH/dzbar dA = (1/2i) ∮_{∂G} H dz ,  H = (z-z0)^i conj(z-z0)^(j+1)/(j+1).
#     ∂G = (polygon edges ∩ all disks) ∪ (each circle ∩ polygon ∩ other disks), every piece positively oriented.
# =====================================================================================================================
def _conj(x): return acb(x.real, -x.imag)
def _abs2(x): return x.real*x.real + x.imag*x.imag

def clip_edge(P0, P1, disks):
    E = P1 - P0
    a2 = _abs2(E)
    tlo = arb(0); thi = arb(1)
    for (c, rho) in disks:
        Dv = P0 - c
        b = (Dv*_conj(E)).real
        cc = _abs2(Dv) - rho*rho
        disc = b*b - a2*cc
        if disc < 0: return None                          # certified: the line misses the disk
        s = disc.sqrt() if disc > 0 else disc.nonnegative_part().sqrt()
        tlo = tlo.max((-b - s)/a2)
        thi = thi.min((-b + s)/a2)
        if thi < tlo: return None                         # certified empty
    thi = thi.max(tlo)                                    # continuous formula: an empty interval has zero length
    return tlo, thi

def _arc_halfplane(c, rho, P0, P1):
    E = P1 - P0
    nu = acb(-E.imag, E.real)                             # i*E: inward normal of a ccw polygon
    d = ((c - P0)*_conj(nu)).real/_abs2(E).sqrt()         # signed distance of the centre from the edge line
    if d >= rho: return 'full'
    if d <= -rho: return 'empty'
    if (d < rho) and (d > -rho):
        beta = (-d/rho).acos()
        return (nu.arg() - beta, 2*beta)
    raise Ambiguous('circle tangent to an edge line')

def _arc_disk(c, rho, c2, rho2):
    delta = c2 - c
    D2 = _abs2(delta)
    Dst = D2.sqrt()
    if Dst + rho <= rho2: return 'full'
    if Dst >= rho + rho2: return 'empty'
    if Dst + rho2 <= rho: return 'empty'
    if (Dst + rho > rho2) and (Dst < rho + rho2) and (Dst + rho2 > rho):
        q = (rho*rho + D2 - rho2*rho2)/(2*rho*Dst)
        if not ((q < 1) and (q > -1)): raise Ambiguous('acos argument')
        beta = q.acos()
        return (delta.arg() - beta, 2*beta)
    raise Ambiguous('tangent or identical circles')

def _intersect(arcs, con):
    a0, dl = con
    if arcs == 'full': return [(a0, dl)]
    tp = 2*arb.pi()
    out = []
    for (s, L) in arcs:
        x = (a0 - s)/tp
        k0 = x.mid().floor()
        k = None
        for kk in (k0, k0 - 1, k0 + 1):
            if (x > kk) and (x < kk + 1): k = kk; break
        if k is None: raise Ambiguous('arc end points coincide')
        o = (a0 - s) - k*tp                               # certified in (0, 2pi)
        o1 = o.min(L)
        e1 = o1.max(L.min(o + dl))
        if not (e1 - o1).is_zero(): out.append((s + o1, e1 - o1))
        e2 = (L.min(o + dl - tp)).max(arb(0))
        if not e2.is_zero(): out.append((s, e2))
    return out

def circle_arcs(i, poly, disks):
    c, rho = disks[i]
    cons = []
    if poly is not None:
        n = len(poly)
        for k in range(n): cons.append(_arc_halfplane(c, rho, poly[k], poly[(k+1) % n]))
    for j, (c2, rho2) in enumerate(disks):
        if j != i: cons.append(_arc_disk(c, rho, c2, rho2))
    arcs = 'full'
    for con in cons:
        if con == 'empty': return []
        if con == 'full': continue
        arcs = _intersect(arcs, con)
        if arcs == []: return []
    if arcs == 'full': return [(arb(0), 2*arb.pi())]
    return arcs

def region_moments(poly, disks, z0, I, J):
    """enclosures of mu[i][j], 0<=i<=I, 0<=j<=J.  poly: ccw list of acb (or None = whole plane); disks: [(acb, arb)]."""
    mu = [[acb(0) for _ in range(J+1)] for _ in range(I+1)]
    half_i_inv = acb(0, -0.5)
    if poly is not None:
        n = len(poly)
        for k in range(n):
            P0 = poly[k]; P1 = poly[(k+1) % n]
            r = clip_edge(P0, P1, disks)
            if r is None: continue
            tlo, thi = r
            E = P1 - P0
            A = P0 + tlo*E - z0; Ev = (thi - tlo)*E
            base = acb_poly([A, Ev]); cbase = acb_poly([_conj(A), _conj(Ev)])
            pu = [acb_poly([1])]
            for i in range(I): pu.append(pu[-1]*base)
            pv = cbase
            one = acb(1)
            for j in range(J+1):
                fac = half_i_inv*Ev/(j+1)
                for i in range(I+1):
                    mu[i][j] += fac*((pu[i]*pv).integral())(one)
                pv = pv*cbase
    for idx in range(len(disks)):
        c, rho = disks[idx]
        for (p0, L) in circle_arcs(idx, poly, disks):
            Dl = c - z0
            w0 = (acb(0, 1)*acb(p0)).exp(); w1 = (acb(0, 1)*acb(p0 + L)).exp()
            Ee = {}
            for e in range(-J, I+2):
                Ee[e] = acb(L) if e == 0 else (w1**e - w0**e)/acb(0, e)
            if Dl == 0:
                for i in range(I+1):
                    for j in range(J+1):
                        mu[i][j] += rho**(i+j+2)/(2*(j+1))*Ee[i-j]
            else:
                base = acb_poly([Dl, rho]); cbase = acb_poly([rho, _conj(Dl)])
                pu = [acb_poly([1])]
                for i in range(I): pu.append(pu[-1]*base)
                pv = cbase
                for j in range(J+1):
                    fac = rho/(2*(j+1))
                    for i in range(I+1):
                        s = acb(0)
                        for k, ck in enumerate((pu[i]*pv).coeffs()): s += ck*Ee[k-j]
                        mu[i][j] += fac*s
                    pv = pv*cbase
    return mu

# ---- exact serialisation of balls (for inter-process transfer)
def ser(x):
    m, e = x.mid().man_exp(); rm, re_ = x.rad().man_exp()
    return (int(m), int(e), int(rm), int(re_))
def deser(t):
    m, e, rm, re_ = t
    return arb(arb(m)*(arb(2)**e), arb(rm)*(arb(2)**re_))
def ser_c(z): return (ser(z.real), ser(z.imag))
def deser_c(t): return acb(deser(t[0]), deser(t[1]))
def q2arb(fr):
    return arb(fr.numerator)/arb(fr.denominator)
def cfloat(z): return complex(float(z.real.mid()), float(z.imag.mid()))

# =====================================================================================================================
# 2.  Exact mesh utilities (integer coordinates)
# =====================================================================================================================
def red_refine_int(P, tri):
    e = np.sort(np.concatenate([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]]), axis=1)
    ue, inv = np.unique(e, axis=0, return_inverse=True); inv = inv.reshape(3, -1).T + len(P)
    Pn = np.vstack([2*P, P[ue[:, 0]] + P[ue[:, 1]]])
    a, b, c = tri.T; ma, mb, mc = inv.T
    tn = np.concatenate([np.c_[a, mc, mb], np.c_[mc, b, ma], np.c_[mb, ma, c], np.c_[ma, mb, mc]])
    return Pn, tn, np.tile(np.arange(len(tri)), 4)

def fine_mesh(P, tri, nref):
    Pf, tf, par = P.copy(), tri.copy(), np.arange(len(tri))
    for _ in range(nref):
        Pf, tf, pp = red_refine_int(Pf, tf); par = par[pp]
    return Pf, tf, par

def tri_cross(Pf, tf):
    a = Pf[tf]; d1 = a[:, 1]-a[:, 0]; d2 = a[:, 2]-a[:, 0]
    return d1[:, 0]*d2[:, 1] - d1[:, 1]*d2[:, 0]

def edge_len_ub(Pf, tf):
    """integer upper bound of the longest edge of each triangle (exactly checked)"""
    a = Pf[tf]
    el2 = np.zeros(len(tf), dtype=np.int64)
    for i in range(3):
        ee = a[:, (i+1) % 3] - a[:, i]; el2 = np.maximum(el2, ee[:, 0]**2 + ee[:, 1]**2)
    emax = np.ceil(np.sqrt(el2.astype(np.float64))).astype(np.int64) + 2
    require(bool((emax*emax >= el2).all()), 'edge length bound')
    return emax

def classify(Pf, tf, emax, cx, cy, Rp):
    """exact classification w.r.t. the closed disk |z-c| <= Rp (all int64, |coords| < 2^25 so nothing overflows):
       inside: all vertices in the disk (=> triangle inside, convexity);  far: all vertices farther than Rp+emax (=> disjoint);
       cand = neither (sent to the ball-arithmetic clipping routine, which returns exact zeros for disjoint ones)."""
    dx = Pf[:, 0] - cx; dy = Pf[:, 1] - cy
    d2 = dx*dx + dy*dy
    inside = (d2 <= Rp*Rp)[tf].all(axis=1)
    far = (d2[tf] > ((Rp + emax)**2)[:, None]).all(axis=1)
    return inside, ~inside & ~far

def hpolys(vr, vi, nmax):
    """complete homogeneous symmetric polynomials h_n(x_1..x_k), n=0..nmax, of Gaussian numbers (re, im arrays).
       recurrence  h_n(x_1..x_k) = h_n(x_1..x_{k-1}) + x_k h_{n-1}(x_1..x_k)"""
    one = vr[0]*0 + 1; zero = vr[0]*0
    hr = [one]; hi = [zero]
    for n in range(1, nmax+1):
        hr.append(hr[-1]*vr[0] - hi[-1]*vi[0]); hi.append(hr[-2]*vi[0] + hi[-1]*vr[0])
    for k in range(1, len(vr)):
        nr = [one]; ni = [zero]
        for n in range(1, nmax+1):
            nr.append(hr[n] + nr[n-1]*vr[k] - ni[n-1]*vi[k]); ni.append(hi[n] + nr[n-1]*vi[k] + ni[n-1]*vr[k])
        hr, hi = nr, ni
    return hr, hi

def Jhat(Ur, Ui, Rp2, p):
    """Jhat[n] = Rp2 (n+3)(n+4) h_n(U1,U2,U3) - (n+1) sum_k conj(U_k) h_{n+1}(U1,U2,U3,U_k)   (exact for integer input)
       Identity (triangle τ with vertices a + U_k, U in grid units):
           ∫_τ (1-|U|^2/Rp2) U^n dA = cross_τ * Jhat[n] / (Rp2 (n+1)(n+2)(n+3)(n+4)),   cross_τ = 2|τ|.
       (from ∫_τ λ^α = 2|τ| α!/(|α|+2)! :  ∫_τ U^n = 2|τ| h_n/((n+1)(n+2)),  ∫_τ λ_k U^m = 2|τ| h_m(U1,U2,U3,U_k)/((m+1)(m+2)(m+3)))"""
    h3r, h3i = hpolys(list(Ur), list(Ui), p)
    accr = [0]*(p+1); acci = [0]*(p+1)
    for k in range(3):
        h4r, h4i = hpolys(list(Ur) + [Ur[k]], list(Ui) + [Ui[k]], p+1)
        for n in range(p+1):
            accr[n] = accr[n] + Ur[k]*h4r[n+1] + Ui[k]*h4i[n+1]
            acci[n] = acci[n] + Ur[k]*h4i[n+1] - Ui[k]*h4r[n+1]
    Jr = [Rp2*((n+3)*(n+4))*h3r[n] - (n+1)*accr[n] for n in range(p+1)]
    Ji = [Rp2*((n+3)*(n+4))*h3i[n] - (n+1)*acci[n] for n in range(p+1)]
    return Jr, Ji

def PI4(n): return (n+1)*(n+2)*(n+3)*(n+4)

# =====================================================================================================================
# 3.  Stage A: exact verification of the multiplier certificate data  (steps (1),(2),(3),(5) and eps of (7))
# =====================================================================================================================
def stageA(D, kappa0):
    K = int(D['K']); Km = int(D['Km']); p = int(D['p']); eta = Fraction(1, 1 << int(D['eta_log2']))
    S = 1 << K
    P = [(int(x), int(y)) for x, y in D['P']]; tri = [tuple(int(v) for v in T) for T in D['tri']]
    Mre = [int(v) for v in D['Mre']]; Mim = [int(v) for v in D['Mim']]
    pasflag = [bool(v) for v in D['pas']]
    nv, nt = len(P), len(tri)
    # --- A1: the triangles form a triangulation of the closed square [-1,1]^2 (coordinates in units 2^-K)
    for (x, y) in P: require(abs(x) <= S and abs(y) <= S, 'vertex outside the square')
    onb = [abs(x) == S or abs(y) == S for (x, y) in P]
    cross = []
    dedges = {}
    for t, T in enumerate(tri):
        (x0, y0), (x1, y1), (x2, y2) = (P[v] for v in T)
        cr = (x1-x0)*(y2-y0) - (y1-y0)*(x2-x0)
        require(cr > 0, 'triangle %d not positively oriented' % t)
        cross.append(cr)
        for i in range(3):
            e = (T[i], T[(i+1) % 3])
            require(e not in dedges, 'directed edge used twice')
            dedges[e] = t
    require(sum(cross) == 8*S*S, 'areas do not sum to 4')
    for (i, j) in dedges:
        if (j, i) not in dedges:                      # an edge with a triangle on one side only must lie on the boundary
            (xi, yi), (xj, yj) = P[i], P[j]
            require((xi == xj and abs(xi) == S) or (yi == yj and abs(yi) == S), 'unpaired edge not on the boundary')
    # --- A2: multiplier m (nodal values M*2^-Km) vanishes at every vertex on the boundary  => m = 0 on the boundary
    for v in range(nv):
        if onb[v]: require(Mre[v] == 0 and Mim[v] == 0, 'm != 0 at a boundary vertex')
    # --- A3: w_T = 1 - dm/dzbar exactly:  dm/dzbar = sum_i m_i * i e_i/(4|T|),  e_i = edge opposite to vertex i (ccw)
    w = []
    for t, T in enumerate(tri):
        x = [P[v][0] for v in T]; y = [P[v][1] for v in T]
        sr = 0; si = 0
        for i in range(3):
            ex = x[(i+2) % 3] - x[(i+1) % 3]; ey = y[(i+2) % 3] - y[(i+1) % 3]
            sr += Mre[T[i]]*ex - Mim[T[i]]*ey; si += Mre[T[i]]*ey + Mim[T[i]]*ex
        den = 2*cross[t]*(1 << (Km-K))
        w.append((1 - Fraction(-si, den), -Fraction(sr, den)))
    zero = [a == 0 and b == 0 for a, b in w]
    # --- A4: passive / active split.  wbar_T: dyadic upper bound of |w_T|
    wbar = [Fraction(0)]*nt
    for t in range(nt):
        if not zero[t]:
            a2 = w[t][0]**2 + w[t][1]**2
            r = isqrt((a2.numerator << 80)//a2.denominator) + 1
            wb = Fraction(r, 1 << 40)
            require(wb*wb >= a2, 'wbar')
            wbar[t] = wb
    lossy = [t for t in range(nt) if (not zero[t]) and pasflag[t]]
    act = [t for t in range(nt) if (not zero[t]) and not pasflag[t]]
    for t in range(nt):
        if any(onb[v] for v in tri[t]): require(zero[t] or pasflag[t], 'a triangle touching the boundary is active')
    cT = [kappa0]*nt
    for t in lossy:
        cT[t] = kappa0 - wbar[t]
    cmin = min(cT)
    # --- A5: Taylor centres:  T inside closed D(a,r_a),  open D(a,R_a) inside Omega,  theta_a = r_a/R_a < 1
    cen = [(int(x), int(y)) for x, y in D['cen']]; assign = [int(a) for a in D['assign']]
    r_int = [int(v) for v in D['r_int']]; Rrep = [int(v) for v in D['Rrep']]
    nc = len(cen)
    require(len(assign) == len(act), 'assignment length')
    Rint = []
    for a in range(nc):
        Ra = S - max(abs(cen[a][0]), abs(cen[a][1]))
        require(Ra > 0 and 0 < r_int[a] < Ra and 0 < Rrep[a] < Ra, 'centre %d radii' % a)
        Rint.append(Ra)
    Wbar = [Fraction(0)]*nc
    for k, t in enumerate(act):
        a = assign[k]; require(0 <= a < nc, 'assignment')
        for v in tri[t]:
            dx = P[v][0] - cen[a][0]; dy = P[v][1] - cen[a][1]
            require(dx*dx + dy*dy <= r_int[a]**2, 'active cell %d not inside D(a,r_a)' % t)
        Wbar[a] += wbar[t]
    theta = [Fraction(r_int[a], Rint[a]) for a in range(nc)]
    # --- A6: eps >= sup rho/c,  rho(z) = sum_{active T, z in D(a_T,R_T)} |w_T| (1+1/eta) theta_T^(2p+4)
    coef = [Wbar[a]*(1 + 1/eta)*theta[a]**(2*p+4) for a in range(nc)]
    eps = Fraction(0)
    for t, T in enumerate(tri):
        pts = [P[v] for v in T]
        el2 = max((pts[(i+1) % 3][0]-pts[i][0])**2 + (pts[(i+1) % 3][1]-pts[i][1])**2 for i in range(3))
        em = isqrt(el2) + 1
        rho = Fraction(0)
        for a in range(nc):
            lim = (Rint[a] + em)**2
            if not all((x-cen[a][0])**2 + (y-cen[a][1])**2 >= lim for (x, y) in pts):     # not certified disjoint from D(a,R_a)
                rho += coef[a]
        if cmin > 0: eps = max(eps, rho/cT[t])
    return dict(K=K, Km=Km, p=p, eta=eta, S=S, P=P, tri=tri, cross=cross, w=w, zero=zero, wbar=wbar, lossy=lossy, act=act,
                cT=cT, cmin=cmin, cen=cen, assign=assign, r_int=r_int, Rrep=Rrep, Rint=Rint, theta=theta, Wbar=Wbar, eps=eps,
                max_lossy=max([wbar[t] for t in lossy]) if lossy else Fraction(0), nc=nc)

# =====================================================================================================================
# 4.  Workers (all proof-path computations in them are exact or ball arithmetic)
# =====================================================================================================================
def _cut_job(job):
    """ball enclosures of  Ig[τ,n] = ∫_{τ∩D_b} (1-|U|^2/Rp^2) U^n dA  (grid units) for candidate triangles of disk b"""
    b, idxs = job
    ctx.prec = PREC
    Pf, tf, p = _G['Pf'], _G['tf'], _G['p']
    cx, cy, Rp = _G['cenf'][b]
    c = acb(cx, cy); rho = arb(Rp); R2 = rho*rho
    out = []
    for i in idxs:
        poly = [acb(int(Pf[v, 0]), int(Pf[v, 1])) for v in tf[i]]
        mu = region_moments(poly, [(c, rho)], c, p+1, 1)
        out.append([ser_c(mu[n][0] - mu[n+1][1]/R2) for n in range(p+1)])
    return b, idxs, out

def dd_block(M, d, Ra, Rb, p):
    """B[m][n] = ∫ (1/c) conj(psi_a u^m) psi_b (u+d)^n 1_{D_a∩D_b} dA  from the weighted moment table
       M[i][j] = ∫ (1/c) 1_{D_a∩D_b} u^i conj(u)^j dA   (u=z-a, d=a-b, psi_a=1-|u|^2/Ra^2, psi_b=1-|u+d|^2/Rb^2)"""
    Ra2 = Ra*Ra; Rb2 = Rb*Rb
    dbar = _conj(d)
    dzero = bool(d == 0)
    dpow = [acb(1)]
    for k in range(p+2): dpow.append(dpow[-1]*d)
    out = [[None]*(p+1) for _ in range(p+1)]
    for n in range(p+1):
        # coefficients of (u+d)^n - (u+d)^(n+1) (conj(u)+conj(d))/Rb^2 :  P0[i] u^i + P1[i] u^i conj(u)
        P0 = [acb(0) for _ in range(n+2)]; P1 = [acb(0) for _ in range(n+2)]
        if dzero:
            P0[n] = acb(1); P1[n+1] = acb(-1)/Rb2
        else:
            for i in range(n+1): P0[i] = P0[i] + comb(n, i)*dpow[n-i]
            for i in range(n+2):
                t = comb(n+1, i)*dpow[n+1-i]/Rb2
                P1[i] = P1[i] - t
                P0[i] = P0[i] - t*dbar
        for m in range(p+1):
            s = acb(0)
            for i in range(n+2):
                s += P0[i]*(M[i][m] - M[i+1][m+1]/Ra2)
                s += P1[i]*(M[i][m+1] - M[i+1][m+2]/Ra2)
            out[m][n] = s
    return out

def _dd_job(job):
    """representer-representer block for the centre pair (a,b), a<=b, in actual units, monomial representers psi*u^n"""
    a, b = job
    ctx.prec = PREC
    p, Kf = _G['p'], _G['Kf']
    sc = arb(1)/arb(1 << Kf)                                   # exact dyadic 2^-Kf
    cxa, cya, Ra_i = _G['cenf'][a]; cxb, cyb, Rb_i = _G['cenf'][b]
    ca = acb(arb(cxa)*sc, arb(cya)*sc); cb = acb(arb(cxb)*sc, arb(cyb)*sc)
    Ra = arb(Ra_i)*sc; Rb = arb(Rb_i)*sc
    disks = [(ca, Ra)] if a == b else [(ca, Ra), (cb, Rb)]
    I = J = p + 2
    mu = region_moments(None, disks, ca, I, J)
    inv_k0 = _G['inv_k0']
    M = [[mu[i][j]*inv_k0 for j in range(J+1)] for i in range(I+1)]
    # lossy coarse triangles that may meet both disks (exact integer pre-filter; the others are certified disjoint)
    Pc, lt, em = _G['Pcf'], _G['lossy_tri'], _G['lossy_em']
    ina, ca_ = classify(Pc, lt, em, cxa, cya, Ra_i); inb, cb_ = classify(Pc, lt, em, cxb, cyb, Rb_i)
    for k in np.where((ina | ca_) & (inb | cb_))[0]:
        poly = [acb(arb(int(Pc[v, 0]))*sc, arb(int(Pc[v, 1]))*sc) for v in lt[k]]
        mt = region_moments(poly, disks, ca, I, J)
        wt = _G['lossy_wt'][k]
        for i in range(I+1):
            for j in range(J+1): M[i][j] += wt*mt[i][j]
    blk = dd_block(M, ca - cb, Ra, Rb, p)
    uv = [ser_c(M[n][0] - M[n+1][1]/(Ra*Ra)) for n in range(p+1)] if a == b else None
    return a, b, [[ser_c(blk[m][n]) for n in range(p+1)] for m in range(p+1)], uv

def _ghat_rows(i0, i1):
    """exact int64 rows of  ghat[τ,α] = -i sum_j conj(E_j) Xi[v_j,α]   (E_j = edge opposite to vertex j, grid units)"""
    Pf, tf, Xr, Xi = _G['Pf'], _G['tf'], _G['Xr'], _G['Xi']
    T = tf[i0:i1]
    Gr = np.zeros((i1-i0, Xr.shape[1]), dtype=np.int64); Gi = np.zeros_like(Gr)
    for j in range(3):
        E = Pf[T[:, (j+2) % 3]] - Pf[T[:, (j+1) % 3]]
        Ex = E[:, 0][:, None]; Ey = E[:, 1][:, None]
        xr = Xr[T[:, j]]; xi = Xi[T[:, j]]
        Gr += Ex*xi - Ey*xr
        Gi -= Ex*xr + Ey*xi
    return Gr, Gi

def _gcc_job(job):
    """exact integer matrix  sum_τ V_τ conj(ghat[τ,α]) ghat[τ,β]  over a chunk of fine triangles (FLINT fmpz_mat)"""
    i0, i1 = job
    N = _G['Xr'].shape[1]
    Gr, Gi = _ghat_rows(i0, i1)
    V = _G['Vw'][i0:i1]
    n = i1 - i0
    A = fmpz_mat(n, N, Gr.ravel().tolist()); Bm = fmpz_mat(n, N, Gi.ravel().tolist())
    VA = fmpz_mat(n, N, (Gr.astype(object)*V[:, None]).ravel().tolist())
    VB = fmpz_mat(n, N, (Gi.astype(object)*V[:, None]).ravel().tolist())
    At = A.transpose(); Bt = Bm.transpose()
    re = At*VA + Bt*VB
    im = At*VB - Bt*VA
    return [int(x) for x in re.entries()], [int(x) for x in im.entries()]

def _cross_job(b):
    """Chat[α,(b,n)] = sum_τ conj(ghat[τ,α]) * Ig[τ,(b,n)]/(cross_τ) * (kappa0/c_τ)     (ball enclosure; N x (p+1))
       inside triangles: Ig/cross = Jhat/(Rp2*PI4(n)) exactly (integers); cut triangles: ball enclosures from _cut_job."""
    ctx.prec = PREC
    Pf, tf, p = _G['Pf'], _G['tf'], _G['p']
    cx, cy, Rp = _G['cenf'][b]
    N = _G['Xr'].shape[1]
    ins = _G['inside_idx'][b]
    cut_idx, cut_val = _G['cut'][b]
    ratio = _G['k0_over_c']                                    # dict fine-triangle parent -> arb(kappa0/c_T) for lossy parents
    par = _G['par']; crossf = _G['crossf']
    Rp2 = Rp*Rp
    Ur = [(Pf[tf[ins, k], 0] - cx).astype(object) for k in range(3)]
    Ui = [(Pf[tf[ins, k], 1] - cy).astype(object) for k in range(3)]
    Jr, Ji = Jhat(Ur, Ui, Rp2, p)
    rows = list(ins) + list(cut_idx)
    nr = len(rows)
    # built-in consistency test (not needed for the proof): the pieces τ∩D_b tile the disk, hence
    #   sum_τ ∫_{τ∩D_b} (1-|U|^2/Rp^2) U^n dA = pi Rp^2/2 (n=0),  0 (n>=1)    -- must hold within the enclosures
    cro = crossf[ins].astype(object)
    tile_ok = True
    for n in range(p+1):
        tot = acb(arb(int((cro*Jr[n]).sum())), arb(int((cro*Ji[n]).sum())))/(arb(Rp2)*PI4(n))
        for k in range(len(cut_idx)): tot += deser_c(cut_val[k][n])
        expect = acb(arb.pi()*Rp2/2) if n == 0 else acb(0)
        tile_ok = tile_ok and bool(tot.overlaps(expect)) and bool((tot - expect).abs_upper() < arb(Rp)**(n+2)*arb(2)**(-200))
    Er = []; Ei = []
    lossy_in = [k for k, t in enumerate(ins) if int(par[t]) in ratio]
    Jr = [list(v) for v in Jr]; Ji = [list(v) for v in Ji]
    for k in lossy_in:
        f = ratio[int(par[ins[k]])]
        for n in range(p+1):
            Jr[n][k] = arb(Jr[n][k])*f; Ji[n][k] = arb(Ji[n][k])*f
    for k in range(len(ins)):
        for n in range(p+1):
            Er.append(Jr[n][k]); Ei.append(Ji[n][k])
    for k, t in enumerate(cut_idx):
        f = arb(Rp2)/arb(int(crossf[t]))
        if int(par[t]) in ratio: f = f*ratio[int(par[t])]
        for n in range(p+1):
            v = deser_c(cut_val[k][n])*(f*PI4(n))
            Er.append(v.real); Ei.append(v.imag)
    Xr, Xi = _G['Xr'], _G['Xi']
    Cr = arb_mat(N, p+1); Ci = arb_mat(N, p+1)
    CH = 3000
    for r0 in range(0, nr, CH):
        r1 = min(nr, r0 + CH); m = r1 - r0
        Em_r = arb_mat(m, p+1, Er[r0*(p+1):r1*(p+1)]); Em_i = arb_mat(m, p+1, Ei[r0*(p+1):r1*(p+1)])
        T = tf[rows[r0:r1]]                                    # ghat rows for these triangles (exact int64)
        Gr = np.zeros((m, N), dtype=np.int64); Gi = np.zeros_like(Gr)
        for j in range(3):
            E = Pf[T[:, (j+2) % 3]] - Pf[T[:, (j+1) % 3]]
            Ex = E[:, 0][:, None]; Ey = E[:, 1][:, None]
            xr = Xr[T[:, j]]; xi = Xi[T[:, j]]
            Gr += Ex*xi - Ey*xr
            Gi -= Ex*xr + Ey*xi
        At = arb_mat(fmpz_mat(m, N, Gr.ravel().tolist())).transpose(); Bt = arb_mat(fmpz_mat(m, N, Gi.ravel().tolist())).transpose()
        Cr = Cr + At*Em_r + Bt*Em_i                            # conj(g) * E = (Gr - i Gi)(Er + i Ei)
        Ci = Ci + At*Em_i - Bt*Em_r
    return b, [[(ser(Cr[al, n]), ser(Ci[al, n])) for n in range(p+1)] for al in range(N)], tile_ok

def _cell_job(k):
    """moments of an active coarse cell about its Taylor centre (actual units): mu[i][j], i<=2p, j<=p"""
    ctx.prec = PREC
    p, K = _G['p'], _G['K']
    sc = arb(1)/arb(1 << K)
    t = _G['act'][k]; a = _G['assign'][k]
    poly = [acb(arb(_G['P'][v][0])*sc, arb(_G['P'][v][1])*sc) for v in _G['tri'][t]]
    z0 = acb(arb(_G['cen'][a][0])*sc, arb(_G['cen'][a][1])*sc)
    mu = region_moments(poly, [], z0, 2*p, p)
    return k, [[ser_c(mu[i][j]) for j in range(p+1)] for i in range(2*p+1)]

def pmap(fn, jobs, procs):
    if procs <= 1: return [fn(j) for j in jobs]
    import multiprocessing as mp
    with mp.get_context('fork').Pool(procs) as pool:
        return pool.map(fn, jobs, chunksize=1)

# =====================================================================================================================
# 5.  Floating-point ORACLE (not on the proof path): proposes corrector coefficients and scalings
# =====================================================================================================================
def oracle_correctors(A_, Pf, tf, par, Kf, cenf, r_f, p, inside_idx, cut, DDraw_f, kappa_f, nb_bits=30):
    import scipy.sparse as sp, scipy.sparse.linalg as spla
    nt = len(tf); nc = len(cenf); nb = p+1; N = nc*nb
    h = 2.0**(-Kf); S = 1 << Kf
    k0 = float(A_['kappa0'])
    cT = np.array([float(c) for c in A_['cT']]); cf = cT[par]
    crossf = tri_cross(Pf, tf).astype(np.float64)
    # float I[τ,(b,n)] = ∫_τ D_{b,n}  (unscaled normalised representers, s=1)
    rows, cols, vals = [], [], []
    for b in range(nc):
        cx, cy, Rp = cenf[b]
        ins = inside_idx[b]
        Ur = [(Pf[tf[ins, k], 0] - cx)/float(Rp) for k in range(3)]; Ui = [(Pf[tf[ins, k], 1] - cy)/float(Rp) for k in range(3)]
        Jr, Ji = Jhat(Ur, Ui, 1.0, p)
        cidx, cval = cut[b]
        for n in range(nb):
            fac = (n+1)*(n+2)*(r_f[b]/float(Rp))**n/(math.pi*float(Rp)**2)
            rows.append(ins); cols.append(np.full(len(ins), b*nb+n)); vals.append(fac*crossf[ins]*(Jr[n] + 1j*Ji[n])/PI4(n))
            if len(cidx):
                cv = np.array([cfloat(deser_c(cval[k][n])) for k in range(len(cidx))])
                rows.append(np.array(cidx)); cols.append(np.full(len(cidx), b*nb+n)); vals.append(fac*cv/float(Rp)**n)
    I = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(nt, N))
    z = (Pf[:, 0] + 1j*Pf[:, 1])*h; zt = z[tf]
    area = crossf*h*h/2
    e = np.stack([zt[:, 2]-zt[:, 1], zt[:, 0]-zt[:, 2], zt[:, 1]-zt[:, 0]], axis=1)
    dzb = 1j*e/(4*area[:, None])
    onb = (np.abs(Pf[:, 0]) == S) | (np.abs(Pf[:, 1]) == S)
    dof = -np.ones(len(Pf), int); dof[~onb] = np.arange((~onb).sum()); nd = int((~onb).sum())
    Ii = dof[tf].ravel(); ok = Ii >= 0
    Dm = sp.csr_matrix(((dzb/cf[:, None]).ravel()[ok], (Ii[ok], np.repeat(np.arange(nt), 3)[ok])), shape=(nd, nt))
    I_, J_, V_ = [], [], []
    for i in range(3):
        di = dof[tf[:, i]]
        for j in range(3):
            dj = dof[tf[:, j]]; okk = (di >= 0) & (dj >= 0)
            I_.append(di[okk]); J_.append(dj[okk]); V_.append((area/cf*dzb[:, i]*np.conj(dzb[:, j]))[okk])
    Amat = sp.csc_matrix((np.concatenate(V_), (np.concatenate(I_), np.concatenate(J_))), shape=(nd, nd))
    Bm = (Dm @ I).toarray()
    lu = spla.splu(Amat)
    X = lu.solve(Bm)
    b1 = np.asarray(Dm @ area).ravel(); x1 = lu.solve(b1)
    g1 = np.asarray(I.T @ (1/cf)).ravel(); g11 = (area/cf).sum()
    gam = (g1 - b1.conj() @ X)/(g11 - np.vdot(b1, x1).real)
    X -= np.outer(x1, gam)
    DDf = DDraw_f*kappa_f[:, None]*kappa_f[None, :]
    Rm = DDf - Bm.conj().T @ X - np.outer(g1.conj(), gam)
    dg = np.abs(np.diag(Rm).real)
    e_sc = (-np.round(0.5*np.log2(dg))).astype(int)                 # functional scaling s = 2^e
    mx = np.maximum(np.abs(X.real).max(axis=0), np.abs(X.imag).max(axis=0))
    q = nb_bits - np.ceil(np.log2(mx)).astype(int)
    Xr = np.zeros((len(Pf), N), dtype=np.int64); Xi = np.zeros((len(Pf), N), dtype=np.int64)
    sc = 2.0**q
    Xr[~onb] = np.rint(X.real*sc[None, :]).astype(np.int64); Xi[~onb] = np.rint(X.imag*sc[None, :]).astype(np.int64)
    return Xr, Xi, (q - e_sc), e_sc, Rm

# =====================================================================================================================
# 6.  Main verification
# =====================================================================================================================
def run(args):
    t_start = time.time()
    kappa0 = Fraction(args.kappa0)
    D = np.load(args.data)
    log('=== lbb_square_certify: kappa0 = %s = %.10f,  data = %s' % (kappa0, float(kappa0), args.data))
    import flint
    log('python-flint %s, numpy %s, python %s; ball precision: %d bits;  processes: %d' % (flint.__version__, np.__version__, sys.version.split()[0], PREC, args.procs))
    log('certificate data sha256 = %s' % hashlib.sha256(open(args.data, 'rb').read()).hexdigest())
    # ------------------------------------------------------------------ Stage A
    A_ = stageA(D, kappa0); A_['kappa0'] = kappa0
    K, p, S, nc = A_['K'], A_['p'], A_['S'], A_['nc']
    nref = int(D['nref']); Kf = K + nref; f2 = 1 << nref; nb = p + 1; N = nc*nb
    eta = A_['eta']
    log('[A] triangulation of the square verified exactly: %d vertices, %d triangles, sum of areas = 4' % (len(A_['P']), len(A_['tri'])))
    log('[A] multiplier: w_T = 0 exactly on %d triangles; lossy passive: %d; active: %d' % (sum(A_['zero']), len(A_['lossy']), len(A_['act'])))
    log('[A] max |w_T| over lossy passive triangles <= %.12f ;  max |w_T| over active <= %.6f' % (float(A_['max_lossy']), float(max(A_['wbar'][t] for t in A_['act']))))
    if not (A_['max_lossy'] < kappa0):
        log('RESULT: NOT CERTIFIED -- kappa0 does not exceed the passive corner constant max|w_T| (step (2) fails).')
        return dict(certified=False, reason='kappa0 <= max passive |w|')
    log('[A] c_min = kappa0 - max|w_T|(lossy) = %.6e' % float(A_['cmin']))
    log('[A] Taylor centres: %d, degree p = %d, functionals N = %d, theta_max = %.6f, eta = 2^-%d' % (nc, p, N, float(max(A_['theta'])), int(D['eta_log2'])))
    eps_ub = q2arb(A_['eps'])
    log('[A] eps (exact rational sup of rho/c), upper bound: %.6e' % float(eps_ub.upper()))
    # ------------------------------------------------------------------ fine mesh
    Pc = np.array(A_['P'], dtype=np.int64); tric = np.array(A_['tri'], dtype=np.int64)
    Pf, tf, par = fine_mesh(Pc, tric, nref)
    crossf = tri_cross(Pf, tf)
    require(bool((crossf > 0).all()) and bool((crossf == np.array(A_['cross'], dtype=np.int64)[par]).all()), 'fine mesh orientation/areas')
    require(int(np.abs(Pf).max()) == (1 << Kf) and Kf <= 24, 'coordinate range')
    emaxf = edge_len_ub(Pf, tf)
    onbf = (np.abs(Pf[:, 0]) == (1 << Kf)) | (np.abs(Pf[:, 1]) == (1 << Kf))
    cenf = [(A_['cen'][a][0]*f2, A_['cen'][a][1]*f2, A_['Rrep'][a]*f2) for a in range(nc)]
    r_f = [A_['r_int'][a]*f2 for a in range(nc)]
    log('[B] corrector mesh: %d fine triangles, %d nodes (%d interior); grid 2^-%d' % (len(tf), len(Pf), int((~onbf).sum()), Kf))
    _G.update(Pf=Pf, tf=tf, p=p, cenf=cenf, Kf=Kf, K=K, par=par, crossf=crossf)
    # ------------------------------------------------------------------ Stage B: cut-triangle integrals (ball arithmetic)
    inside_idx = []; jobs = []
    for b in range(nc):
        ins, cand = classify(Pf, tf, emaxf, *cenf[b])
        inside_idx.append(np.where(ins)[0])
        ci = np.where(cand)[0]
        for ch in np.array_split(ci, max(1, len(ci)//150)): jobs.append((b, [int(i) for i in ch]))
    t0 = time.time()
    res = pmap(_cut_job, jobs, args.procs)
    cut = [([], []) for _ in range(nc)]
    for b, idxs, out in res:
        cut[b][0].extend(idxs); cut[b][1].extend(out)
    ncut = sum(len(c[0]) for c in cut); nins = sum(len(i) for i in inside_idx)
    log('[B] representer integrals: %d (triangle,disk) pairs inside (exact), %d rim candidates (ball arithmetic)  [%.0f s]' % (nins, ncut, time.time()-t0))
    # ------------------------------------------------------------------ Stage D1: representer-representer blocks
    lossy = A_['lossy']
    Pcf = Pc*f2; lossy_tri = tric[lossy]
    inv_k0 = q2arb(1/kappa0)
    _G.update(Pcf=Pcf, lossy_tri=lossy_tri, lossy_em=edge_len_ub(Pcf, lossy_tri), inv_k0=inv_k0,
              lossy_wt=[q2arb(1/A_['cT'][t] - 1/kappa0) for t in lossy])
    jobs = []
    for a in range(nc):
        for b in range(a, nc):
            dx = cenf[a][0]-cenf[b][0]; dyy = cenf[a][1]-cenf[b][1]
            if a != b and dx*dx + dyy*dyy >= (cenf[a][2]+cenf[b][2])**2: continue        # disks certified disjoint
            jobs.append((a, b))
    t0 = time.time()
    res = pmap(_dd_job, jobs, args.procs)
    DDraw = {}; uvec = {}
    for a, b, blk, uv in res:
        DDraw[(a, b)] = [[deser_c(blk[m][n]) for n in range(nb)] for m in range(nb)]
        if uv is not None: uvec[a] = [deser_c(x) for x in uv]
    log('[D1] representer-representer blocks: %d overlapping centre pairs  [%.0f s]' % (len(jobs), time.time()-t0))
    hK = arb(1)/arb(1 << Kf)                                                            # h = 2^-Kf exactly
    pi = arb.pi()
    kap = []                                                                            # kappa_{a,n} (actual units)
    for a in range(nc):
        r = arb(r_f[a])*hK; Rp = arb(cenf[a][2])*hK
        for n in range(nb): kap.append(r**n*((n+1)*(n+2))/(pi*Rp**(2*n+2)))
    # ------------------------------------------------------------------ Stage C: oracle
    t0 = time.time()
    DDraw_f = np.zeros((N, N), complex)
    for (a, b), blk in DDraw.items():
        Bf = np.array([[cfloat(blk[m][n]) for n in range(nb)] for m in range(nb)])
        DDraw_f[a*nb:(a+1)*nb, b*nb:(b+1)*nb] = Bf
        if a != b: DDraw_f[b*nb:(b+1)*nb, a*nb:(a+1)*nb] = Bf.conj().T
    kappa_f = np.array([float(k.mid()) for k in kap])
    if args.load_x and os.path.exists(args.load_x):
        Z = np.load(args.load_x); Xr, Xi, sx, e_sc = Z['Xr'].astype(np.int64), Z['Xi'].astype(np.int64), Z['sx'], Z['e_sc']
        log('[C] corrector coefficients loaded from %s' % args.load_x)
    else:
        Xr, Xi, sx, e_sc, _ = oracle_correctors(A_, Pf, tf, par, Kf, cenf, r_f, p, inside_idx, cut, DDraw_f, kappa_f)
        log('[C] oracle (floating point, NOT on the proof path): correctors computed  [%.0f s]' % (time.time()-t0))
    if args.corrupt:
        col, fac = args.corrupt.split(':'); fac = Fraction(fac)
        cols = range(N) if col == 'all' else [int(col)]
        for cc in cols:
            Xr[:, cc] = [int(Fraction(int(v))*fac) for v in Xr[:, cc]]; Xi[:, cc] = [int(Fraction(int(v))*fac) for v in Xi[:, cc]]
        log('[C] SELF-CHECK MODE: corrector column(s) %s multiplied by %s (deliberate corruption)' % (col, fac))
    if args.save_x: np.savez_compressed(args.save_x, Xr=Xr.astype(np.int32), Xi=Xi.astype(np.int32), sx=sx, e_sc=e_sc)
    sx = [int(v) for v in sx]; e_sc = [int(v) for v in e_sc]
    hsh = hashlib.sha256(); hsh.update(Xr.tobytes()); hsh.update(Xi.tobytes()); hsh.update(np.array(sx + e_sc, dtype=np.int64).tobytes())
    log('[C] correctors chi_alpha = sum_j (Xr+i Xi)[j,alpha] 2^-sx[alpha] phi_j : integer arrays %s, sha256 = %s' % (str(Xr.shape), hsh.hexdigest()))
    require(not Xr[onbf].any() and not Xi[onbf].any(), 'corrector does not vanish at a boundary node')
    xmax = int(max(np.abs(Xr).max(), np.abs(Xi).max())); emx = int(emaxf.max())
    require(6*emx*xmax < 2**62, 'int64 range for ghat')
    _G.update(Xr=Xr, Xi=Xi)
    # ------------------------------------------------------------------ Stage D2: corrector-corrector part (exact integers)
    B_ = 110
    cTn = A_['cT']
    Vpar = [(((1 << B_)*cTn[t].denominator) + 8*A_['cross'][t]*cTn[t].numerator - 1)//(8*A_['cross'][t]*cTn[t].numerator) for t in range(len(cTn))]
    for t in range(len(cTn)): require(Fraction(Vpar[t], 1 << B_) >= 1/(8*A_['cross'][t]*cTn[t]), 'weight upper bound')
    _G['Vw'] = np.array(Vpar, dtype=object)[par]
    nt = len(tf)
    CH = 3136
    t0 = time.time()
    res = pmap(_gcc_job, [(i, min(nt, i+CH)) for i in range(0, nt, CH)], args.procs)
    Gre = [0]*(N*N); Gim = [0]*(N*N)
    for re_, im_ in res:
        Gre = [x + y for x, y in zip(Gre, re_)]; Gim = [x + y for x, y in zip(Gim, im_)]
    log('[D2] corrector-corrector Gram (exact integer arithmetic, weights rounded UP)  [%.0f s]' % (time.time()-t0))
    # ------------------------------------------------------------------ Stage D3: representer-corrector part
    lossy_set = set(lossy)
    _G['k0_over_c'] = {t: q2arb(kappa0/cTn[t]) for t in lossy}
    _G['inside_idx'] = inside_idx; _G['cut'] = cut
    t0 = time.time()
    order = sorted(range(nc), key=lambda b: -len(inside_idx[b]))
    res = pmap(_cross_job, order, args.procs)
    Chat = [[None]*N for _ in range(N)]
    for b, blk, tile_ok in res:
        require(tile_ok, 'tiling identity of the representer integrals violated for centre %d' % b)
        for al in range(N):
            for n in range(nb): Chat[al][b*nb+n] = acb(deser(blk[al][n][0]), deser(blk[al][n][1]))
    log('[D3] representer-corrector cross terms (exact integers inside disks, balls on rim triangles); tiling identity sum_τ ∫_{τ∩D} = ∫_D verified for all %d disks and degrees  [%.0f s]' % (nc, time.time()-t0))
    # ------------------------------------------------------------------ Stage D4: constants   u_beta = ∫(1/c)(D_beta - d chi_beta/dz),  g11 = ∫ 1/c
    t0 = time.time()
    two = arb(2)
    g11 = q2arb(sum(Fraction(A_['cross'][t], 2*(1 << (2*K)))/cTn[t] for t in range(len(cTn))))
    # exact row sums of ghat over the children of each coarse triangle
    psum_r = {}; psum_i = {}
    tot_r = [0]*N; tot_i = [0]*N
    CH2 = 4096
    for i0 in range(0, nt, CH2):
        i1 = min(nt, i0+CH2)
        Gr, Gi = _ghat_rows(i0, i1)
        Gr = Gr.astype(object); Gi = Gi.astype(object)
        sr = Gr.sum(axis=0); si = Gi.sum(axis=0)
        tot_r = [x + int(y) for x, y in zip(tot_r, sr)]; tot_i = [x + int(y) for x, y in zip(tot_i, si)]
        pp = par[i0:i1]
        for t in np.unique(pp):
            if int(t) in lossy_set:
                sel = np.where(pp == t)[0]
                a_r = Gr[sel].sum(axis=0); a_i = Gi[sel].sum(axis=0)
                if int(t) in psum_r:
                    psum_r[int(t)] = psum_r[int(t)] + a_r; psum_i[int(t)] = psum_i[int(t)] + a_i
                else:
                    psum_r[int(t)] = a_r; psum_i[int(t)] = a_i
    require(all(v == 0 for v in tot_r) and all(v == 0 for v in tot_i), 'sum of ghat over all triangles must vanish (∫ d chi/dz = 0)')
    sig = []; phi = []
    for a in range(nc):
        for n in range(nb):
            al = a*nb + n
            s = two**e_sc[al]
            sig.append(s*kap[al])
            phi.append(s*((n+1)*(n+2))*arb(r_f[a])**n/(pi*arb(cenf[a][2])**(2*n+2)))
    u = []
    for a in range(nc):
        for n in range(nb):
            al = a*nb + n
            corr = acb(0)
            for t in lossy:
                if t in psum_r: corr += A_lossy_w(A_, t, kappa0)*acb(int(psum_r[t][al]), int(psum_i[t][al]))
            u.append(sig[al]*uvec[a][n] - corr*hK*(two**(-sx[al]))/4)
    # ------------------------------------------------------------------ Stage D5: assemble R_up
    Rup = [[None]*N for _ in range(N)]
    twoB = two**(-B_)
    cfac = [(two**(-sx[al])) for al in range(N)]
    colf = []
    for b in range(nc):
        for n in range(nb):
            colf.append(phi[b*nb+n]*(two**Kf)/(2*q2arb(kappa0)*arb(cenf[b][2])**2*PI4(n)))
    Cfull = [[cfac[al]*colf[be]*Chat[al][be] for be in range(N)] for al in range(N)]
    for a in range(nc):
        for b in range(nc):
            key = (a, b) if a <= b else (b, a)
            blk = DDraw.get(key)
            for m in range(nb):
                al = a*nb + m
                for n in range(nb):
                    be = b*nb + n
                    if blk is None: dd = acb(0)
                    elif a <= b: dd = blk[m][n]
                    else: dd = blk[n][m].conjugate()
                    v = sig[al]*sig[be]*dd - Cfull[al][be] - Cfull[be][al].conjugate()
                    v += cfac[al]*cfac[be]*twoB*acb(Gre[al*N+be], Gim[al*N+be])
                    v -= u[al].conjugate()*u[be]/g11
                    Rup[al][be] = v
    Rmid = np.array([[cfloat(Rup[i][j]) for j in range(N)] for i in range(N)])
    rad = max(float(Rup[i][j].real.rad()) + float(Rup[i][j].imag.rad()) for i in range(N) for j in range(N))
    log('[D5] R_up assembled: N = %d, diag in [%.3e, %.3e], max entry radius %.2e, hermitian defect of midpoints %.2e  [%.0f s]'
        % (N, Rmid.diagonal().real.min(), Rmid.diagonal().real.max(), rad, np.abs(Rmid - Rmid.conj().T).max(), time.time()-t0))
    # ------------------------------------------------------------------ Stage E1: cell forms  S (complex symmetric), H (hermitian psd)
    t0 = time.time()
    _G.update(P=A_['P'], tri=A_['tri'], cen=A_['cen'], act=A_['act'], assign=A_['assign'])
    res = pmap(_cell_job, list(range(len(A_['act']))), args.procs)
    hc = arb(1)/arb(1 << K)
    Sb = [[[acb(0) for _ in range(nb)] for _ in range(nb)] for _ in range(nc)]
    Hb = [[[acb(0) for _ in range(nb)] for _ in range(nb)] for _ in range(nc)]
    eta_a = q2arb(eta)
    for k, mus in res:
        t = A_['act'][k]; a = A_['assign'][k]
        wT = acb(q2arb(A_['w'][t][0]), q2arb(A_['w'][t][1])); wb = q2arb(A_['wbar'][t])
        mu = [[deser_c(mus[i][j]) for j in range(nb)] for i in range(2*p+1)]
        for m in range(nb):
            for n in range(nb):
                Sb[a][m][n] += wT*mu[m+n][0]
                Hb[a][m][n] += (eta_a*wb)*mu[n][m]
    for a in range(nc):
        r = arb(A_['r_int'][a])*hc
        for m in range(nb):
            for n in range(nb):
                fct = r**(-(m+n))*(two**(-(e_sc[a*nb+m] + e_sc[a*nb+n])))
                Sb[a][m][n] = Sb[a][m][n]*fct; Hb[a][m][n] = Hb[a][m][n]*fct
    qS = arb(0); qH = arb(0)
    for a in range(nc):
        fs = arb(0); fh = arb(0)
        for m in range(nb):
            for n in range(nb):
                x = Sb[a][m][n].abs_upper(); y = Hb[a][m][n].abs_upper(); fs += x*x; fh += y*y
        qS = qS.max(fs.sqrt()); qH = qH.max(fh.sqrt())
    qn = arb(float((qS + qH).upper())*(1 + 1e-12) + 1e-300)
    require(bool(qn >= qS + qH), 'q bound')
    log('[E1] cell forms: ||S||_2 + ||H||_2 <= q = %.6e  [%.0f s]' % (float(qn.upper()), time.time()-t0))
    # ------------------------------------------------------------------ Stage E2: factor  R_up <= F F^* + delta I
    t0 = time.time()
    Rh = (Rmid + Rmid.conj().T)/2
    dval, U = np.linalg.eigh(Rh)                                                        # oracle
    Ff = U*np.sqrt(np.clip(dval, 0, None))[None, :]
    Fm = acb_mat(N, N, [complex(v) for v in Ff.ravel()])                                # exact dyadic entries
    Rm_ = acb_mat(N, N, [Rup[i][j] for i in range(N) for j in range(N)])
    Eres = Rm_ - Fm*Fm.conjugate().transpose()
    fro2 = arb(0); f2n = arb(0)
    for i in range(N):
        for j in range(N):
            x = Eres[i, j].abs_upper(); fro2 += x*x
            y = Fm[i, j].abs_upper(); f2n += y*y
    delta = fro2.sqrt(); fn = f2n.sqrt()
    log('[E2] R_up <= F F^* + delta I with delta = ||R_up - F F^*||_F <= %.6e ;  ||F||_F <= %.6e ; eig(R_mid) in [%.3e, %.3e]  [%.0f s]'
        % (float(delta.upper()), float(fn.upper()), dval.min(), dval.max(), time.time()-t0))
    # ------------------------------------------------------------------ Stage E3: lambda_max of the real form of  beta -> Q(F beta)
    t0 = time.time()
    Sfull = acb_mat(N, N); Hfull = acb_mat(N, N)
    for a in range(nc):
        for m in range(nb):
            for n in range(nb):
                Sfull[a*nb+m, a*nb+n] = Sb[a][m][n]; Hfull[a*nb+m, a*nb+n] = Hb[a][m][n]
    Am = Fm.transpose()*Sfull*Fm                                                        # complex symmetric
    Hh = Fm.conjugate().transpose()*Hfull*Fm                                            # hermitian
    # beta = x+iy :  Re(beta^T A beta) + beta^* Hh beta = [x;y]^T M [x;y],
    # M = [[A1+H1, -A2-H2], [-A2+H2, -A1+H1]]   (A=A1+iA2, Hh=H1+iH2; exact M is symmetric)
    n2 = 2*N
    Mm = arb_mat(n2, n2)
    for i in range(N):
        for j in range(N):
            a_ = Am[i, j]; h_ = Hh[i, j]
            Mm[i, j] = a_.real + h_.real
            Mm[i, N+j] = -a_.imag - h_.imag
            Mm[N+i, j] = -a_.imag + h_.imag
            Mm[N+i, N+j] = -a_.real + h_.real
    Mf = np.array([[float(Mm[i, j].mid()) for j in range(n2)] for i in range(n2)])
    ev, Vf = np.linalg.eigh((Mf + Mf.T)/2)                                              # oracle
    Vm = arb_mat(n2, n2, [float(v) for v in Vf.ravel()])
    Vt = Vm.transpose()
    Y = Vt*Mm*Vm; Gm = Vt*Vm
    lam1 = arb(0)
    for i in range(n2):
        num = Y[i, i]; den = Gm[i, i]
        for j in range(n2):
            if j != i:
                num += abs(Y[i, j]); den -= abs(Gm[i, j])
        if not (den > 0):
            log('RESULT: NOT CERTIFIED -- Gershgorin denominator not certified positive'); return dict(certified=False, reason='gershgorin')
        lam1 = lam1.max(num/den)
    log('[E3] lambda_1 >= lambda_max(M) certified by Gershgorin after congruence:  lambda_1 = %.9f   (float eig: %.9f)  [%.0f s]'
        % (float(lam1.upper()), ev[-1], time.time()-t0))
    # ------------------------------------------------------------------ final inequality
    Lam = lam1.max(delta*qn) + delta.sqrt()*qn*fn
    total = Lam + eps_ub
    log('[F] sup Q <= Lambda_up = max(lambda_1, delta q) + sqrt(delta) q ||F|| <= %.9f ;  eps <= %.3e ;  Lambda_up + eps <= %.9f'
        % (float(Lam.upper()), float(eps_ub.upper()), float(total.upper())))
    ok = bool(total < 1)
    beta2 = (1 - kappa0)/2
    if ok:
        bl = q2arb(beta2).sqrt()
        log('RESULT: CERTIFIED   kappa(square) <= kappa0 = %s = %.6f ;   beta^2 >= (1-kappa0)/2 = %s = %.6f ;   beta >= %.6f'
            % (kappa0, float(kappa0), beta2, float(beta2), float(bl.lower())))
    else:
        log('RESULT: NOT CERTIFIED at kappa0 = %s (Lambda_up + eps is not certified < 1); no statement about kappa is made.' % kappa0)
    log('total wall time %.0f s' % (time.time()-t_start))
    if args.dump:
        np.savez_compressed(args.dump, Rmid=Rmid, Xr=Xr.astype(np.int32), Xi=Xi.astype(np.int32), sx=np.array(sx), e_sc=np.array(e_sc),
                            Sf=np.array([[[cfloat(Sb[a][m][n]) for n in range(nb)] for m in range(nb)] for a in range(nc)]),
                            Hf=np.array([[[cfloat(Hb[a][m][n]) for n in range(nb)] for m in range(nb)] for a in range(nc)]),
                            lam1=float(lam1.upper()), Lam=float(Lam.upper()), eps=float(eps_ub.upper()), delta=float(delta.upper()),
                            kappa0=float(kappa0), u=np.array([cfloat(x) for x in u]), g11=float(g11.mid()))
    return dict(certified=ok, kappa0=kappa0, Lam=float(Lam.upper()), lam1=float(lam1.upper()), eps=float(eps_ub.upper()),
                delta=float(delta.upper()), total=float(total.upper()))

def A_lossy_w(A_, t, kappa0):
    return q2arb(1/A_['cT'][t] - 1/kappa0)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--data', default='lbb_square_cert_data.npz')
    ap.add_argument('--kappa0', default='33/50')
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--log', default=None)
    ap.add_argument('--corrupt', default=None, help='self-check: "<column>:<factor>" or "all:<factor>" multiplies corrector column(s)')
    ap.add_argument('--save-x', dest='save_x', default=None)
    ap.add_argument('--load-x', dest='load_x', default=None)
    ap.add_argument('--dump', default=None, help='save float copies of R_up etc. for the independent quadrature check')
    args = ap.parse_args()
    if args.log: _LOG[0] = open(args.log, 'w')
    try:
        out = run(args)
    except (Ambiguous, CheckFailed) as ex:
        log('RESULT: NOT CERTIFIED -- verification aborted: %s: %s' % (type(ex).__name__, ex))
        sys.exit(2)
    sys.exit(0 if out.get('certified') else 1)
