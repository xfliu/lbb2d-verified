#!/usr/bin/env python
"""
lbb_polygon_certify.py -- computer-assisted proof of  kappa(Omega) <= kappa0  for a simple polygon Omega with dyadic
vertices, hence  beta(Omega)^2 >= (1-kappa0)/2  for the inf-sup (LBB) constant of the divergence (2D).

    kappa := sup_{f in A2_0(Omega)} |int f^2| / int |f|^2        (A2_0: L2 holomorphic functions with mean zero)
    beta^2 = (1-kappa)/2                                          (Costabel-Dauge, arXiv:1303.6141; taken as given)

Usage:  python lbb_polygon_certify.py --data <cert_data.npz> --kappa0 q1[,q2,...] [--nref n] [--eta-log2 k] [--procs 32]
        python lbb_polygon_certify.py --data <cert_data.npz> --scan q1,q2,...   (floating-point prediction only, certifies nothing)

Differences to lbb_square_certify.py (round 1): general polygon (exact tiling / boundary / distance checks), active cells given
as red-refinement sub-triangles of active mesh triangles, per-cell theta, continuous piecewise QUADRATIC correctors (P2) on a
red refinement of the multiplier mesh (d chi/dz is piecewise linear), several kappa0 per process.

Arithmetic on the proof path: exact integers / rationals (Python int, fractions.Fraction, FLINT fmpz_mat) and ball arithmetic
(Arb via python-flint).  Floating point (numpy/scipy) is used ONLY as an oracle (correctors, scalings, approximate factor F,
approximate eigenbasis V); these enter the proof as exact dyadic numbers.  See the proof-audit file.
"""
import sys, os, math, time, argparse, hashlib, pickle, gc, threading, glob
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


def hsym(Vr, Vi, nmax):
    return hpolys(list(Vr), list(Vi), nmax)

def Jhat1(Ur, Ui, Rp2, p):
    """Exact first-moment integrals over a triangle tau with vertices a + U_k (k=0,1,2; grid units), barycentric lambda_k:
         ∫_tau lambda_k (1-|U|^2/Rp2) U^n dA = cross_tau * J[k][n] / (Rp2 (n+1)(n+2)(n+3)(n+4)(n+5)),   cross_tau = 2|tau|,
         J[k][n] = Rp2 (n+4)(n+5) h_n(U0,U1,U2,U_k) - (n+1) sum_l (1+delta_kl) conj(U_l) h_{n+1}(U0,U1,U2,U_k,U_l).
       Derivation (h = complete homogeneous symmetric polynomials, from ∫_tau lambda^alpha = 2|tau| alpha!/(|alpha|+2)!):
         ∫_tau lambda_k U^m = 2|tau| h_m(U0,U1,U2,U_k)/((m+1)(m+2)(m+3)),
         ∫_tau lambda_k lambda_l U^m = 2|tau| (1+delta_kl) h_m(U0,U1,U2,U_k,U_l)/((m+1)(m+2)(m+3)(m+4)),   conj(U) = sum_l lambda_l conj(U_l).
       Returns (Jr, Ji) with Jr[k][n], Ji[k][n].  Exact for integer (object) arrays; also usable with float arrays."""
    Ur = list(Ur); Ui = list(Ui)
    h5 = {}
    for k in range(3):
        for l in range(k, 3):
            h5[(k, l)] = hsym(Ur + [Ur[k], Ur[l]], Ui + [Ui[k], Ui[l]], p+1)
    Jr = []; Ji = []
    for k in range(3):
        h4r, h4i = hsym(Ur + [Ur[k]], Ui + [Ui[k]], p)
        accr = [0]*(p+1); acci = [0]*(p+1)
        for l in range(3):
            hr, hi = h5[(min(k, l), max(k, l))]
            f = 2 if l == k else 1
            for n in range(p+1):
                accr[n] = accr[n] + f*(Ur[l]*hr[n+1] + Ui[l]*hi[n+1])
                acci[n] = acci[n] + f*(Ur[l]*hi[n+1] - Ui[l]*hr[n+1])
        Jr.append([Rp2*((n+4)*(n+5))*h4r[n] - (n+1)*accr[n] for n in range(p+1)])
        Ji.append([Rp2*((n+4)*(n+5))*h4i[n] - (n+1)*acci[n] for n in range(p+1)])
    return Jr, Ji

def PI5(n): return (n+1)*(n+2)*(n+3)*(n+4)*(n+5)

def p2_nodes(Pf, tf):
    """nodes of the P2 space on the triangulation (Pf, tf): vertices (coordinates doubled) and edge midpoints.
    Returns Pg (integer coordinates in units half of those of Pf), nodes6[t] = [v0,v1,v2,m0,m1,m2] (m_i = midpoint of the
    edge opposite to vertex i), and the boundary flag of each node (node on an edge that belongs to one triangle only)."""
    e = np.sort(np.concatenate([tf[:, [1, 2]], tf[:, [2, 0]], tf[:, [0, 1]]]), axis=1)
    ue, inv, cnt = np.unique(e, axis=0, return_inverse=True, return_counts=True)
    inv = inv.reshape(3, -1).T + len(Pf)
    Pg = np.vstack([2*Pf, Pf[ue[:, 0]] + Pf[ue[:, 1]]])
    nodes6 = np.concatenate([tf, inv], axis=1)
    onb = np.zeros(len(Pg), bool)
    be = np.where(cnt == 1)[0]
    onb[ue[be].ravel()] = True; onb[len(Pf) + be] = True
    return Pg, nodes6, onb

# =====================================================================================================================
# 3.  Stage A: exact verification of the certificate data (kappa0-independent part)
# =====================================================================================================================
def seg_intersect_proper(p, q, r, s):
    """exact: do the closed segments pq and rs intersect?"""
    def orient(a, b, c): return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
    def on(a, b, c): return min(a[0], b[0]) <= c[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= c[1] <= max(a[1], b[1])
    o1, o2, o3, o4 = orient(p, q, r), orient(p, q, s), orient(r, s, p), orient(r, s, q)
    if ((o1 > 0) != (o2 > 0)) and o1 != 0 and o2 != 0 and ((o3 > 0) != (o4 > 0)) and o3 != 0 and o4 != 0: return True
    if o1 == 0 and on(p, q, r): return True
    if o2 == 0 and on(p, q, s): return True
    if o3 == 0 and on(r, s, p): return True
    if o4 == 0 and on(r, s, q): return True
    return False

def child_tri(T, j):
    """j-th child of the red refinement of T (vertices as integer pairs in units that are halved: returns DOUBLED-unit coordinates)"""
    a, b, c = [(2*x, 2*y) for (x, y) in T]
    ab = ((a[0]+b[0])//2, (a[1]+b[1])//2); bc = ((b[0]+c[0])//2, (b[1]+c[1])//2); ca = ((c[0]+a[0])//2, (c[1]+a[1])//2)
    return [(a, ab, ca), (ab, b, bc), (ca, bc, c), (ab, bc, ca)][j]

def stageA(D):
    K = int(D['K']); Km = int(D['Km']); p = int(D['p'])
    S = 1 << K
    pts_all = [(int(x), int(y)) for x, y in D['poly']]
    plen = [int(v) for v in D['poly_len']] if 'poly_len' in D.files else [len(pts_all)]
    require(sum(plen) == len(pts_all) and all(n >= 3 for n in plen), 'polygon component lengths')
    comps = []; o = 0
    for n in plen: comps.append(pts_all[o:o+n]); o += n
    P = [(int(x), int(y)) for x, y in D['P']]; tri = [tuple(int(v) for v in T) for T in D['tri']]
    Mre = [int(v) for v in D['Mre']]; Mim = [int(v) for v in D['Mim']]
    pasflag = [bool(v) for v in D['pas']]
    nv, nt = len(P), len(tri)
    # --- A0: the boundary: component 0 is a simple closed polygon, counter-clockwise (outer boundary); the other components are simple
    #     closed polygons, clockwise (holes), pairwise disjoint, each inside component 0 and outside every other hole.
    #     Omega := interior(component 0) minus the closed hole regions; every side is directed so that Omega lies on its LEFT.
    def sarea2(c): return sum(c[i][0]*c[(i+1) % len(c)][1] - c[(i+1) % len(c)][0]*c[i][1] for i in range(len(c)))
    def strictly_inside(pt, c):
        """exact crossing-number test; pt must not lie on the polygon c (guaranteed by the disjointness test below)"""
        ins = False; n = len(c)
        for i in range(n):
            (ax, ay), (bx, by) = c[i], c[(i+1) % n]
            if (ay > pt[1]) != (by > pt[1]):
                lhs = (pt[0]-ax)*(by-ay); rhs = (pt[1]-ay)*(bx-ax)
                if (lhs < rhs) if by > ay else (lhs > rhs): ins = not ins
        return ins
    for ci, c in enumerate(comps):
        n = len(c); a2c = sarea2(c)
        require(a2c > 0 if ci == 0 else a2c < 0, 'orientation of boundary component %d (outer: counter-clockwise, holes: clockwise)' % ci)
        for i in range(n):
            for j in range(i+1, n):
                if j == i+1 or (i == 0 and j == n-1):                    # adjacent sides: must not be collinear-overlapping
                    a, b, c3 = (c[i], c[(i+1) % n], c[(i+2) % n]) if j == i+1 else (c[n-1], c[0], c[1])
                    cr = (b[0]-a[0])*(c3[1]-b[1]) - (b[1]-a[1])*(c3[0]-b[0]); dt = (b[0]-a[0])*(c3[0]-b[0]) + (b[1]-a[1])*(c3[1]-b[1])
                    require(cr != 0 or dt > 0, 'degenerate polygon vertex')
                else:
                    require(not seg_intersect_proper(c[i], c[(i+1) % n], c[j], c[(j+1) % n]), 'polygon sides intersect')
    for ci in range(len(comps)):
        for cj in range(ci+1, len(comps)):
            a, b = comps[ci], comps[cj]
            for i in range(len(a)):
                for j in range(len(b)):
                    require(not seg_intersect_proper(a[i], a[(i+1) % len(a)], b[j], b[(j+1) % len(b)]), 'boundary components %d and %d meet' % (ci, cj))
    for cj in range(1, len(comps)):
        require(strictly_inside(comps[cj][0], comps[0]), 'hole %d is not inside the outer polygon' % cj)
        require(not strictly_inside(comps[0][0], comps[cj]), 'outer polygon inside hole %d' % cj)
        for ck in range(1, len(comps)):
            if ck != cj: require(not strictly_inside(comps[cj][0], comps[ck]), 'hole %d lies inside hole %d' % (cj, ck))
    sides = [(c[i], c[(i+1) % len(c)]) for c in comps for i in range(len(c))]
    poly = pts_all; nvp = len(sides)
    area2 = sum(sarea2(c) for c in comps)                               # 2 area(Omega) = outer area minus hole areas
    require(area2 > 0, 'area of Omega')
    def on_side(pt, k):
        a, b = sides[k]
        cr = (pt[0]-a[0])*(b[1]-a[1]) - (pt[1]-a[1])*(b[0]-a[0])
        dt = (pt[0]-a[0])*(b[0]-a[0]) + (pt[1]-a[1])*(b[1]-a[1])
        return cr == 0 and 0 <= dt <= (b[0]-a[0])**2 + (b[1]-a[1])**2
    def along_side(i, j, k):
        a, b = sides[k]
        return on_side(P[i], k) and on_side(P[j], k) and (P[j][0]-P[i][0])*(b[0]-a[0]) + (P[j][1]-P[i][1])*(b[1]-a[1]) > 0
    # --- A1: the triangles tile the closed polygon.
    #     N(z) := number of triangles containing z is locally constant off the edges and does not change across an edge used by two
    #     positively oriented triangles in opposite directions.  Edges used once lie on a side of the boundary AND are directed like
    #     that side (Omega on the left); so N is constant on Omega (=: N_Om), on every hole (=: N_j) and 0 on the unbounded component,
    #     and crossing a side from Omega to the other component N drops by the number (>= 0) of unpaired edges through the crossing
    #     point: N_Om >= N_j >= 0.  sum of areas = N_Om area(Omega) + sum_j N_j area(hole_j) = area(Omega) then forces N_Om = 1, N_j = 0.
    cross = []; dedges = {}
    for t, T in enumerate(tri):
        (x0, y0), (x1, y1), (x2, y2) = (P[v] for v in T)
        cr = (x1-x0)*(y2-y0) - (y1-y0)*(x2-x0)
        require(cr > 0, 'triangle %d not positively oriented' % t)
        cross.append(cr)
        for i in range(3):
            e = (T[i], T[(i+1) % 3])
            require(e not in dedges, 'directed edge used twice')
            dedges[e] = t
    require(sum(cross) == area2, 'areas of the triangles do not sum to the area of the polygon')
    onb = [False]*nv
    for (i, j) in dedges:
        if (j, i) not in dedges:
            require(any(along_side(i, j, k) for k in range(nvp)), 'unpaired edge not on a side of the boundary (or directed against it)')
            onb[i] = True; onb[j] = True
    # --- A2: m = 0 on the boundary (every boundary point lies on an unpaired edge; m is linear there with zero end values)
    for v in range(nv):
        if onb[v]: require(Mre[v] == 0 and Mim[v] == 0, 'm != 0 at a boundary vertex')
    # --- A3: w_T = 1 - dm/dzbar exactly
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
    # --- A4: dyadic upper bounds wbar_T >= |w_T|; passive / active split
    wbar = [Fraction(0)]*nt
    for t in range(nt):
        if not zero[t]:
            a2 = w[t][0]**2 + w[t][1]**2
            r = isqrt((a2.numerator << 96)//a2.denominator) + 1
            wb = Fraction(r, 1 << 48)
            require(wb*wb >= a2, 'wbar')
            wbar[t] = wb
    lossy = [t for t in range(nt) if (not zero[t]) and pasflag[t]]
    act = [t for t in range(nt) if (not zero[t]) and not pasflag[t]]
    for t in range(nt):
        if any(onb[v] for v in tri[t]): require(zero[t] or pasflag[t], 'a triangle touching the boundary is active')
    # --- A5: active cells = red-refinement sub-triangles of the active triangles (complete prefix-free families of paths)
    cpar = [int(v) for v in D['cell_par']]; cpath = [tuple(int(j) for j in row if j >= 0) for row in D['cell_path']]
    assign = [int(a) for a in D['assign']]
    ncell = len(cpar); require(len(cpath) == ncell and len(assign) == ncell, 'cell arrays')
    Lmax = max([len(q) for q in cpath] + [0])
    bypar = {}
    for i in range(ncell): bypar.setdefault(cpar[i], []).append(cpath[i])
    require(set(bypar.keys()) == set(act), 'cells must cover exactly the active triangles')
    for t, paths in bypar.items():
        require(all(0 <= j <= 3 for q in paths for j in q), 'path digits')
        require(sum(Fraction(1, 4**len(q)) for q in paths) == 1, 'cells of triangle %d: Kraft sum != 1' % t)
        sp_ = sorted(paths)
        for i in range(len(sp_)-1):
            require(sp_[i+1][:len(sp_[i])] != sp_[i], 'cells of triangle %d: a path is a prefix of another' % t)
    cellv = []                                                    # cell vertices in units 2^-(K+Lmax)
    for i in range(ncell):
        T = [P[v] for v in tri[cpar[i]]]
        for j in cpath[i]: T = child_tri(T, j)
        f = 1 << (Lmax - len(cpath[i]))
        cellv.append([(x*f, y*f) for (x, y) in T])
    # --- A6: Taylor centres: a in closure(Omega), open D(a,R_a) does not meet the boundary  =>  D(a,R_a) inside Omega
    cen = [(int(x), int(y)) for x, y in D['cen']]; R_int = [int(v) for v in D['R_int']]
    r_int = [int(v) for v in D['r_int']]; Rrep = [int(v) for v in D['Rrep']]
    nc = len(cen)
    for a in range(nc):
        ax, ay = cen[a]
        require(R_int[a] > 0 and 0 < Rrep[a] < R_int[a] and r_int[a] > 0, 'centre %d radii' % a)
        for k in range(nvp):                                         # all sides of all boundary components
            (px, py), (qx, qy) = sides[k]
            dx, dy = qx-px, qy-py; vx, vy = ax-px, ay-py
            tt = vx*dx + vy*dy; d2 = dx*dx + dy*dy
            if tt <= 0: ok = vx*vx + vy*vy >= R_int[a]**2
            elif tt >= d2: ok = (ax-qx)**2 + (ay-qy)**2 >= R_int[a]**2
            else: ok = (vx*dy - vy*dx)**2 >= R_int[a]**2*d2
            require(ok, 'centre %d: R_a exceeds the distance to side %d' % (a, k))
        inside = False
        for T in tri:
            (x0, y0), (x1, y1), (x2, y2) = (P[v] for v in T)
            if ((x1-x0)*(ay-y0) - (y1-y0)*(ax-x0) >= 0 and (x2-x1)*(ay-y1) - (y2-y1)*(ax-x1) >= 0
                    and (x0-x2)*(ay-y2) - (y0-y2)*(ax-x2) >= 0): inside = True; break
        require(inside, 'centre %d not in the closed polygon' % a)
    # cells inside D(a, r_T), r_T < R_a;  theta_T^2 = r_T^2/R_a^2 (rational)
    fL = 1 << Lmax
    coefW = [Fraction(0)]*nc; th2max = Fraction(0); cells_of = [[] for _ in range(nc)]
    for i in range(ncell):
        a = assign[i]; require(0 <= a < nc, 'assignment')
        r2 = max((x - cen[a][0]*fL)**2 + (y - cen[a][1]*fL)**2 for (x, y) in cellv[i])
        R2 = (R_int[a]*fL)**2
        require(r2 < R2, 'cell %d not inside D(a,R_a)' % i)
        th2 = Fraction(r2, R2); th2max = max(th2max, th2)
        coefW[a] += wbar[cpar[i]]*th2**(p+2)
        cells_of[a].append(i)
    # --- A7: rho_0(t) = sum over cells T whose disk D(a_T,R_T) is not certified disjoint from the mesh triangle t of wbar_T theta_T^(2p+4)
    rho0 = []
    for t, T in enumerate(tri):
        pts = [P[v] for v in T]
        em = isqrt(max((pts[(i+1) % 3][0]-pts[i][0])**2 + (pts[(i+1) % 3][1]-pts[i][1])**2 for i in range(3))) + 1
        rho = Fraction(0)
        for a in range(nc):
            lim = (R_int[a] + em)**2
            if not all((x-cen[a][0])**2 + (y-cen[a][1])**2 >= lim for (x, y) in pts): rho += coefW[a]
        rho0.append(rho)
    return dict(K=K, Km=Km, p=p, S=S, poly=poly, ncomp=len(comps), nsides=nvp, area2=area2, P=P, tri=tri, cross=cross, onb=onb, w=w, zero=zero, wbar=wbar, lossy=lossy, act=act,
                cpar=cpar, cpath=cpath, cellv=cellv, Lmax=Lmax, assign=assign, cen=cen, R_int=R_int, r_int=r_int, Rrep=Rrep, nc=nc,
                th2max=th2max, rho0=rho0, ncell=ncell,
                max_lossy=max([wbar[t] for t in lossy]) if lossy else Fraction(0))

def weights(A_, kappa0, eta):
    """kappa0-dependent exact quantities: c_T (rational), eps (rational)"""
    cT = [kappa0]*len(A_['tri'])
    for t in A_['lossy']: cT[t] = kappa0 - A_['wbar'][t]
    cmin = min(cT)
    eps = None
    if cmin > 0:
        eps = (1 + 1/eta)*max(A_['rho0'][t]/cT[t] for t in range(len(cT)))
    return cT, cmin, eps

# =====================================================================================================================
# 4.  Workers (all proof-path computations in them are exact or ball arithmetic)
# =====================================================================================================================
def _cut_job(job):
    """ball enclosures of  Ig_k[tau,n] = ∫_{tau∩D_b} lambda_k (1-|U|^2/Rp^2) U^n dA  (grid units), k=0,1,2, for rim candidates.
       lambda_k(U) = c_k + d_k U + conj(d_k) conj(U),  d_k = -i conj(E_k)/(2 cross),  c_k = 1 - 2 Re(d_k U_k)   (exact rationals)."""
    b, idxs = job
    ctx.prec = PREC
    Pg, n6, crossg, p = _G['Pg'], _G['n6'], _G['crossg'], _G['p']
    cx, cy, Rp = _G['cenf'][b]
    c = acb(cx, cy); rho = arb(Rp); R2 = rho*rho
    out = []
    for i in idxs:
        V = [(int(Pg[v, 0]), int(Pg[v, 1])) for v in n6[i, :3]]
        mu = region_moments([acb(x, y) for x, y in V], [(c, rho)], c, p+2, 2)
        cr = int(crossg[i])
        B0 = [mu[n][0] - mu[n+1][1]/R2 for n in range(p+1)]
        B1 = [mu[n+1][0] - mu[n+2][1]/R2 for n in range(p+1)]
        B2 = [mu[n][1] - mu[n+1][2]/R2 for n in range(p+1)]
        row = []
        for k in range(3):
            Ex = V[(k+2) % 3][0] - V[(k+1) % 3][0]; Ey = V[(k+2) % 3][1] - V[(k+1) % 3][1]
            d = acb(arb(-Ey), arb(-Ex))/(2*cr)
            ck = 1 - 2*(d*acb(V[k][0]-cx, V[k][1]-cy)).real
            dc = d.conjugate()
            row.append([ser_c(ck*B0[n] + d*B1[n] + dc*B2[n]) for n in range(p+1)])
        out.append(row)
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

def _disk_pair(a, b):
    Kg = _G['Kg']
    sc = arb(1)/arb(1 << Kg)
    cxa, cya, Ra_i = _G['cenf'][a]; cxb, cyb, Rb_i = _G['cenf'][b]
    ca = acb(arb(cxa)*sc, arb(cya)*sc); cb = acb(arb(cxb)*sc, arb(cyb)*sc)
    return ca, cb, arb(Ra_i)*sc, arb(Rb_i)*sc, sc

def _ddtab_job(job):
    """kappa0-independent moment tables (about a, actual units) of D_a∩D_b and of (lossy mesh triangle)∩D_a∩D_b"""
    a, b = job
    ctx.prec = PREC
    p = _G['p']
    ca, cb, Ra, Rb, sc = _disk_pair(a, b)
    disks = [(ca, Ra)] if a == b else [(ca, Ra), (cb, Rb)]
    I = J = p + 2
    mu = region_moments(None, disks, ca, I, J)
    lens = [[ser_c(mu[i][j]) for j in range(J+1)] for i in range(I+1)]
    Pc, lt, em = _G['Pcg'], _G['lossy_tri'], _G['lossy_em']
    out = []; outB = []
    if len(lt):
        ina, ca_ = classify(Pc, lt, em, *_G['cenf'][a]); inb, cb_ = classify(Pc, lt, em, *_G['cenf'][b])
        for k in np.where((ina | ca_) & (inb | cb_))[0]:
            poly = [acb(arb(int(Pc[v, 0]))*sc, arb(int(Pc[v, 1]))*sc) for v in lt[k]]
            mt = region_moments(poly, disks, ca, I, J)
            out.append((int(k), [[ser_c(mt[i][j]) for j in range(J+1)] for i in range(I+1)]))
            if _G.get('mw'):                                             # matrix weight: moments u^i conj(u)^j, i <= 2p+2, j <= 2
                mb = region_moments(poly, disks, ca, 2*p+2, 2)
                outB.append((int(k), [[ser_c(mb[i][j]) for j in range(3)] for i in range(2*p+3)]))
    if _G.get('mw'): return a, b, lens, out, outB
    return a, b, lens, out

def _ddblk_job(job):
    """representer-representer block for the centre pair (a,b), a<=b (monomial representers psi*u^n, actual units) for the current weights"""
    a, b = job
    ctx.prec = PREC
    p = _G['p']
    ca, cb, Ra, Rb, sc = _disk_pair(a, b)
    lens, lossy = pickle.loads(_G['ddtab'][(a, b)])
    I = J = p + 2
    inv_k0 = _G['inv_k0']
    M = [[deser_c(lens[i][j])*inv_k0 for j in range(J+1)] for i in range(I+1)]
    for k, tab in lossy:
        wt = _G['lossy_wt'][k]
        for i in range(I+1):
            for j in range(J+1): M[i][j] += wt*deser_c(tab[i][j])
    blk = dd_block(M, ca - cb, Ra, Rb, p)
    uv = [ser_c(M[n][0] - M[n+1][1]/(Ra*Ra)) for n in range(p+1)] if a == b else None
    return a, b, [[ser_c(blk[m][n]) for n in range(p+1)] for m in range(p+1)], uv

def dd_block_b(M, d, Ra, Rb, p):
    """matrix weight:  B[m][n] = ∫ om psi_a u^m psi_b (u+d)^n 1_{D_a∩D_b} dA  (NO conjugate) from the om-weighted moment table
       M[i][j] = ∫ om 1_{D_a∩D_b} u^i conj(u)^j dA, i <= 2p+2, j <= 2   (u=z-a, d=a-b, psi_a=1-|u|^2/Ra^2, psi_b=1-|u+d|^2/Rb^2)"""
    Ra2 = Ra*Ra; Rb2 = Rb*Rb
    dbar = _conj(d)
    dzero = bool(d == 0)
    dpow = [acb(1)]
    for k in range(p+2): dpow.append(dpow[-1]*d)
    out = [[None]*(p+1) for _ in range(p+1)]
    for n in range(p+1):
        P0 = [acb(0) for _ in range(n+2)]; P1 = [acb(0) for _ in range(n+2)]          # psi_b (u+d)^n = sum_i P0[i] u^i + P1[i] u^i conj(u)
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
                s += P0[i]*(M[m+i][0] - M[m+i+1][1]/Ra2)
                s += P1[i]*(M[m+i][1] - M[m+i+1][2]/Ra2)
            out[m][n] = s
    return out

def _ddblk_mw_job(job):
    """matrix weight: blocks  ∫ al conj(D_a) D_b  (as _ddblk_job, weight al) and  ∫ om D_a D_b  (lossy triangles only), monomial representers"""
    a, b = job
    ctx.prec = PREC
    p = _G['p']
    ca, cb, Ra, Rb, sc = _disk_pair(a, b)
    lens, lossy, lossyB = pickle.loads(_G['ddtab'][(a, b)])
    I = J = p + 2
    inv_k0 = _G['inv_k0']
    M = [[deser_c(lens[i][j])*inv_k0 for j in range(J+1)] for i in range(I+1)]
    for k, tab in lossy:
        wt = _G['lossy_wt'][k]
        for i in range(I+1):
            for j in range(J+1): M[i][j] += wt*deser_c(tab[i][j])
    blk = dd_block(M, ca - cb, Ra, Rb, p)
    uv = [ser_c(M[n][0] - M[n+1][1]/(Ra*Ra)) for n in range(p+1)] if a == b else None
    MB = [[acb(0) for j in range(3)] for i in range(2*p+3)]
    for k, tab in lossyB:
        om = _G['lossy_om'][k]
        for i in range(2*p+3):
            for j in range(3): MB[i][j] += om*deser_c(tab[i][j])
    blkB = dd_block_b(MB, ca - cb, Ra, Rb, p)
    uvB = [ser_c(MB[n][0] - MB[n+1][1]/(Ra*Ra)) for n in range(p+1)] if a == b else None
    return (a, b, [[ser_c(blk[m][n]) for n in range(p+1)] for m in range(p+1)], uv,
            [[ser_c(blkB[m][n]) for n in range(p+1)] for m in range(p+1)], uvB)

def _ghat_rows(tidx):
    """exact int64  ghat[tau,k,alpha] = (2 cross g 2^sx) * d chi_alpha/dz at vertex k of the fine triangle tau, for P2 correctors:
         ghat_k = sum_i (4 delta_ik - 1) op(E_i) X[v_i] + 4 ( op(E_j) X[m_l] + op(E_l) X[m_j] ),  (k,j,l) cyclic,  op(E) X = -i conj(E) X
       (E_i = edge opposite to vertex i, m_i = midpoint of that edge; from phi_i = lambda_i(2 lambda_i - 1), phi_ij = 4 lambda_i lambda_j)."""
    Pg, n6, Xr, Xi = _G['Pg'], _G['n6'], _G['Xr'], _G['Xi']
    T = n6[tidx]; m = len(tidx); N = Xr.shape[1]
    Gr = np.zeros((m, 3, N), dtype=np.int64); Gi = np.zeros((m, 3, N), dtype=np.int64)
    E = [Pg[T[:, (i+2) % 3]] - Pg[T[:, (i+1) % 3]] for i in range(3)]
    def op(i, node):                                   # -i conj(E_i) * X[node]  ->  (re, im)
        Ex = E[i][:, 0][:, None]; Ey = E[i][:, 1][:, None]
        xr = Xr[node]; xi = Xi[node]
        return Ex*xi - Ey*xr, -(Ex*xr + Ey*xi)
    vert = [op(i, T[:, i]) for i in range(3)]
    for k in range(3):
        j = (k+1) % 3; l = (k+2) % 3
        for i in range(3):
            cf = 3 if i == k else -1
            Gr[:, k] += cf*vert[i][0]; Gi[:, k] += cf*vert[i][1]
        a_r, a_i = op(j, T[:, 3+l]); b_r, b_i = op(l, T[:, 3+j])
        Gr[:, k] += 4*(a_r + b_r); Gi[:, k] += 4*(a_i + b_i)
    return Gr, Gi

def _gcc_job(job):
    """exact integers  sum_tau V_tau [ sum_k conj(ghat_k^a) ghat_k^b + conj(shat^a) shat^b ],  shat = ghat_0+ghat_1+ghat_2
       ( ∫_tau conj(g) g' = |tau|/12 [ sum_k conj(g_k) g'_k + conj(s) s' ]  for linear g, g' with vertex values g_k, g'_k )"""
    i0, i1 = job
    N = _G['Xr'].shape[1]
    Gr, Gi = _ghat_rows(np.arange(i0, i1))
    Gr = np.concatenate([Gr, Gr.sum(axis=1, keepdims=True)], axis=1).reshape(-1, N)
    Gi = np.concatenate([Gi, Gi.sum(axis=1, keepdims=True)], axis=1).reshape(-1, N)
    V = np.repeat(_G['Vw'][i0:i1], 4)
    n = Gr.shape[0]
    A = fmpz_mat(n, N, Gr.ravel().tolist()); Bm = fmpz_mat(n, N, Gi.ravel().tolist())
    VA = fmpz_mat(n, N, (Gr.astype(object)*V[:, None]).ravel().tolist())
    VB = fmpz_mat(n, N, (Gi.astype(object)*V[:, None]).ravel().tolist())
    At = A.transpose(); Bt = Bm.transpose()
    re = At*VA + Bt*VB
    im = At*VB - Bt*VA
    return [int(x) for x in re.entries()], [int(x) for x in im.entries()]

def _cross_job(b):
    """Chat[alpha,(b,n)] = sum_tau sum_k conj(ghat_k[tau,alpha]) * Ig_k[tau,(b,n)]/cross_tau * (kappa0/c_tau) * Rp2*PI5(n)
       inside triangles: Ig_k/cross = J1[k][n]/(Rp2*PI5(n)) exactly (integers); rim triangles: ball enclosures from _cut_job.
       Also checks the tiling identities  sum_tau sum_k Ig_k[n] = ∫_D psi U^n  and  sum_tau sum_k U_k Ig_k[n] = ∫_D psi U^(n+1)."""
    ctx.prec = PREC
    Pg, n6, p = _G['Pg'], _G['n6'], _G['p']
    cx, cy, Rp = _G['cenf'][b]
    N = _G['Xr'].shape[1]
    ins = _G['inside_idx'][b]
    cut_idx, cut_val = _G['cut'][b]; cut_val = pickle.loads(cut_val)
    ratio = _G['k0_over_c']; par = _G['par']; crossg = _G['crossg']
    Rp2 = Rp*Rp
    Ur = [(Pg[n6[ins, k], 0] - cx).astype(object) for k in range(3)]
    Ui = [(Pg[n6[ins, k], 1] - cy).astype(object) for k in range(3)]
    Jr, Ji = Jhat1(Ur, Ui, Rp2, p)
    cro = crossg[ins].astype(object)
    tile_ok = True
    piR = arb.pi()*Rp2/2
    for n in range(p+1):
        t0r = 0; t0i = 0; t1r = 0; t1i = 0
        for k in range(3):
            t0r += int((cro*Jr[k][n]).sum()); t0i += int((cro*Ji[k][n]).sum())
            t1r += int((cro*(Ur[k]*Jr[k][n] - Ui[k]*Ji[k][n])).sum()); t1i += int((cro*(Ur[k]*Ji[k][n] + Ui[k]*Jr[k][n])).sum())
        den = arb(Rp2)*PI5(n)
        tot0 = acb(arb(t0r), arb(t0i))/den; tot1 = acb(arb(t1r), arb(t1i))/den
        for q, t in enumerate(cut_idx):
            for k in range(3):
                v = deser_c(cut_val[q][k][n])
                tot0 += v; tot1 += v*acb(int(Pg[n6[t, k], 0]) - cx, int(Pg[n6[t, k], 1]) - cy)
        e0 = acb(piR) if n == 0 else acb(0)
        tile_ok = tile_ok and bool(tot0.overlaps(e0)) and bool((tot0 - e0).abs_upper() < arb(Rp)**(n+2)*arb(2)**(-150))
        tile_ok = tile_ok and bool(tot1.overlaps(acb(0))) and bool(tot1.abs_upper() < arb(Rp)**(n+3)*arb(2)**(-150))
    # rows: (triangle, k), triangle in ins + cut_idx
    rows = list(ins) + list(cut_idx)
    nr = len(rows)
    Er = []; Ei = []
    for q, t in enumerate(ins):
        f = ratio.get(int(par[t]))
        for k in range(3):
            for n in range(p+1):
                if f is None: Er.append(int(Jr[k][n][q])); Ei.append(int(Ji[k][n][q]))
                else: Er.append(arb(int(Jr[k][n][q]))*f); Ei.append(arb(int(Ji[k][n][q]))*f)
    for q, t in enumerate(cut_idx):
        f = arb(Rp2)/arb(int(crossg[t]))
        if int(par[t]) in ratio: f = f*ratio[int(par[t])]
        for k in range(3):
            for n in range(p+1):
                v = deser_c(cut_val[q][k][n])*(f*PI5(n))
                Er.append(v.real); Ei.append(v.imag)
    Cr = arb_mat(N, p+1); Ci = arb_mat(N, p+1)
    CH = 1000
    w = 3*(p+1)
    for r0 in range(0, nr, CH):
        r1 = min(nr, r0 + CH); m = 3*(r1 - r0)
        Em_r = arb_mat(m, p+1, Er[r0*w:r1*w]); Em_i = arb_mat(m, p+1, Ei[r0*w:r1*w])
        Gr, Gi = _ghat_rows(np.array(rows[r0:r1]))
        At = arb_mat(fmpz_mat(m, N, Gr.reshape(m, N).ravel().tolist())).transpose()
        Bt = arb_mat(fmpz_mat(m, N, Gi.reshape(m, N).ravel().tolist())).transpose()
        Cr = Cr + At*Em_r + Bt*Em_i                            # conj(g) * E = (Gr - i Gi)(Er + i Ei)
        Ci = Ci + At*Em_i - Bt*Em_r
    return b, [[(ser(Cr[al, n]), ser(Ci[al, n])) for n in range(p+1)] for al in range(N)], tile_ok

def _gcc_mw_job(job):
    """matrix weight, exact integers: upper triangle of the real symmetric matrix
         sum_tau sum_rows [ (A+Or) gr gr' + (A-Or) gi gi' - Oi (gr gi' + gi gr') ]     (rows: k = 0,1,2 and the sum shat; ghat = gr + i gi)
       = sum_tau sum_rows ghat^T (A I + W_O) ghat'  as real 2-vectors, with integer weights A_tau, O_tau = Or + i Oi (A I + W_O >= scaled C^-1)."""
    i0, i1, CH = job
    NC = _G['Xr'].shape[1]
    acc = fmpz_mat(NC, NC)
    for j0 in range(i0, i1, CH):
        j1 = min(i1, j0 + CH)
        Gr, Gi = _ghat_rows(np.arange(j0, j1))
        Gr = np.concatenate([Gr, Gr.sum(axis=1, keepdims=True)], axis=1).reshape(-1, NC)
        Gi = np.concatenate([Gi, Gi.sum(axis=1, keepdims=True)], axis=1).reshape(-1, NC)
        V1 = np.repeat(_G['Vw1'][j0:j1], 4); V2 = np.repeat(_G['Vw2'][j0:j1], 4); V3 = np.repeat(_G['Vw3'][j0:j1], 4)
        n = Gr.shape[0]
        Go = Gr.astype(object); Ho = Gi.astype(object)
        At = fmpz_mat(n, NC, Gr.ravel().tolist()).transpose(); Bt = fmpz_mat(n, NC, Gi.ravel().tolist()).transpose()
        X1 = fmpz_mat(n, NC, (Go*V1[:, None] - Ho*V3[:, None]).ravel().tolist())          # (A+Or) gr - Oi gi
        X2 = fmpz_mat(n, NC, (Ho*V2[:, None] - Go*V3[:, None]).ravel().tolist())          # (A-Or) gi - Oi gr
        acc = acc + At*X1 + Bt*X2
        del Go, Ho, X1, X2, At, Bt
    ent = acc.entries()
    return [int(ent[r*NC + c_]) for r in range(NC) for c_ in range(r, NC)]

def _cross_mw_job(b):
    """matrix weight:  Chat[j,(b,n)] = sum_tau sum_k [ conj(ghat_k) fh_tau + ghat_k fb_tau ] * Ig_k[tau,(b,n)]/cross_tau * Rp2*PI5(n),
       fh = kappa0*al_tau (= 1 off the lossy triangles), fb = kappa0*om_tau (= 0 off the lossy triangles).  Otherwise as _cross_job
       (exact integers inside the disk, balls on rim triangles, tiling identities)."""
    ctx.prec = PREC
    Pg, n6, p = _G['Pg'], _G['n6'], _G['p']
    cx, cy, Rp = _G['cenf'][b]
    NC = _G['Xr'].shape[1]
    ins = _G['inside_idx'][b]
    cut_idx, cut_val = _G['cut'][b]; cut_val = pickle.loads(cut_val)
    fhd = _G['mw_fh']; fbd = _G['mw_fb']; par = _G['par']; crossg = _G['crossg']
    Rp2 = Rp*Rp
    Ur = [(Pg[n6[ins, k], 0] - cx).astype(object) for k in range(3)]
    Ui = [(Pg[n6[ins, k], 1] - cy).astype(object) for k in range(3)]
    Jr, Ji = Jhat1(Ur, Ui, Rp2, p)
    cro = crossg[ins].astype(object)
    tile_ok = True
    piR = arb.pi()*Rp2/2
    for n in range(p+1):
        t0r = 0; t0i = 0; t1r = 0; t1i = 0
        for k in range(3):
            t0r += int((cro*Jr[k][n]).sum()); t0i += int((cro*Ji[k][n]).sum())
            t1r += int((cro*(Ur[k]*Jr[k][n] - Ui[k]*Ji[k][n])).sum()); t1i += int((cro*(Ur[k]*Ji[k][n] + Ui[k]*Jr[k][n])).sum())
        den = arb(Rp2)*PI5(n)
        tot0 = acb(arb(t0r), arb(t0i))/den; tot1 = acb(arb(t1r), arb(t1i))/den
        for q, t in enumerate(cut_idx):
            for k in range(3):
                v = deser_c(cut_val[q][k][n])
                tot0 += v; tot1 += v*acb(int(Pg[n6[t, k], 0]) - cx, int(Pg[n6[t, k], 1]) - cy)
        e0 = acb(piR) if n == 0 else acb(0)
        tile_ok = tile_ok and bool(tot0.overlaps(e0)) and bool((tot0 - e0).abs_upper() < arb(Rp)**(n+2)*arb(2)**(-150))
        tile_ok = tile_ok and bool(tot1.overlaps(acb(0))) and bool(tot1.abs_upper() < arb(Rp)**(n+3)*arb(2)**(-150))
    rows = list(ins) + list(cut_idx)
    nr = len(rows)
    Er = []; Ei = []; Fr = []; Fi = []; lossrow = []
    for q, t in enumerate(ins):
        pt = int(par[t]); fh = fhd.get(pt); lossrow.append(fh is not None)
        for k in range(3):
            for n in range(p+1):
                if fh is None:
                    Er.append(int(Jr[k][n][q])); Ei.append(int(Ji[k][n][q])); Fr.append(0); Fi.append(0)
                else:
                    Er.append(arb(int(Jr[k][n][q]))*fh); Ei.append(arb(int(Ji[k][n][q]))*fh)
                    v = acb(int(Jr[k][n][q]), int(Ji[k][n][q]))*fbd[pt]; Fr.append(v.real); Fi.append(v.imag)
    for q, t in enumerate(cut_idx):
        pt = int(par[t]); fh = fhd.get(pt); lossrow.append(fh is not None)
        f = arb(Rp2)/arb(int(crossg[t]))
        for k in range(3):
            for n in range(p+1):
                v = deser_c(cut_val[q][k][n])*(f*PI5(n))
                if fh is None:
                    Er.append(v.real); Ei.append(v.imag); Fr.append(0); Fi.append(0)
                else:
                    vh = v*fh; vb = v*fbd[pt]
                    Er.append(vh.real); Ei.append(vh.imag); Fr.append(vb.real); Fi.append(vb.imag)
    Cr = arb_mat(NC, p+1); Ci = arb_mat(NC, p+1)
    CH = 1000
    w = 3*(p+1)
    for r0 in range(0, nr, CH):
        r1 = min(nr, r0 + CH); m = 3*(r1 - r0)
        Em_r = arb_mat(m, p+1, Er[r0*w:r1*w]); Em_i = arb_mat(m, p+1, Ei[r0*w:r1*w])
        Gr, Gi = _ghat_rows(np.array(rows[r0:r1]))
        At = arb_mat(fmpz_mat(m, NC, Gr.reshape(m, NC).ravel().tolist())).transpose()
        Bt = arb_mat(fmpz_mat(m, NC, Gi.reshape(m, NC).ravel().tolist())).transpose()
        Cr = Cr + At*Em_r + Bt*Em_i                            # conj(g) * Eh = (Gr - i Gi)(Er + i Ei)
        Ci = Ci + At*Em_i - Bt*Em_r
        if any(lossrow[r0:r1]):
            Fm_r = arb_mat(m, p+1, Fr[r0*w:r1*w]); Fm_i = arb_mat(m, p+1, Fi[r0*w:r1*w])
            Cr = Cr + At*Fm_r - Bt*Fm_i                        # g * Eb = (Gr + i Gi)(Fr + i Fi)
            Ci = Ci + At*Fm_i + Bt*Fm_r
    return b, [[(ser(Cr[al, n]), ser(Ci[al, n])) for n in range(p+1)] for al in range(NC)], tile_ok

def _cell_job(i):
    """moments of an active cell about its Taylor centre (actual units): mu[i][j], i<=2p, j<=p"""
    ctx.prec = PREC
    p = _G['p']
    sc = arb(1)/arb(1 << _G['Kc']); scK = arb(1)/arb(1 << _G['K'])
    a = _G['assign'][i]
    poly = [acb(arb(x)*sc, arb(y)*sc) for (x, y) in _G['cellv'][i]]
    z0 = acb(arb(_G['cen'][a][0])*scK, arb(_G['cen'][a][1])*scK)
    mu = region_moments(poly, [], z0, 2*p, p)
    return i, [[ser_c(mu[m][j]) for j in range(p+1)] for m in range(2*p+1)]

def pmap(fn, jobs, procs, each=None):
    """map fn over jobs in forked worker processes; if `each` is given, results are consumed one by one (low memory).
    gc.freeze() keeps the garbage collector of the workers from touching (and thereby copying) the parent's objects."""
    if procs <= 1 or len(jobs) <= 1:
        out = []
        for j in jobs:
            r = fn(j)
            if each is None: out.append(r)
            else: each(r)
        return out
    import multiprocessing as mp
    gc.collect(); gc.freeze()
    try:
        with mp.get_context('fork').Pool(min(procs, len(jobs))) as pool:
            if each is None: return pool.map(fn, jobs, chunksize=1)
            for r in pool.imap_unordered(fn, jobs, chunksize=1): each(r)
            return []
    finally:
        gc.unfreeze()

# =====================================================================================================================
# 5.  Floating-point ORACLE (not on the proof path)
# =====================================================================================================================
def float_I1(Gm):
    """float sparse matrix I1[(tau,k),(b,n)] = ∫_{tau∩D_b} lambda_k D_{b,n}  for the unscaled representers (s=1)"""
    import scipy.sparse as sp
    Pg, n6, crossg, p, cenf, r_g = Gm['Pg'], Gm['n6'], Gm['crossg'], Gm['p'], Gm['cenf'], Gm['r_g']
    nt = len(n6); nc = len(cenf); nb = p+1
    crf = crossg.astype(np.float64)
    rows, cols, vals = [], [], []
    for b in range(nc):
        cx, cy, Rp = cenf[b]
        ins = Gm['inside_idx'][b]
        Ur = [(Pg[n6[ins, k], 0] - cx)/float(Rp) for k in range(3)]; Ui = [(Pg[n6[ins, k], 1] - cy)/float(Rp) for k in range(3)]
        Jr, Ji = Jhat1(Ur, Ui, 1.0, p)
        cidx, cval = Gm['cut'][b]; cval = pickle.loads(cval)
        for n in range(nb):
            fac = (n+1)*(n+2)*(r_g[b]/float(Rp))**n/(math.pi*float(Rp)**2)
            for k in range(3):
                rows.append(3*ins + k); cols.append(np.full(len(ins), b*nb+n)); vals.append(fac*crf[ins]*(Jr[k][n] + 1j*Ji[k][n])/PI5(n))
                if len(cidx):
                    cv = np.array([cfloat(deser_c(cval[q][k][n])) for q in range(len(cidx))])
                    rows.append(3*np.array(cidx) + k); cols.append(np.full(len(cidx), b*nb+n)); vals.append(fac*cv/float(Rp)**n)
    return sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(3*nt, nc*nb))

def float_fe(Gm):
    """float P2 operators that do not depend on kappa0: Gop[(tau,k), node] = d(phi_node)/dz at vertex k of tau"""
    import scipy.sparse as sp
    Pg, n6, crossg, Kg = Gm['Pg'], Gm['n6'], Gm['crossg'], Gm['Kg']
    g = 2.0**(-Kg); nt = len(n6); nn = len(Pg)
    crf = crossg.astype(np.float64)
    E = [Pg[n6[:, (i+2) % 3]] - Pg[n6[:, (i+1) % 3]] for i in range(3)]
    d = [(-E[i][:, 1] - 1j*E[i][:, 0])/(2*crf*g) for i in range(3)]          # d(lambda_i)/dz = -i conj(E_i)/(2 cross g)
    rows, cols, vals = [], [], []
    tt = np.arange(nt)
    for k in range(3):
        j = (k+1) % 3; l = (k+2) % 3
        for i in range(3):
            rows.append(3*tt+k); cols.append(n6[:, i]); vals.append((3.0 if i == k else -1.0)*d[i])
        rows.append(3*tt+k); cols.append(n6[:, 3+l]); vals.append(4*d[j])
        rows.append(3*tt+k); cols.append(n6[:, 3+j]); vals.append(4*d[l])
    Gop = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(3*nt, nn))
    area = crf*g*g/2
    return Gop, area

def oracle_p2(Gm, cTf, I1, Gop, area, DDf, nb_bits=30):
    """P2 finite element correctors (float), constant, float Gram matrix, fixed-point rounding"""
    import scipy.sparse as sp, scipy.sparse.linalg as spla
    par, onb = Gm['par'], Gm['onb_g']
    nt = len(par); nn = len(onb); N = I1.shape[1]
    cf = cTf[par]
    rr = np.repeat(np.arange(nt), 9); ii = np.tile(np.repeat(np.arange(3), 3), nt); jj = np.tile(np.tile(np.arange(3), 3), nt)
    vv = np.repeat(area/(12*cf), 9)*np.tile(np.array([2, 1, 1, 1, 2, 1, 1, 1, 2.0]), nt)
    Wb = sp.csr_matrix((vv, (3*rr+ii, 3*rr+jj)), shape=(3*nt, 3*nt))
    intr = np.where(~onb)[0]
    Gi_ = Gop[:, intr].tocsc()
    GH = Gi_.conj().T.tocsr()
    Amat = (GH @ Wb @ Gi_).tocsc()
    crow = np.repeat(1/cf, 3)
    Bm = (GH @ (sp.diags(crow) @ I1)).toarray()
    lu = spla.splu(Amat)
    X = lu.solve(Bm)
    b1 = np.asarray(GH @ np.repeat(area/(3*cf), 3)).ravel(); x1 = lu.solve(b1)
    g1 = np.asarray(I1.T @ crow).ravel(); g11 = (area/cf).sum()
    gam = (g1 - b1.conj() @ X)/(g11 - np.vdot(b1, x1).real)
    X -= np.outer(x1, gam)
    Rm = DDf - Bm.conj().T @ X - np.outer(g1.conj(), gam)
    del Bm
    dg = np.abs(np.diag(Rm).real)
    e_sc = (-np.round(0.5*np.log2(dg))).astype(int)
    mx = np.maximum(np.abs(X.real).max(axis=0), np.abs(X.imag).max(axis=0)); mx = np.where(mx > 0, mx, 1.0)
    q = nb_bits - np.ceil(np.log2(mx)).astype(int)
    Xr = np.zeros((nn, N), dtype=np.int64); Xi = np.zeros((nn, N), dtype=np.int64)
    sc = 2.0**q
    Xr[intr] = np.rint(X.real*sc[None, :]).astype(np.int64); Xi[intr] = np.rint(X.imag*sc[None, :]).astype(np.int64)
    return Xr, Xi, (q - e_sc), e_sc, Rm

def float_lambda(Rm, S0f, H0f, e_sc, nb, etas):
    """float prediction of  sup Q  (oracle / scan mode only)"""
    import scipy.linalg as sl
    s = 2.0**np.asarray(e_sc, dtype=float)
    Rs = Rm*s[:, None]*s[None, :]; Rs = (Rs + Rs.conj().T)/2
    d, U = np.linalg.eigh(Rs)
    F = U*np.sqrt(np.clip(d, 0, None))[None, :]
    sb = s.reshape(-1, nb)
    Sb = sl.block_diag(*[S0f[a]/(sb[a][:, None]*sb[a][None, :]) for a in range(len(S0f))])
    Hb = sl.block_diag(*[H0f[a]/(sb[a][:, None]*sb[a][None, :]) for a in range(len(H0f))])
    A = F.T @ Sb @ F; Hh = F.conj().T @ Hb @ F
    out = {}
    for eta in etas:
        M = np.block([[A.real + eta*Hh.real, -A.imag - eta*Hh.imag], [-A.imag + eta*Hh.imag, -A.real + eta*Hh.real]])
        out[eta] = float(np.linalg.eigvalsh((M + M.T)/2)[-1])
    return out, float(d.min()), float(d.max())

def oracle_p2_mw(Gm, alf, omf, I1, Gop, area, DDR, nb_bits=30):
    """matrix weight (float oracle): real-linear P2 correctors for the 2N real functionals  j = s*N + al  (s = 0: Re l_al, s = 1: Im l_al),
    K_j = c_s D_al - d(chi_j)/dz - gamma_j  minimising  ∫ K_j^T C^-1 K_j,  u^T C^-1 v = al Re(conj(u) v) + Re(om u v)."""
    import scipy.sparse as sp, scipy.sparse.linalg as spla
    par, onb = Gm['par'], Gm['onb_g']
    nt = len(par); nn = len(onb); N = I1.shape[1]
    al = alf[par]; om = omf[par]
    rr = np.repeat(np.arange(nt), 9); ii = np.tile(np.repeat(np.arange(3), 3), nt); jj = np.tile(np.tile(np.arange(3), 3), nt)
    base = np.repeat(area/12, 9)*np.tile(np.array([2, 1, 1, 1, 2, 1, 1, 1, 2.0]), nt)
    def Wd(x): return sp.csr_matrix((base*np.repeat(x, 9), (3*rr+ii, 3*rr+jj)), shape=(3*nt, 3*nt))
    intr = np.where(~onb)[0]; n = len(intr)
    Gc = Gop[:, intr].tocsc()
    Gre = Gc.real.tocsc(); Gim = Gc.imag.tocsc()
    T = sp.bmat([[Gre, -Gim], [Gim, Gre]]).tocsc()
    Wre = sp.bmat([[Wd(al + om.real), -Wd(om.imag)], [-Wd(om.imag), Wd(al - om.real)]]).tocsr()
    Amat = (T.T @ Wre @ T).tocsc()
    GH = Gc.conj().T.tocsr()
    a3 = np.repeat(al, 3); o3 = np.repeat(om, 3)
    Zh = sp.diags(a3) @ I1; Zb = (sp.diags(o3) @ I1).conj()
    Bc = np.concatenate([(GH @ (Zh + Zb)).toarray(), (GH @ (1j*Zh - 1j*Zb)).toarray()], axis=1)
    Breal = np.concatenate([Bc.real, Bc.imag], axis=0)
    del Bc
    z1 = np.repeat(area/3*(al + om.conj()), 3); z2 = np.repeat(area/3*(1j*al - 1j*om.conj()), 3)
    b1c = np.stack([np.asarray(GH @ z1).ravel(), np.asarray(GH @ z2).ravel()], axis=1)
    b1 = np.concatenate([b1c.real, b1c.imag], axis=0)
    uh = np.asarray(I1.T @ a3).ravel(); ub = np.asarray(I1.T @ o3).ravel()
    U0 = np.concatenate([uh + ub.conj(), 1j*uh - 1j*ub.conj()])
    g1 = np.stack([U0.real, U0.imag])
    G11 = np.array([[(area*(al + om.real)).sum(), -(area*om.imag).sum()], [-(area*om.imag).sum(), (area*(al - om.real)).sum()]])
    lu = spla.splu(Amat)
    X = lu.solve(Breal); x1 = lu.solve(b1)
    Gam = np.linalg.solve(G11 - b1.T @ x1, g1 - b1.T @ X)
    X -= x1 @ Gam
    Rm = DDR - Breal.T @ X - g1.T @ Gam
    del Breal
    dg = np.abs(np.diag(Rm)); dg = np.maximum(dg[:N], dg[N:])
    e_sc = (-np.round(0.5*np.log2(dg))).astype(int)
    Xc = X[:n] + 1j*X[n:]
    del X
    mx = np.maximum(np.abs(Xc.real).max(axis=0), np.abs(Xc.imag).max(axis=0)); mx = np.where(mx > 0, mx, 1.0)
    q = nb_bits - np.ceil(np.log2(mx)).astype(int)
    Xr = np.zeros((nn, 2*N), dtype=np.int64); Xi = np.zeros((nn, 2*N), dtype=np.int64)
    sc = 2.0**q
    Xr[intr] = np.rint(Xc.real*sc[None, :]).astype(np.int64); Xi[intr] = np.rint(Xc.imag*sc[None, :]).astype(np.int64)
    return Xr, Xi, (q - np.concatenate([e_sc, e_sc])), e_sc, Rm

def float_lambda_mw(Rm, S0f, H0f, e_sc, nb, etas):
    """matrix weight: float prediction of  sup Q  (oracle / scan mode only); real functionals ordered (Re l; Im l)"""
    import scipy.linalg as sl
    s = 2.0**np.asarray(e_sc, dtype=float); s2 = np.concatenate([s, s])
    Rs = Rm*s2[:, None]*s2[None, :]; Rs = (Rs + Rs.T)/2
    d, U = np.linalg.eigh(Rs)
    F = U*np.sqrt(np.clip(d, 0, None))[None, :]
    sb = s.reshape(-1, nb)
    Sb = sl.block_diag(*[S0f[a]/(sb[a][:, None]*sb[a][None, :]) for a in range(len(S0f))])
    Hb = sl.block_diag(*[H0f[a]/(sb[a][:, None]*sb[a][None, :]) for a in range(len(H0f))])
    MS = np.block([[Sb.real, -Sb.imag], [-Sb.imag, -Sb.real]]); MH = np.block([[Hb.real, -Hb.imag], [Hb.imag, Hb.real]])
    A = F.T @ MS @ F; Hh = F.T @ MH @ F
    out = {}
    for eta in etas:
        M = A + eta*Hh
        out[eta] = float(np.linalg.eigvalsh((M + M.T)/2)[-1])
    return out, float(d.min()), float(d.max())

# =====================================================================================================================
# 6.  kappa0-independent geometry stage
# =====================================================================================================================
def geometry(D, args):
    A_ = stageA(D)
    K, p, nc = A_['K'], A_['p'], A_['nc']
    nref = int(D['nref']) if args.nref is None else args.nref
    Kg = K + nref + 1; f = 1 << (nref + 1); nb = p + 1; N = nc*nb
    log('[A] boundary: %d simple closed polygon(s) (1 outer, %d hole(s)), %d sides, verified simple and disjoint; mesh: %d vertices, %d triangles tile the closure of Omega exactly (area*2^(2K+1) = %d)'
        % (A_['ncomp'], A_['ncomp']-1, A_['nsides'], len(A_['P']), len(A_['tri']), A_['area2']))
    log('[A] multiplier: w_T = 0 exactly on %d triangles; lossy passive: %d; active: %d (split into %d cells, max refinement level %d)'
        % (sum(A_['zero']), len(A_['lossy']), len(A_['act']), A_['ncell'], A_['Lmax']))
    log('[A] max |w_T| over lossy passive triangles <= %.12f ;  max |w_T| over active <= %.6f'
        % (float(A_['max_lossy']), float(max(A_['wbar'][t] for t in A_['act']))))
    log('[A] Taylor centres: %d (each disk D(a,R_a) verified inside the polygon), degree p = %d, functionals N = %d, theta_max = %.6f'
        % (nc, p, N, math.sqrt(float(A_['th2max']))))
    Pc = np.array(A_['P'], dtype=np.int64); tric = np.array(A_['tri'], dtype=np.int64)
    Pf, tf, par = fine_mesh(Pc, tric, nref)
    Pg, n6, onb_g = p2_nodes(Pf, tf)
    require(int(np.abs(Pg).max()) <= (1 << 28), 'coordinate range (int64 safety)')
    crossg = tri_cross(Pg, n6[:, :3])
    require(bool((crossg > 0).all()) and bool((crossg == 4*np.array(A_['cross'], dtype=np.int64)[par]).all()), 'fine mesh orientation/areas')
    emaxg = edge_len_ub(Pg, n6[:, :3])
    cenf = [(A_['cen'][a][0]*f, A_['cen'][a][1]*f, A_['Rrep'][a]*f) for a in range(nc)]
    r_g = [A_['r_int'][a]*f for a in range(nc)]
    log('[B] corrector space: continuous P2 on %d fine triangles (nref = %d), %d nodes (%d interior); grid 2^-%d'
        % (len(n6), nref, len(Pg), int((~onb_g).sum()), Kg))
    _G.clear()
    _G.update(Pg=Pg, n6=n6, crossg=crossg, par=par, p=p, Kg=Kg, K=K, cenf=cenf)
    # ---- rim-triangle integrals
    t0 = time.time()
    inside_idx = []; jobs = []
    for b in range(nc):
        ins, cand = classify(Pg, n6[:, :3], emaxg, *cenf[b])
        inside_idx.append(np.where(ins)[0])
        ci = np.where(cand)[0]
        for ch in np.array_split(ci, max(1, len(ci)//60)): jobs.append((b, [int(i) for i in ch]))
    res = pmap(_cut_job, jobs, args.procs)
    cut = [([], []) for _ in range(nc)]
    for b, idxs, out in res:
        cut[b][0].extend(idxs); cut[b][1].extend(out)
    del res
    cut = [(np.array(ci, dtype=np.int64), pickle.dumps(cv, protocol=4)) for ci, cv in cut]     # compact storage (bytes)
    log('[B] representer integrals: %d (triangle,disk) pairs inside (exact integers), %d rim candidates (ball arithmetic)  [%.0f s]'
        % (sum(len(i) for i in inside_idx), sum(len(c_[0]) for c_ in cut), time.time()-t0))
    # ---- moment tables for the representer-representer part
    t0 = time.time()
    lossy = A_['lossy']
    Pcg = Pc*f; lossy_tri = tric[lossy] if len(lossy) else np.zeros((0, 3), dtype=np.int64)
    _G.update(Pcg=Pcg, lossy_tri=lossy_tri, lossy_em=edge_len_ub(Pcg, lossy_tri) if len(lossy) else np.zeros(0, dtype=np.int64))
    jobs = []
    for a in range(nc):
        for b in range(a, nc):
            dx = cenf[a][0]-cenf[b][0]; dyy = cenf[a][1]-cenf[b][1]
            if a != b and dx*dx + dyy*dyy >= (cenf[a][2]+cenf[b][2])**2: continue          # disks certified disjoint
            jobs.append((a, b))
    ddtab = {}; npieces = [0]
    _G['mw'] = (getattr(args, 'weight', 'scalar') == 'matrix')
    def _keep(r):
        a, b, lens, lt = r[:4]
        npieces[0] += len(lt); ddtab[(a, b)] = pickle.dumps((lens, lt) + tuple(r[4:]), protocol=4)   # compact storage (bytes)
    pmap(_ddtab_job, jobs, args.procs, each=_keep)
    log('[D1] moment tables: %d overlapping centre pairs, %d (lossy triangle, pair) pieces  [%.0f s]'
        % (len(jobs), npieces[0], time.time()-t0))
    # ---- cell forms (without the functional scalings and without eta)
    t0 = time.time()
    _G.update(Kc=K + A_['Lmax'], cellv=A_['cellv'], cen=A_['cen'], assign=A_['assign'])
    res = pmap(_cell_job, list(range(A_['ncell'])), args.procs)
    hK = arb(1)/arb(1 << K)
    S0 = [[[acb(0) for _ in range(nb)] for _ in range(nb)] for _ in range(nc)]
    H0 = [[[acb(0) for _ in range(nb)] for _ in range(nb)] for _ in range(nc)]
    for i, mus in res:
        t = A_['cpar'][i]; a = A_['assign'][i]
        wT = acb(q2arb(A_['w'][t][0]), q2arb(A_['w'][t][1])); wb = q2arb(A_['wbar'][t])
        mu = [[deser_c(mus[m][j]) for j in range(nb)] for m in range(2*p+1)]
        for m in range(nb):
            for n in range(nb):
                S0[a][m][n] += wT*mu[m+n][0]
                H0[a][m][n] += wb*mu[n][m]
    for a in range(nc):
        r = arb(A_['r_int'][a])*hK
        for m in range(nb):
            for n in range(nb):
                fct = r**(-(m+n)); S0[a][m][n] = S0[a][m][n]*fct; H0[a][m][n] = H0[a][m][n]*fct
    log('[E0] cell forms S, G for %d cells  [%.0f s]' % (A_['ncell'], time.time()-t0))
    hg = arb(1)/arb(1 << Kg); pi = arb.pi()
    kap = []
    for a in range(nc):
        r = arb(r_g[a])*hg; Rp = arb(cenf[a][2])*hg
        for n in range(nb): kap.append(r**n*((n+1)*(n+2))/(pi*Rp**(2*n+2)))
    Gm = dict(A=A_, K=K, p=p, nc=nc, nb=nb, N=N, nref=nref, Kg=Kg, Pg=Pg, n6=n6, onb_g=onb_g, crossg=crossg, par=par, emaxg=emaxg,
              cenf=cenf, r_g=r_g, inside_idx=inside_idx, cut=cut, ddtab=ddtab, S0=S0, H0=H0, kap=kap, hg=hg, pairs=jobs)
    _G.update(inside_idx=inside_idx, cut=cut, ddtab=ddtab)
    return Gm

# =====================================================================================================================
# 7.  kappa0-dependent stage: oracle, Gram enclosure, final test
# =====================================================================================================================
def stage_kappa0(Gm, kappa0, args):
    t_start = time.time()
    A_ = Gm['A']; K, p, nc, nb, N, Kg = Gm['K'], Gm['p'], Gm['nc'], Gm['nb'], Gm['N'], Gm['Kg']
    cenf, r_g, hg = Gm['cenf'], Gm['r_g'], Gm['hg']
    log('--- kappa0 = %s = %.10f' % (kappa0, float(kappa0)))
    if not (A_['max_lossy'] < kappa0):
        log('RESULT: NOT CERTIFIED at kappa0 = %s -- kappa0 does not exceed the passive constant max|w_T| (step (2) fails).' % kappa0)
        return dict(certified=False, kappa0=kappa0)
    cT, cmin, _ = weights(A_, kappa0, Fraction(1))
    lossy = A_['lossy']
    log('[A] c_min = kappa0 - max|w_T|(lossy) = %.6e' % float(cmin))
    # ---- representer-representer blocks for this weight
    t0 = time.time()
    inv_k0 = q2arb(1/kappa0)
    _G.update(inv_k0=inv_k0, lossy_wt=[q2arb(1/cT[t] - 1/kappa0) for t in lossy])
    DDraw = {}; uvec = {}
    def _blk(r):
        a, b, blk, uv = r
        DDraw[(a, b)] = [[deser_c(blk[m][n]) for n in range(nb)] for m in range(nb)]
        if uv is not None: uvec[a] = [deser_c(x) for x in uv]
    pmap(_ddblk_job, Gm['pairs'], args.procs, each=_blk)
    log('[D1] representer-representer blocks  [%.0f s]' % (time.time()-t0))
    # ---- oracle
    t0 = time.time()
    DDf = np.zeros((N, N), complex)
    kappa_f = np.array([float(k.mid()) for k in Gm['kap']])
    for (a, b), blk in DDraw.items():
        Bf = np.array([[cfloat(blk[m][n]) for n in range(nb)] for m in range(nb)])
        DDf[a*nb:(a+1)*nb, b*nb:(b+1)*nb] = Bf
        if a != b: DDf[b*nb:(b+1)*nb, a*nb:(a+1)*nb] = Bf.conj().T
    DDf *= kappa_f[:, None]*kappa_f[None, :]
    if 'I1' not in Gm:
        Gm['I1'] = float_I1(Gm); Gm['Gop'], Gm['area'] = float_fe(Gm)
        Gm['S0f'] = np.array([[[cfloat(Gm['S0'][a][m][n]) for n in range(nb)] for m in range(nb)] for a in range(nc)])
        Gm['H0f'] = np.array([[[cfloat(Gm['H0'][a][m][n]) for n in range(nb)] for m in range(nb)] for a in range(nc)])
    cTf = np.array([float(c_) for c_ in cT])
    Xr, Xi, sx, e_sc, Rmf = oracle_p2(Gm, cTf, Gm['I1'], Gm['Gop'], Gm['area'], DDf)
    etas = [Fraction(1, 1 << k) for k in range(4, 21)]
    lamf, dmin, dmax = float_lambda(Rmf, Gm['S0f'], Gm['H0f'], e_sc, nb, [float(e) for e in etas])
    pred = [(lamf[float(e)] + float(weights(A_, kappa0, e)[2]), e) for e in etas]
    if args.eta_log2 is not None: eta = Fraction(1, 1 << args.eta_log2)
    else: eta = min(pred)[1]
    eps = weights(A_, kappa0, eta)[2]
    log('[C] oracle (floating point, NOT on the proof path): P2 correctors computed; float prediction lambda(eta) + eps(eta): '
        + ', '.join('2^-%d: %.5f' % (int(math.log2(e.denominator)), v) for v, e in pred[::2]) + '  [%.0f s]' % (time.time()-t0))
    log('[C] eta = 2^-%d ;  eps (exact rational) <= %.6e ;  float prediction of lambda_1: %.9f  -> predicted total %.9f'
        % (int(math.log2(eta.denominator)), float(q2arb(eps).upper()), lamf[float(eta)], lamf[float(eta)] + float(eps)))
    if args.scan:
        return dict(certified=False, kappa0=kappa0, predicted=lamf[float(eta)] + float(eps), scan=True)
    del Rmf
    if args.corrupt:
        col, fac = args.corrupt.split(':'); fac = Fraction(fac)
        cols = range(N) if col == 'all' else [int(col)]
        for cc in cols:
            Xr[:, cc] = [int(Fraction(int(v))*fac) for v in Xr[:, cc]]; Xi[:, cc] = [int(Fraction(int(v))*fac) for v in Xi[:, cc]]
        log('[C] SELF-CHECK MODE: corrector column(s) %s multiplied by %s (deliberate corruption)' % (col, fac))
    sx = [int(v) for v in sx]; e_sc = [int(v) for v in e_sc]
    hsh = hashlib.sha256(); hsh.update(Xr.tobytes()); hsh.update(Xi.tobytes()); hsh.update(np.array(sx + e_sc, dtype=np.int64).tobytes())
    log('[C] correctors chi_alpha = sum_j (Xr+i Xi)[j,alpha] 2^-sx[alpha] phi_j (P2 nodal basis): integer arrays %s, sha256 = %s' % (str(Xr.shape), hsh.hexdigest()))
    require(not Xr[Gm['onb_g']].any() and not Xi[Gm['onb_g']].any(), 'corrector does not vanish at a boundary node')
    xmax = int(max(np.abs(Xr).max(), np.abs(Xi).max())); emx = int(Gm['emaxg'].max())
    require(78*emx*xmax < 2**62, 'int64 range for ghat')
    _G.update(Xr=Xr, Xi=Xi)
    # ---- corrector-corrector part (exact integers, weights rounded up)
    t0 = time.time()
    B_ = 120
    crossT = A_['cross']
    Vpar = [(((1 << B_)*cT[t].denominator) + 384*crossT[t]*cT[t].numerator - 1)//(384*crossT[t]*cT[t].numerator) for t in range(len(cT))]
    for t in range(len(cT)): require(Fraction(Vpar[t], 1 << B_) >= 1/(384*crossT[t]*cT[t]), 'weight upper bound')
    _G['Vw'] = np.array(Vpar, dtype=object)[Gm['par']]
    nt = len(Gm['n6'])
    CH = max(64, min(800, 1500000//N))
    acc = [fmpz_mat(N, N), fmpz_mat(N, N)]
    def _add(r):
        acc[0] = acc[0] + fmpz_mat(N, N, r[0]); acc[1] = acc[1] + fmpz_mat(N, N, r[1])
    pmap(_gcc_job, [(i, min(nt, i+CH)) for i in range(0, nt, CH)], args.procs, each=_add)
    Gre_m, Gim_m = acc
    Gre = [int(x) for x in Gre_m.entries()]; Gim = [int(x) for x in Gim_m.entries()]
    log('[D2] corrector-corrector Gram (exact integer arithmetic, weights rounded UP)  [%.0f s]' % (time.time()-t0))
    # ---- representer-corrector part
    t0 = time.time()
    _G['k0_over_c'] = {t: q2arb(kappa0/cT[t]) for t in lossy}
    order = sorted(range(nc), key=lambda b: -len(Gm['inside_idx'][b]))
    Chat = [[None]*N for _ in range(N)]
    def _put(r):
        b, blk, tile_ok = r
        require(tile_ok, 'tiling identity of the representer integrals violated for centre %d' % b)
        for al in range(N):
            for n in range(nb): Chat[al][b*nb+n] = acb(deser(blk[al][n][0]), deser(blk[al][n][1]))
    pmap(_cross_job, order, args.procs, each=_put)
    log('[D3] representer-corrector cross terms; tiling identities (zeroth and first moments) verified for all %d disks and degrees  [%.0f s]' % (nc, time.time()-t0))
    # ---- constants
    t0 = time.time()
    two = arb(2); pi = arb.pi()
    g11 = q2arb(sum(Fraction(crossT[t], 2*(1 << (2*K)))/cT[t] for t in range(len(cT))))
    lossy_set = set(lossy); psum_r = {}; psum_i = {}
    tot_r = np.zeros(N, dtype=object); tot_i = np.zeros(N, dtype=object)
    par = Gm['par']
    for i0 in range(0, nt, 1024):
        i1 = min(nt, i0+1024)
        Gr, Gi = _ghat_rows(np.arange(i0, i1))
        sr = Gr.sum(axis=1).astype(object); si = Gi.sum(axis=1).astype(object)
        tot_r = tot_r + sr.sum(axis=0); tot_i = tot_i + si.sum(axis=0)
        pp = par[i0:i1]
        for t in np.unique(pp):
            if int(t) in lossy_set:
                sel = np.where(pp == t)[0]
                a_r = sr[sel].sum(axis=0); a_i = si[sel].sum(axis=0)
                psum_r[int(t)] = psum_r.get(int(t), 0) + a_r; psum_i[int(t)] = psum_i.get(int(t), 0) + a_i
    require(all(int(v) == 0 for v in tot_r) and all(int(v) == 0 for v in tot_i), 'sum of shat over all triangles must vanish (∫ d chi/dz = 0)')
    sig = []; phi = []
    for a in range(nc):
        for n in range(nb):
            al = a*nb + n
            s = two**e_sc[al]
            sig.append(s*Gm['kap'][al])
            phi.append(s*((n+1)*(n+2))*arb(r_g[a])**n/(pi*arb(cenf[a][2])**(2*n+2)))
    lw = {t: q2arb(1/cT[t] - 1/kappa0) for t in lossy}
    u = []
    for a in range(nc):
        for n in range(nb):
            al = a*nb + n
            corr = acb(0)
            for t in lossy:
                if t in psum_r: corr += lw[t]*acb(int(psum_r[t][al]), int(psum_i[t][al]))
            u.append(sig[al]*uvec[a][n] - corr*hg*(two**(-sx[al]))/12)
    # ---- assemble R_up
    twoB = two**(-B_)
    cfac = [(two**(-sx[al])) for al in range(N)]
    k0a = q2arb(kappa0)
    colf = []
    for b in range(nc):
        for n in range(nb):
            colf.append(phi[b*nb+n]*(two**Kg)/(2*k0a*arb(cenf[b][2])**2*PI5(n)))
    Rlist = []
    for al in range(N):
        a, m = divmod(al, nb)
        ca_ = cfac[al]; ua = u[al].conjugate()/g11; sa = sig[al]; Ca = Chat[al]
        for be in range(N):
            b, n = divmod(be, nb)
            blk = DDraw.get((a, b) if a <= b else (b, a))
            if blk is None: dd = acb(0)
            elif a <= b: dd = blk[m][n]
            else: dd = blk[n][m].conjugate()
            v = sa*sig[be]*dd - ca_*colf[be]*Ca[be] - (cfac[be]*colf[al]*Chat[be][al]).conjugate()
            v += ca_*cfac[be]*twoB*acb(Gre[al*N+be], Gim[al*N+be])
            v -= ua*u[be]
            Rlist.append(v)
    del Chat, Gre, Gim
    Rmid = np.array([cfloat(v) for v in Rlist]).reshape(N, N)
    rad = max(float(v.real.rad()) + float(v.imag.rad()) for v in Rlist)
    log('[D5] R_up assembled: N = %d, diag in [%.3e, %.3e], max entry radius %.2e, hermitian defect of midpoints %.2e  [%.0f s]'
        % (N, Rmid.diagonal().real.min(), Rmid.diagonal().real.max(), rad, np.abs(Rmid - Rmid.conj().T).max(), time.time()-t0))
    # ---- cell forms with scalings
    t0 = time.time()
    eta_a = q2arb(eta)
    Sfull = acb_mat(N, N); Hfull = acb_mat(N, N)
    qS = arb(0); qH = arb(0)
    for a in range(nc):
        fs = arb(0); fh = arb(0)
        for m in range(nb):
            for n in range(nb):
                fct = two**(-(e_sc[a*nb+m] + e_sc[a*nb+n]))
                sv = Gm['S0'][a][m][n]*fct; hv = Gm['H0'][a][m][n]*(fct*eta_a)
                Sfull[a*nb+m, a*nb+n] = sv; Hfull[a*nb+m, a*nb+n] = hv
                x = sv.abs_upper(); y = hv.abs_upper(); fs += x*x; fh += y*y
        qS = qS.max(fs.sqrt()); qH = qH.max(fh.sqrt())
    qn = arb(float((qS + qH).upper())*(1 + 1e-12) + 1e-300)
    require(bool(qn >= qS + qH), 'q bound')
    # ---- factor  R_up <= F F^* + delta I
    Rh = (Rmid + Rmid.conj().T)/2
    dval, U = np.linalg.eigh(Rh)                                                        # oracle
    Ff = U*np.sqrt(np.clip(dval, 0, None))[None, :]
    Fm = acb_mat(N, N, [complex(v) for v in Ff.ravel()])                                # exact dyadic entries
    Rm_ = acb_mat(N, N, Rlist)
    del Rlist
    Eres = Rm_ - Fm*Fm.conjugate().transpose()
    fro2 = arb(0); f2n = arb(0)
    for x in Eres.entries():
        y = x.abs_upper(); fro2 += y*y
    for x in Fm.entries():
        y = x.abs_upper(); f2n += y*y
    delta = fro2.sqrt(); fn = f2n.sqrt()
    log('[E2] q = ||S||+||H|| <= %.4e ; R_up <= F F^* + delta I, delta <= %.4e ; ||F||_F <= %.4e ; eig(R_mid) in [%.3e, %.3e]  [%.0f s]'
        % (float(qn.upper()), float(delta.upper()), float(fn.upper()), dval.min(), dval.max(), time.time()-t0))
    # ---- lambda_max of the real form of  beta -> Q(F beta)
    t0 = time.time()
    Am = Fm.transpose()*Sfull*Fm                                                        # complex symmetric
    Hh = Fm.conjugate().transpose()*Hfull*Fm                                            # hermitian
    A1 = Am.real; A2 = Am.imag; H1 = Hh.real; H2 = Hh.imag
    del Am, Hh, Sfull, Hfull, Eres, Rm_
    n2 = 2*N
    a1 = A1.entries(); a2 = A2.entries(); h1 = H1.entries(); h2 = H2.entries()
    ent = []
    for i in range(N):
        r_ = i*N
        ent.extend([a1[r_+j] + h1[r_+j] for j in range(N)]); ent.extend([-(a2[r_+j] + h2[r_+j]) for j in range(N)])
    for i in range(N):
        r_ = i*N
        ent.extend([h2[r_+j] - a2[r_+j] for j in range(N)]); ent.extend([h1[r_+j] - a1[r_+j] for j in range(N)])
    Mm = arb_mat(n2, n2, ent)
    Mf = np.array([float(x.mid()) for x in ent]).reshape(n2, n2)
    del ent, a1, a2, h1, h2
    ev, Vf = np.linalg.eigh((Mf + Mf.T)/2)                                              # oracle
    del Mf
    Vm = arb_mat(n2, n2, [float(v) for v in Vf.ravel()])
    Vt = Vm.transpose()
    Y = (Vt*Mm*Vm).entries(); Gg = (Vt*Vm).entries()
    lam1 = arb(0); okg = True
    for i in range(n2):
        r_ = i*n2
        num = Y[r_+i]; den = Gg[r_+i]
        sy = arb(0); sg = arb(0)
        for j in range(n2):
            if j != i:
                sy += abs(Y[r_+j]); sg += abs(Gg[r_+j])
        num = num + sy; den = den - sg
        if not (den > 0): okg = False; break
        lam1 = lam1.max(num/den)
    if not okg:
        log('RESULT: NOT CERTIFIED at kappa0 = %s -- Gershgorin denominator not certified positive' % kappa0)
        return dict(certified=False, kappa0=kappa0)
    log('[E3] lambda_1 >= lambda_max(M) certified by Gershgorin after congruence:  lambda_1 = %.9f   (float eig: %.9f)  [%.0f s]'
        % (float(lam1.upper()), ev[-1], time.time()-t0))
    Lam = lam1.max(delta*qn) + delta.sqrt()*qn*fn
    eps_ub = q2arb(eps)
    total = Lam + eps_ub
    log('[F] sup Q <= Lambda_up = max(lambda_1, delta q) + sqrt(delta) q ||F|| <= %.9f ;  eps <= %.3e ;  Lambda_up + eps <= %.9f'
        % (float(Lam.upper()), float(eps_ub.upper()), float(total.upper())))
    ok = bool(total < 1)
    beta2 = (1 - kappa0)/2
    if ok:
        beta_dn = isqrt((10**12*beta2.numerator)//beta2.denominator)                # floor(10^6 sqrt(beta2)), exact integer arithmetic
        log('RESULT: CERTIFIED   kappa <= kappa0 = %s = %.6f ;   beta^2 >= (1-kappa0)/2 = %s = %.6f ;   beta >= 0.%06d (rounded down)'
            % (kappa0, float(kappa0), beta2, float(beta2), beta_dn))
    else:
        log('RESULT: NOT CERTIFIED at kappa0 = %s (Lambda_up + eps is not certified < 1); no statement about kappa is made.' % kappa0)
    log('    wall time for this kappa0: %.0f s' % (time.time()-t_start))
    if args.dump:
        np.savez_compressed(args.dump, Rmid=Rmid, Xr=Xr.astype(np.int32), Xi=Xi.astype(np.int32), sx=np.array(sx), e_sc=np.array(e_sc),
                            S0f=Gm['S0f'], H0f=Gm['H0f'], lam1=float(lam1.upper()), Lam=float(Lam.upper()), eps=float(eps_ub.upper()),
                            delta=float(delta.upper()), kappa0=float(kappa0), nref=Gm['nref'], eta=float(eta), certified=ok)
    return dict(certified=ok, kappa0=kappa0, Lam=float(Lam.upper()), lam1=float(lam1.upper()), eps=float(eps_ub.upper()), total=float(total.upper()))

# =====================================================================================================================
# EXPORT of the final stage (M7) -- added for the Lean check; reads the data of stage_kappa0_mw, changes nothing
# =====================================================================================================================
def _exact_me(x):
    """(mantissa, exponent) of an exact arb x"""
    m, e = x.man_exp()
    return int(m), int(e)

def _common_scale(pairs):
    """pairs (m, e) with value m*2^e  ->  (s, ints) with value = int * 2^-s, s >= 0 the smallest such common scale"""
    emin = min([e for m, e in pairs if m != 0] + [0])
    return -emin, [m << (e - emin) if m != 0 else 0 for m, e in pairs]

def _export_final(prefix, kappa0, eta, eps, NC, Rent, Mq, Fm, Vm, delta, lam1, qn, fn, Lam, total, ok, Gm, corr_sha):
    """Text format LBBX1 (whitespace separated): scalars as exact dyadics 'int s' (value int/2^s) or rationals 'num den';
    matrices as 'name s' followed by NC*NC integers (row-major), value = int/2^s.
      R_mid, R_rad : midpoint / radius of the ball matrix R_up of (M6): every entry satisfies |R_up[i,j] - R_mid| <= R_rad
      Q_mid, Q_rad : midpoint / radius of the ball matrix Mq (real form of Q, with the functional scalings and eta)
      F, V         : the exact dyadic matrices of (M7) (factor proposed by eigh, congruence)
      delta, lambda1, q, fnorm, Lambda_up, total : exact upper ends of the balls printed in [E2], [E3], [F]."""
    import json
    t0 = time.time()
    path = '%s_k%d_%d.txt' % (prefix, kappa0.numerator, kappa0.denominator)
    def dy(x):
        m, e = _exact_me(x); s = max(0, -e); return '%d %d' % (m << (e + s), s)
    def mat(name, pairs):
        s, ints = _common_scale(pairs)
        out = ['%s %d' % (name, s)]
        for i in range(NC):
            out.append(' '.join(str(v) for v in ints[i*NC:(i+1)*NC]))
        return '\n'.join(out)
    Rm = [_exact_me(x.mid()) for x in Rent]; Rr = [_exact_me(x.rad()) for x in Rent]
    Qe = Mq.entries()
    Qm = [_exact_me(x.mid()) for x in Qe]; Qr = [_exact_me(x.rad()) for x in Qe]
    Fe = Fm.entries(); Ve = Vm.entries()
    require(all(x.rad() == 0 for x in Fe) and all(x.rad() == 0 for x in Ve), 'F, V exact dyadic')
    Fp = [_exact_me(x.mid()) for x in Fe]; Vp = [_exact_me(x.mid()) for x in Ve]
    hdr = ['LBBX1', 'n %d' % NC,
           'kappa0 %d %d' % (kappa0.numerator, kappa0.denominator),
           'eta %d %d' % (eta.numerator, eta.denominator),
           'eps %d %d' % (eps.numerator, eps.denominator),
           'delta ' + dy(delta.upper()), 'lambda1 ' + dy(lam1.upper()), 'q ' + dy(qn.upper()), 'fnorm ' + dy(fn.upper()),
           'Lambda_up ' + dy(Lam.upper()), 'total ' + dy(total.upper()), 'certified %d' % (1 if ok else 0)]
    hsh = hashlib.sha256(); nbytes = [0]
    with open(path, 'w') as fh:
        def emit(t):
            fh.write(t); hsh.update(t.encode()); nbytes[0] += len(t)
        emit('\n'.join(hdr) + '\n')
        for name, pairs in (('R_mid', Rm), ('R_rad', Rr), ('Q_mid', Qm), ('Q_rad', Qr), ('F', Fp), ('V', Vp)):
            s_, ints = _common_scale(pairs)
            emit('%s %d\n' % (name, s_))
            for i in range(NC):
                emit(' '.join(str(v) for v in ints[i*NC:(i+1)*NC]) + '\n')
            del ints
        emit('END\n')
    txt_sha = hsh.hexdigest()
    meta = dict(file=os.path.basename(path), sha256=txt_sha, kappa0=str(kappa0), eta=str(eta),
                eps=str(eps), n=NC, certified=bool(ok), delta_upper=float(delta.upper()), lambda1_upper=float(lam1.upper()),
                q_upper=float(qn.upper()), fnorm_upper=float(fn.upper()), Lambda_up_upper=float(Lam.upper()),
                total_upper=float(total.upper()), nref=Gm.get('nref'), corrector_sha256=corr_sha,
                format='LBBX1: scalars "int s" (= int/2^s) or "num den"; matrices "name s" + n*n row-major ints (= int/2^s)')
    json.dump(meta, open(path[:-4] + '.json', 'w'), indent=1)
    log('[X] EXPORT (not on the proof path): final-stage data written to %s (sha256 %s, %.1f MB)  [%.0f s]'
        % (path, meta['sha256'], nbytes[0]/1e6, time.time()-t0))

def stage_kappa0_mw(Gm, kappa0, args):
    """MATRIX WEIGHT:  C = kappa0 I - W_w on passive triangles (C = kappa0 I where w = 0 and on active triangles).
    Real functionals j = s*N + al (s = 0: Re l_al, s = 1: Im l_al), representers K_j = c_s D_al - d(chi_j)/dz - gamma_j (c_0 = 1, c_1 = i)
    as R^2-valued functions, real Gram matrix R[j,l] = ∫ K_j^T C^-1 K_l with u^T C^-1 v = al Re(conj(u) v) + Re(om u v),
    al = kappa0/(kappa0^2-|w_T|^2), om = w_T/(kappa0^2-|w_T|^2) on lossy passive triangles, al = 1/kappa0, om = 0 elsewhere."""
    t_start = time.time()
    A_ = Gm['A']; K, p, nc, nb, N, Kg = Gm['K'], Gm['p'], Gm['nc'], Gm['nb'], Gm['N'], Gm['Kg']
    NC = 2*N
    cenf, r_g, hg = Gm['cenf'], Gm['r_g'], Gm['hg']
    log('--- kappa0 = %s = %.10f' % (kappa0, float(kappa0)))
    if not (A_['max_lossy'] < kappa0):
        log('RESULT: NOT CERTIFIED at kappa0 = %s -- kappa0 does not exceed the passive constant max|w_T| (C is not positive definite).' % kappa0)
        return dict(certified=False, kappa0=kappa0)
    cT, cmin, _ = weights(A_, kappa0, Fraction(1))
    lossy = A_['lossy']
    dbg = (getattr(args, 'mw_debug', None) == 'scalar')
    alq = {}; omq = {}
    for t in lossy:
        if dbg:
            alq[t] = 1/cT[t]; omq[t] = (Fraction(0), Fraction(0))
        else:
            w2 = A_['w'][t][0]**2 + A_['w'][t][1]**2; den = kappa0*kappa0 - w2
            require(den > 0, 'kappa0^2 - |w_T|^2 > 0')
            alq[t] = kappa0/den; omq[t] = (A_['w'][t][0]/den, A_['w'][t][1]/den)
    log('[A] MATRIX WEIGHT C = kappa0 I - W_w on the %d lossy passive triangles%s; smallest eigenvalue of C: kappa0 - max|w_T|(lossy) >= c_min = %.6e'
        % (len(lossy), ' [DEBUG MODE: C^-1 replaced by (1/c) I -- reproduces the scalar weight]' if dbg else '', float(cmin)))
    # ---- representer-representer blocks
    t0 = time.time()
    _G.update(inv_k0=q2arb(1/kappa0), lossy_wt=[q2arb(alq[t] - 1/kappa0) for t in lossy],
              lossy_om=[acb(q2arb(omq[t][0]), q2arb(omq[t][1])) for t in lossy])
    DDh = {}; DDb = {}; uvh = {}; uvb = {}
    def _blk(r):
        a, b, blk, uv, blkB, uvB = r
        DDh[(a, b)] = [[deser_c(blk[m][n]) for n in range(nb)] for m in range(nb)]
        DDb[(a, b)] = [[deser_c(blkB[m][n]) for n in range(nb)] for m in range(nb)]
        if uv is not None: uvh[a] = [deser_c(x) for x in uv]; uvb[a] = [deser_c(x) for x in uvB]
    pmap(_ddblk_mw_job, Gm['pairs'], args.procs, each=_blk)
    log('[D1] representer-representer blocks (conjugated, weight al; unconjugated, weight om)  [%.0f s]' % (time.time()-t0))
    # ---- oracle
    t0 = time.time()
    Hf = np.zeros((N, N), complex); Bf = np.zeros((N, N), complex)
    kappa_f = np.array([float(k.mid()) for k in Gm['kap']])
    for (a, b), blk in DDh.items():
        Bh = np.array([[cfloat(blk[m][n]) for n in range(nb)] for m in range(nb)])
        Bb = np.array([[cfloat(DDb[(a, b)][m][n]) for n in range(nb)] for m in range(nb)])
        Hf[a*nb:(a+1)*nb, b*nb:(b+1)*nb] = Bh; Bf[a*nb:(a+1)*nb, b*nb:(b+1)*nb] = Bb
        if a != b: Hf[b*nb:(b+1)*nb, a*nb:(a+1)*nb] = Bh.conj().T; Bf[b*nb:(b+1)*nb, a*nb:(a+1)*nb] = Bb.T
    Hf *= kappa_f[:, None]*kappa_f[None, :]; Bf *= kappa_f[:, None]*kappa_f[None, :]
    DDR = np.block([[(Hf + Bf).real, -(Hf + Bf).imag], [(Hf - Bf).imag, (Hf - Bf).real]])
    del Hf, Bf
    if 'I1' not in Gm:
        Gm['I1'] = float_I1(Gm); Gm['Gop'], Gm['area'] = float_fe(Gm)
        Gm['S0f'] = np.array([[[cfloat(Gm['S0'][a][m][n]) for n in range(nb)] for m in range(nb)] for a in range(nc)])
        Gm['H0f'] = np.array([[[cfloat(Gm['H0'][a][m][n]) for n in range(nb)] for m in range(nb)] for a in range(nc)])
    ntc = len(cT)
    alf = np.full(ntc, 1.0/float(kappa0)); omf = np.zeros(ntc, complex)
    for t in lossy: alf[t] = float(alq[t]); omf[t] = complex(float(omq[t][0]), float(omq[t][1]))
    Xr, Xi, sx, e_sc, Rmf = oracle_p2_mw(Gm, alf, omf, Gm['I1'], Gm['Gop'], Gm['area'], DDR)
    del DDR
    etas = [Fraction(1, 1 << k) for k in range(4, 21)]
    lamf, dmin, dmax = float_lambda_mw(Rmf, Gm['S0f'], Gm['H0f'], e_sc, nb, [float(e) for e in etas])
    pred = [(lamf[float(e)] + float(weights(A_, kappa0, e)[2]), e) for e in etas]
    if args.eta_log2 is not None: eta = Fraction(1, 1 << args.eta_log2)
    else: eta = min(pred)[1]
    eps = weights(A_, kappa0, eta)[2]
    log('[C] oracle (floating point, NOT on the proof path): real-linear P2 correctors for the %d real functionals; float prediction lambda(eta) + eps(eta): ' % NC
        + ', '.join('2^-%d: %.5f' % (int(math.log2(e.denominator)), v) for v, e in pred[::2]) + '  [%.0f s]' % (time.time()-t0))
    log('[C] eta = 2^-%d ;  eps (exact rational) <= %.6e ;  float prediction of lambda_1: %.9f  -> predicted total %.9f'
        % (int(math.log2(eta.denominator)), float(q2arb(eps).upper()), lamf[float(eta)], lamf[float(eta)] + float(eps)))
    if args.scan:
        return dict(certified=False, kappa0=kappa0, predicted=lamf[float(eta)] + float(eps), scan=True)
    del Rmf
    if args.corrupt:
        col, fac = args.corrupt.split(':'); fac = Fraction(fac)
        cols = range(NC) if col == 'all' else [int(col)]
        for cc in cols:
            Xr[:, cc] = [int(Fraction(int(v))*fac) for v in Xr[:, cc]]; Xi[:, cc] = [int(Fraction(int(v))*fac) for v in Xi[:, cc]]
        log('[C] SELF-CHECK MODE: corrector column(s) %s multiplied by %s (deliberate corruption)' % (col, fac))
    sx = [int(v) for v in sx]; e_sc = [int(v) for v in e_sc]
    hsh = hashlib.sha256(); hsh.update(Xr.tobytes()); hsh.update(Xi.tobytes()); hsh.update(np.array(sx + e_sc, dtype=np.int64).tobytes())
    log('[C] correctors chi_j = sum_v (Xr+i Xi)[v,j] 2^-sx[j] phi_v (P2 nodal basis), j = s*N + al: integer arrays %s, sha256 = %s' % (str(Xr.shape), hsh.hexdigest()))
    require(not Xr[Gm['onb_g']].any() and not Xi[Gm['onb_g']].any(), 'corrector does not vanish at a boundary node')
    xmax = int(max(np.abs(Xr).max(), np.abs(Xi).max())); emx = int(Gm['emaxg'].max())
    require(78*emx*xmax < 2**62, 'int64 range for ghat')
    _G.update(Xr=Xr, Xi=Xi)
    # ---- corrector-corrector part (exact integers; A I + W_O >= scaled C^-1 in the Loewner order)
    t0 = time.time()
    B_ = 120
    crossT = A_['cross']
    V1 = []; V2 = []; V3 = []
    lossy_set = set(lossy)
    for t in range(ntc):
        base = 384*crossT[t]
        if t in lossy_set:
            a_ex = alq[t]*(1 << B_)/base; or_ex = omq[t][0]*(1 << B_)/base; oi_ex = omq[t][1]*(1 << B_)/base
            Or = round(or_ex); Oi = round(oi_ex)
            Aw = (a_ex.numerator + a_ex.denominator - 1)//a_ex.denominator + 2
            require(Aw >= a_ex and (Aw - a_ex)**2 >= (or_ex - Or)**2 + (oi_ex - Oi)**2, 'matrix weight upper bound (Loewner)')
        else:
            a_ex = Fraction(1 << B_, base)/kappa0
            Aw = (a_ex.numerator + a_ex.denominator - 1)//a_ex.denominator; Or = 0; Oi = 0
            require(Aw >= a_ex, 'weight upper bound')
        V1.append(Aw + Or); V2.append(Aw - Or); V3.append(Oi)
    par = Gm['par']
    _G['Vw1'] = np.array(V1, dtype=object)[par]; _G['Vw2'] = np.array(V2, dtype=object)[par]; _G['Vw3'] = np.array(V3, dtype=object)[par]
    nt = len(Gm['n6'])
    CH = max(32, min(400, 750000//NC))
    npr = max(1, min(args.procs, nt//CH + 1))
    bnd = [int(round(i*nt/npr)) for i in range(npr+1)]
    Gup = [None]
    def _addg(r):
        x = np.array(r, dtype=object)
        Gup[0] = x if Gup[0] is None else Gup[0] + x
    pmap(_gcc_mw_job, [(bnd[i], bnd[i+1], CH) for i in range(npr) if bnd[i+1] > bnd[i]], args.procs, each=_addg)
    Gup = Gup[0]
    rowoff = [r*NC - (r*(r-1))//2 - r for r in range(NC)]                 # index of (r,c), c >= r, in the packed upper triangle: rowoff[r] + c
    log('[D2] corrector-corrector Gram (exact integer arithmetic, matrix weights rounded UP in the Loewner order)  [%.0f s]' % (time.time()-t0))
    # ---- representer-corrector part
    t0 = time.time()
    _G['mw_fh'] = {t: q2arb(kappa0*alq[t]) for t in lossy}
    _G['mw_fb'] = {t: acb(q2arb(kappa0*omq[t][0]), q2arb(kappa0*omq[t][1])) for t in lossy}
    order = sorted(range(nc), key=lambda b: -len(Gm['inside_idx'][b]))
    Chat = [[None]*N for _ in range(NC)]
    def _put(r):
        b, blk, tile_ok = r
        require(tile_ok, 'tiling identity of the representer integrals violated for centre %d' % b)
        for j in range(NC):
            for n in range(nb): Chat[j][b*nb+n] = acb(deser(blk[j][n][0]), deser(blk[j][n][1]))
    pmap(_cross_mw_job, order, args.procs, each=_put)
    log('[D3] representer-corrector cross terms; tiling identities (zeroth and first moments) verified for all %d disks and degrees  [%.0f s]' % (nc, time.time()-t0))
    # ---- constants:  G11 = ∫ C^-1 (2x2, exact),  U_j = ∫ C^-1 K_j  (as complex number: ∫ al K_j + conj(∫ om K_j))
    t0 = time.time()
    two = arb(2); pi = arb.pi()
    areaT = [Fraction(crossT[t], 2*(1 << (2*K))) for t in range(ntc)]
    g_rr = sum(areaT[t]*(alq[t] + omq[t][0]) if t in lossy_set else areaT[t]/kappa0 for t in range(ntc))
    g_ii = sum(areaT[t]*(alq[t] - omq[t][0]) if t in lossy_set else areaT[t]/kappa0 for t in range(ntc))
    g_ri = -sum(areaT[t]*omq[t][1] for t in lossy)
    det = g_rr*g_ii - g_ri*g_ri
    require(det > 0 and g_rr > 0, 'G11 positive definite')
    i11 = q2arb(g_ii/det); i22 = q2arb(g_rr/det); i12 = q2arb(-g_ri/det)
    psum_r = {}; psum_i = {}
    tot_r = np.zeros(NC, dtype=object); tot_i = np.zeros(NC, dtype=object)
    for i0 in range(0, nt, 1024):
        i1 = min(nt, i0+1024)
        Gr, Gi = _ghat_rows(np.arange(i0, i1))
        sr = Gr.sum(axis=1).astype(object); si = Gi.sum(axis=1).astype(object)
        tot_r = tot_r + sr.sum(axis=0); tot_i = tot_i + si.sum(axis=0)
        pp = par[i0:i1]
        for t in np.unique(pp):
            if int(t) in lossy_set:
                sel = np.where(pp == t)[0]
                a_r = sr[sel].sum(axis=0); a_i = si[sel].sum(axis=0)
                psum_r[int(t)] = psum_r.get(int(t), 0) + a_r; psum_i[int(t)] = psum_i.get(int(t), 0) + a_i
    require(all(int(v) == 0 for v in tot_r) and all(int(v) == 0 for v in tot_i), 'sum of shat over all triangles must vanish (∫ d chi/dz = 0)')
    sig = []; phi = []
    for a in range(nc):
        for n in range(nb):
            al = a*nb + n
            s_ = two**e_sc[al]
            sig.append(s_*Gm['kap'][al])
            phi.append(s_*((n+1)*(n+2))*arb(r_g[a])**n/(pi*arb(cenf[a][2])**(2*n+2)))
    lwh = {t: q2arb(alq[t] - 1/kappa0) for t in lossy}
    lwb = {t: acb(q2arb(omq[t][0]), q2arb(omq[t][1])) for t in lossy}
    ci = acb(0, 1)
    Ur = []; Ui = []; Qr = []; Qi = []
    for j in range(NC):
        s_, al = divmod(j, N); a, n = divmod(al, nb)
        cs = ci if s_ else acb(1)
        ch = acb(0); cb_ = acb(0)
        for t in lossy:
            if t in psum_r:
                ps = acb(int(psum_r[t][j]), int(psum_i[t][j]))
                ch += lwh[t]*ps; cb_ += lwb[t]*ps
        fj = hg*(two**(-sx[j]))/12
        uh = cs*sig[al]*uvh[a][n] - ch*fj
        ub = cs*sig[al]*uvb[a][n] - cb_*fj
        U = uh + ub.conjugate()
        Ur.append(U.real); Ui.append(U.imag)
        Qr.append(i11*U.real + i12*U.imag); Qi.append(i12*U.real + i22*U.imag)
    # ---- assemble R_up (real symmetric 2N x 2N)
    twoB = two**(-B_)
    cfac = [(two**(-sx[j])) for j in range(NC)]
    k0a = q2arb(kappa0)
    colf = []
    for b in range(nc):
        for n in range(nb):
            colf.append(phi[b*nb+n]*(two**Kg)/(2*k0a*arb(cenf[b][2])**2*PI5(n)))
    zero = arb(0)
    Rent = [None]*(NC*NC)
    for j in range(NC):
        s_, al = divmod(j, N); a, m = divmod(al, nb)
        cj = cfac[j]; Cj = Chat[j]; sa = sig[al]; cfa = colf[al]
        ro = rowoff[j]
        for l in range(j, NC):
            t_, be = divmod(l, N); b, n = divmod(be, nb)
            if a <= b:
                bh = DDh.get((a, b))
                if bh is not None: h = bh[m][n]; bb = DDb[(a, b)][m][n]
            else:
                bh = DDh.get((b, a))
                if bh is not None: h = bh[n][m].conjugate(); bb = DDb[(b, a)][n][m]
            if bh is None: v = zero
            elif s_ == 0 and t_ == 0: v = (h + bb).real
            elif s_ == 0 and t_ == 1: v = -((h + bb).imag)
            elif s_ == 1 and t_ == 0: v = (h - bb).imag
            else: v = (h - bb).real
            v = sa*sig[be]*v
            x1 = cj*colf[be]*Cj[be]; x2 = cfac[l]*cfa*Chat[l][al]
            v = v - (x1.real if t_ == 0 else -x1.imag) - (x2.real if s_ == 0 else -x2.imag)
            v = v + cj*cfac[l]*twoB*int(Gup[ro + l])
            v = v - (Ur[j]*Qr[l] + Ui[j]*Qi[l])
            Rent[j*NC + l] = v; Rent[l*NC + j] = v
    del Chat, Gup, DDh, DDb
    Rmid = np.array([float(v.mid()) for v in Rent]).reshape(NC, NC)
    rad = max(float(v.rad()) for v in Rent)
    log('[D5] R_up assembled (real symmetric): 2N = %d, diag in [%.3e, %.3e], max entry radius %.2e  [%.0f s]'
        % (NC, Rmid.diagonal().min(), Rmid.diagonal().max(), rad, time.time()-t0))
    # ---- cell forms with scalings; real form Mq of Q on (Re x; Im x)
    t0 = time.time()
    eta_a = q2arb(eta)
    Mq = arb_mat(NC, NC)
    qS = arb(0); qH = arb(0)
    for a in range(nc):
        fs = arb(0); fh = arb(0)
        for m in range(nb):
            for n in range(nb):
                fct = two**(-(e_sc[a*nb+m] + e_sc[a*nb+n]))
                sv = Gm['S0'][a][m][n]*fct; hv = Gm['H0'][a][m][n]*(fct*eta_a)
                r_ = a*nb+m; c_ = a*nb+n
                Mq[r_, c_] = sv.real + hv.real; Mq[r_, N+c_] = -(sv.imag + hv.imag)
                Mq[N+r_, c_] = hv.imag - sv.imag; Mq[N+r_, N+c_] = hv.real - sv.real
                x = sv.abs_upper(); y = hv.abs_upper(); fs += x*x; fh += y*y
        qS = qS.max(fs.sqrt()); qH = qH.max(fh.sqrt())
    qn = arb(float((qS + qH).upper())*(1 + 1e-12) + 1e-300)
    require(bool(qn >= qS + qH), 'q bound')
    # ---- factor  R_up <= F F^T + delta I
    Rh = (Rmid + Rmid.T)/2
    dval, U = np.linalg.eigh(Rh)                                                        # oracle
    Ff = U*np.sqrt(np.clip(dval, 0, None))[None, :]
    Fm = arb_mat(NC, NC, [float(v) for v in Ff.ravel()])                                # exact dyadic entries
    Rm_ = arb_mat(NC, NC, Rent)
    _exp_R = Rent if getattr(args, 'export', None) else None          # EXPORT (read-only reference)
    del Rent
    Eres = Rm_ - Fm*Fm.transpose()
    fro2 = arb(0); f2n = arb(0)
    for x in Eres.entries():
        y = x.abs_upper(); fro2 += y*y
    for x in Fm.entries():
        y = x.abs_upper(); f2n += y*y
    delta = fro2.sqrt(); fn = f2n.sqrt()
    log('[E2] q = ||S||+||H|| <= %.4e ; R_up <= F F^T + delta I, delta <= %.4e ; ||F||_F <= %.4e ; eig(R_mid) in [%.3e, %.3e]  [%.0f s]'
        % (float(qn.upper()), float(delta.upper()), float(fn.upper()), dval.min(), dval.max(), time.time()-t0))
    # ---- lambda_max of  beta -> Q(F beta)
    t0 = time.time()
    del Eres, Rm_
    n2 = NC
    Mm = Fm.transpose()*Mq*Fm
    Mf = np.array([float(x.mid()) for x in Mm.entries()]).reshape(n2, n2)
    ev, Vf = np.linalg.eigh((Mf + Mf.T)/2)                                              # oracle
    del Mf
    Vm = arb_mat(n2, n2, [float(v) for v in Vf.ravel()])
    Vt = Vm.transpose()
    Y = (Vt*Mm*Vm).entries(); Gg = (Vt*Vm).entries()
    lam1 = arb(0); okg = True
    for i in range(n2):
        r_ = i*n2
        num = Y[r_+i]; den = Gg[r_+i]
        sy = arb(0); sg = arb(0)
        for j in range(n2):
            if j != i:
                sy += abs(Y[r_+j]); sg += abs(Gg[r_+j])
        num = num + sy; den = den - sg
        if not (den > 0): okg = False; break
        lam1 = lam1.max(num/den)
    if not okg:
        log('RESULT: NOT CERTIFIED at kappa0 = %s -- Gershgorin denominator not certified positive' % kappa0)
        return dict(certified=False, kappa0=kappa0)
    log('[E3] lambda_1 >= lambda_max(M) certified by Gershgorin after congruence:  lambda_1 = %.9f   (float eig: %.9f)  [%.0f s]'
        % (float(lam1.upper()), ev[-1], time.time()-t0))
    Lam = lam1.max(delta*qn) + delta.sqrt()*qn*fn
    eps_ub = q2arb(eps)
    total = Lam + eps_ub
    log('[F] sup Q <= Lambda_up = max(lambda_1, delta q) + sqrt(delta) q ||F|| <= %.9f ;  eps <= %.3e ;  Lambda_up + eps <= %.9f'
        % (float(Lam.upper()), float(eps_ub.upper()), float(total.upper())))
    ok = bool(total < 1)
    if getattr(args, 'export', None):                                                  # EXPORT (no influence on ok)
        _export_final(args.export, kappa0, eta, eps, NC, _exp_R, Mq, Fm, Vm, delta, lam1, qn, fn, Lam, total, ok, Gm, hsh.hexdigest())
        del _exp_R
    beta2 = (1 - kappa0)/2
    if ok:
        beta_dn = isqrt((10**12*beta2.numerator)//beta2.denominator)                # floor(10^6 sqrt(beta2)), exact integer arithmetic
        log('RESULT: CERTIFIED   kappa <= kappa0 = %s = %.6f ;   beta^2 >= (1-kappa0)/2 = %s = %.6f ;   beta >= 0.%06d (rounded down)   [matrix weight%s]'
            % (kappa0, float(kappa0), beta2, float(beta2), beta_dn, ', debug mode = scalar weight' if dbg else ''))
    else:
        log('RESULT: NOT CERTIFIED at kappa0 = %s (Lambda_up + eps is not certified < 1); no statement about kappa is made.' % kappa0)
    log('    wall time for this kappa0: %.0f s' % (time.time()-t_start))
    if args.dump:
        np.savez_compressed(args.dump, Rmid=Rmid, Xr=Xr.astype(np.int32), Xi=Xi.astype(np.int32), sx=np.array(sx), e_sc=np.array(e_sc),
                            S0f=Gm['S0f'], H0f=Gm['H0f'], lam1=float(lam1.upper()), Lam=float(Lam.upper()), eps=float(eps_ub.upper()),
                            delta=float(delta.upper()), kappa0=float(kappa0), kappa0_num=str(kappa0), nref=Gm['nref'], eta=float(eta), certified=ok,
                            weight='matrix-debug-scalar' if dbg else 'matrix')
    return dict(certified=ok, kappa0=kappa0, Lam=float(Lam.upper()), lam1=float(lam1.upper()), eps=float(eps_ub.upper()), total=float(total.upper()))

class MemWatch(threading.Thread):
    """bookkeeping only (not on the proof path): samples the memory of this process and its worker processes
    (sum of proportional set sizes, /proc/<pid>/smaps_rollup; falls back to resident set sizes)."""
    def __init__(self, dt=3.0):
        super().__init__(daemon=True); self.dt = dt; self.peak = 0; self.stop = False
    def _mem_kb(self, pid):
        try:
            with open('/proc/%d/smaps_rollup' % pid) as f:
                for line in f:
                    if line.startswith('Pss:'): return int(line.split()[1])
        except Exception: pass
        try:
            with open('/proc/%d/statm' % pid) as f: return int(f.read().split()[1])*os.sysconf('SC_PAGE_SIZE')//1024
        except Exception: return 0
    def sample(self):
        me = os.getpid(); pids = [me]
        try:
            for fn in glob.glob('/proc/%d/task/*/children' % me):
                with open(fn) as f: pids += [int(x) for x in f.read().split()]
        except Exception: pass
        tot = sum(self._mem_kb(p) for p in set(pids))
        self.peak = max(self.peak, tot); return tot
    def run(self):
        while not self.stop:
            self.sample(); time.sleep(self.dt)

def run(args):
    t_start = time.time()
    mw = MemWatch(); mw.start(); args._memwatch = mw
    import flint
    D = np.load(args.data)
    log('=== lbb_polygon_certify: data = %s (sha256 %s)' % (args.data, hashlib.sha256(open(args.data, 'rb').read()).hexdigest()))
    log('python-flint %s, numpy %s, python %s; ball precision: %d bits;  processes: %d' % (flint.__version__, np.__version__, sys.version.split()[0], PREC, args.procs))
    if args.scan: log('SCAN MODE: floating-point predictions only -- nothing below is certified')
    log('weight: %s' % ('MATRIX  C = kappa0 I - W_w on passive triangles (revision 4)' if args.weight == 'matrix' else 'scalar  c = kappa0 - |w_T| on passive triangles'))
    Gm = geometry(D, args)
    outs = []
    for q in (args.scan or args.kappa0).split(','):
        outs.append((stage_kappa0_mw if args.weight == 'matrix' else stage_kappa0)(Gm, Fraction(q), args))
    mw.stop = True; mw.sample()
    log('total wall time %.0f s ;  peak memory %.1f GB (parent + worker processes, sum of proportional set sizes, sampled every %.0f s)'
        % (time.time()-t_start, mw.peak/1048576.0, mw.dt))
    return outs

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--data', required=True)
    ap.add_argument('--kappa0', default=None, help='comma-separated rationals to certify')
    ap.add_argument('--scan', default=None, help='comma-separated rationals: floating-point prediction only')
    ap.add_argument('--nref', type=int, default=None); ap.add_argument('--eta-log2', dest='eta_log2', type=int, default=None)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--weight', choices=['scalar', 'matrix'], default='scalar', help='scalar: c = kappa0 - |w_T| (revisions 1-3); matrix: C = kappa0 I - W_w')
    ap.add_argument('--mw-debug', dest='mw_debug', default=None, help="'scalar': run the matrix-weight code path with C^-1 := (1/c) I (plumbing test; must reproduce the scalar weight)")
    ap.add_argument('--log', default=None)
    ap.add_argument('--corrupt', default=None, help='self-check: "<column>:<factor>" or "all:<factor>" multiplies corrector column(s)')
    ap.add_argument('--export', default=None, help='EXPORT: prefix of the files receiving the exact data of the final stage (M7) for each kappa0 (no influence on the proof logic)')
    ap.add_argument('--dump', default=None, help='save float copies of R_up etc. (last kappa0) for the independent quadrature check')
    args = ap.parse_args()
    if args.log: _LOG[0] = open(args.log, 'w')
    try:
        outs = run(args)
    except (Ambiguous, CheckFailed) as ex:
        log('RESULT: NOT CERTIFIED -- verification aborted: %s: %s' % (type(ex).__name__, ex))
        sys.exit(2)
    sys.exit(0 if (outs and all(o.get('certified') for o in outs)) else 1)
