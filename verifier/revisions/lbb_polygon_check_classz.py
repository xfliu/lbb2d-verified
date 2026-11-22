#!/usr/bin/env python
"""lbb_polygon_check_classz.py -- EXACT (integer / rational) verification that the multiplier stored in a certificate data file of
lbb_polygon_certify.py is of class Z in the sense of the convergence analysis, in the following precise form.

For every corner c of Omega there are rays c + t D_l, l = 0..L (D_0, D_L along the two sides at c, counter-clockwise, consecutive
rays enclosing angles in (0, pi)), scales 0 < s_0 < ... < s_J and a radius R0 > 0 such that
 (Z1) the mesh triangles all of whose vertices lie in {c} + {c + s_j D_l : j <= J} tile the fan polygon (c, c+s_J D_0, ..., c+s_J D_L),
      and the fan polygon contains Omega ∩ D(c, R0): R0 <= distance from c to every chord [c+s_J D_l, c+s_J D_{l+1}], R0 <= length of the
      two sides at c, every other side has distance >= R0 from c; the disks D(c, R0) of different corners are disjoint;
 (Z2) m(c + s_j D_l) = s_j m(c + D_l) exactly, m = 0 on the rays 0 and L: on the fan polygon m is homogeneous of degree one (about c)
      and linear on each sector, so w = w_l depends only on the sector;
 (Z3) w = 0 exactly on the two edge sectors (m is the reflection multiplier of the adjacent side there);
      kappa_bar := max over corners and middle sectors of |w_l|  (exact rational |w_l|^2; an upper bound is printed);
 (Z4) every mesh triangle with a vertex on the boundary and no corner vertex has w_T = 0 exactly;
 (Z5) passive triangles with w_T != 0 are exactly the tips (fan triangles containing the corner) of the middle sectors; every other
      triangle with w_T != 0 is active.
The sectors are equal only up to the rounding of the ray directions to the grid, and |w_l| equals kappa_{n,gamma} of the fan lemma only up
to rounding; the printed sector angles and |w_l| quantify this.  (Z1)-(Z5) are the properties used in the convergence proof (|w| <= kappa_bar
on the corner neighbourhoods, w a function of the polar angle only, lossy passive triangles = tips, (iii)).
Usage: python lbb_polygon_check_classz.py --data cert_data.npz
"""
import sys, math, argparse
import numpy as np
from fractions import Fraction
from math import isqrt

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--data', required=True); a = ap.parse_args()
    D = np.load(a.data)
    K = int(D['K']); Km = int(D['Km'])
    pts = [(int(x), int(y)) for x, y in D['poly']]
    plen = [int(v) for v in D['poly_len']] if 'poly_len' in D.files else [len(pts)]
    comps = []; o = 0
    for n in plen: comps.append(list(range(o, o+n))); o += n
    nxt = {}; prv = {}
    for c in comps:
        for i, v in enumerate(c): nxt[v] = c[(i+1) % len(c)]; prv[v] = c[(i-1) % len(c)]
    sides = [(pts[v], pts[nxt[v]]) for v in range(len(pts))]              # side v starts at vertex v
    P = [(int(x), int(y)) for x, y in D['P']]; tri = [tuple(int(v) for v in T) for T in D['tri']]
    Mre = [int(v) for v in D['Mre']]; Mim = [int(v) for v in D['Mim']]; pas = [bool(v) for v in D['pas']]
    node_of = {p: i for i, p in enumerate(P)}
    def on_side(pt, k):
        (ax, ay), (bx, by) = sides[k]
        cr = (pt[0]-ax)*(by-ay) - (pt[1]-ay)*(bx-ax); dt = (pt[0]-ax)*(bx-ax) + (pt[1]-ay)*(by-ay)
        return cr == 0 and 0 <= dt <= (bx-ax)**2 + (by-ay)**2
    onb = [any(on_side(p, k) for k in range(len(sides))) for p in P]
    def wexact(T):
        x = [P[v][0] for v in T]; y = [P[v][1] for v in T]; sr = 0; si = 0
        for i in range(3):
            ex = x[(i+2) % 3] - x[(i+1) % 3]; ey = y[(i+2) % 3] - y[(i+1) % 3]
            sr += Mre[T[i]]*ex - Mim[T[i]]*ey; si += Mre[T[i]]*ey + Mim[T[i]]*ex
        cr = (x[1]-x[0])*(y[2]-y[0]) - (y[1]-y[0])*(x[2]-x[0]); assert cr > 0
        den = 2*cr*(1 << (Km-K))
        return (1 - Fraction(-si, den), -Fraction(sr, den))
    w = [wexact(T) for T in tri]
    def seg_dist2(c, p, q):
        dx, dy = q[0]-p[0], q[1]-p[1]; vx, vy = c[0]-p[0], c[1]-p[1]; tt = vx*dx + vy*dy; d2 = dx*dx + dy*dy
        if tt <= 0: return Fraction(vx*vx + vy*vy)
        if tt >= d2: return Fraction((c[0]-q[0])**2 + (c[1]-q[1])**2)
        return Fraction((vx*dy - vy*dx)**2, d2)
    corners = [int(v) for v in D['cz_corner']]; jzs = [int(v) for v in D['cz_jz']]
    assert sorted(corners) == list(range(len(pts))), 'a fan is required at every corner'
    ok = True; kbar2 = Fraction(0); R02 = []; tips = set(); S = 1 << K
    print('class-Z check of %s : %d corners, n = %d middle sectors (nominal), gamma = %.6f (nominal)' % (a.data, len(corners), int(D['cz_n']), float(D['cz_gamma'])))
    for ci, v in enumerate(corners):
        idx = D['cz_idx_%d' % ci]; jz = jzs[ci]; L = idx.shape[1] - 1
        c = pts[v]; cn = node_of[c]
        rel = lambda i: (P[i][0]-c[0], P[i][1]-c[1])
        D0 = [rel(int(idx[0, l])) for l in range(L+1)]                    # s_0 D_l
        # rays 0 and L on the sides at c (side v starts at c; side prv[v] ends at c); counter-clockwise order, sector angles in (0, pi)
        assert all(on_side(P[int(idx[j, 0])], v) and on_side(P[int(idx[j, L])], prv[v]) for j in range(jz+1)), 'rays 0 / L not on the sides at the corner'
        assert all(D0[l][0]*D0[l+1][1] - D0[l][1]*D0[l+1][0] > 0 for l in range(L)), 'rays not in counter-clockwise order'
        # (Z1)/(Z2): scales lambda_j = s_j/s_0 from ray 0, the same on every ray; homogeneity of m
        lam = []
        for j in range(jz+1):
            r0 = rel(int(idx[j, 0]))
            lj = Fraction(r0[0], D0[0][0]) if D0[0][0] != 0 else Fraction(r0[1], D0[0][1])
            assert lj > 0 and (not lam or lj > lam[-1]); lam.append(lj)
            for l in range(L+1):
                i = int(idx[j, l]); r = rel(i)
                assert r[0] == lj*D0[l][0] and r[1] == lj*D0[l][1], 'fan node (%d,%d) is not c + s_j D_l' % (j, l)
                i0 = int(idx[0, l])
                assert Mre[i] == lj*Mre[i0] and Mim[i] == lj*Mim[i0], 'm is not homogeneous at fan node (%d,%d)' % (j, l)
                if l in (0, L): assert Mre[i] == 0 and Mim[i] == 0
        assert Mre[cn] == 0 and Mim[cn] == 0
        ray_of = {int(idx[j, l]): l for j in range(jz+1) for l in range(L+1)}
        fanT = []; secw = {}
        for t, T in enumerate(tri):
            if all((u == cn) or (u in ray_of) for u in T):
                ls = sorted(set(ray_of[u] for u in T if u != cn))
                assert len(ls) == 2 and ls[1] == ls[0]+1, 'fan triangle not inside one sector'
                fanT.append(t); secw.setdefault(ls[0], set()).add(w[t])
                if cn in T: tips.add(t)
        a2 = sum((P[T[1]][0]-P[T[0]][0])*(P[T[2]][1]-P[T[0]][1]) - (P[T[1]][1]-P[T[0]][1])*(P[T[2]][0]-P[T[0]][0]) for T in (tri[t] for t in fanT))
        fp = [c] + [P[int(idx[jz, l])] for l in range(L+1)]
        fa2 = sum(fp[i][0]*fp[(i+1) % len(fp)][1] - fp[(i+1) % len(fp)][0]*fp[i][1] for i in range(len(fp)))
        assert a2 == fa2, 'fan triangles do not tile the fan polygon'
        assert sorted(secw.keys()) == list(range(L)) and all(len(s) == 1 for s in secw.values()), 'w is not constant on the sectors'
        ws = [next(iter(secw[l])) for l in range(L)]
        assert ws[0] == (0, 0) and ws[L-1] == (0, 0), 'w != 0 on an edge sector'            # (Z3)
        k2 = max(x*x + y*y for (x, y) in ws); kbar2 = max(kbar2, k2)
        r2 = min(seg_dist2(c, fp[1+l], fp[2+l]) for l in range(L))
        for k in range(len(sides)):
            if k not in (v, prv[v]): r2 = min(r2, seg_dist2(c, *sides[k]))
        for k in (v, prv[v]):
            (ax, ay), (bx, by) = sides[k]; r2 = min(r2, Fraction((bx-ax)**2 + (by-ay)**2))
        R02.append(r2)
        ang = [math.degrees(math.atan2(D0[l][0]*D0[l+1][1] - D0[l][1]*D0[l+1][0], D0[l][0]*D0[l+1][0] + D0[l][1]*D0[l+1][1])) for l in range(L)]
        om = sum(ang); n = L - 2; g = math.radians(ang[0])
        print('  corner %d at (%g, %g): opening %.4f deg, %d sectors, edge sectors %.6f / %.6f deg, middle sectors %.6f .. %.6f deg, class-Z rings 0..%d, '
              's_0 = %.6g, s_J = %.6g' % (v, c[0]/S, c[1]/S, om, L, ang[0], ang[-1], min(ang[1:-1]), max(ang[1:-1]), jz, float(lam[0])*math.hypot(*D0[0])/S, float(lam[-1])*math.hypot(*D0[0])/S))
        print('    |w_l| on the middle sectors in [%.15f, %.15f];  kappa_{n,gamma} of the fan lemma for n = %d and the mean edge angle: %.15f ;  fan triangles: %d'
              % (min(math.sqrt(float(x*x+y*y)) for (x, y) in ws[1:-1]), math.sqrt(float(k2)), n, abs(math.sin(math.radians(om)))/(n*math.sin((math.radians(om) - math.radians(ang[0]+ang[-1]))/n)), len(fanT)))
    # common radius R0 (dyadic, R0^2 <= all bounds), disjointness of the corner disks
    rmin2 = min(R02); R0 = Fraction(isqrt((rmin2.numerator << 40)//rmin2.denominator), 1 << 20); assert R0*R0 <= rmin2 and R0 > 0
    for i in range(len(corners)):
        for j in range(i+1, len(corners)):
            ci_, cj_ = pts[corners[i]], pts[corners[j]]
            assert (ci_[0]-cj_[0])**2 + (ci_[1]-cj_[1])**2 >= (2*R0)**2, 'corner disks overlap'
    # (Z4), (Z5)
    iscorner = set(node_of[p] for p in pts)
    nlossy = 0
    for t, T in enumerate(tri):
        bt = any(onb[u] for u in T); hasc = any(u in iscorner for u in T); nz = w[t] != (0, 0)
        if bt and not hasc: assert not nz, 'triangle %d meets the boundary, contains no corner, and has w != 0' % t
        if nz and pas[t]:
            assert t in tips, 'lossy passive triangle %d is not a tip' % t
            nlossy += 1
        if nz and not bt: assert not pas[t], 'triangle %d does not meet the boundary but is passive' % t
        if t in tips and nz: assert pas[t]
    kb = isqrt((kbar2.numerator << 96)//kbar2.denominator) + 1
    print('RESULT: class Z verified exactly (Z1)-(Z5).  R0 = %.6f (grid units %d/2^%d);  kappa_bar = max |w| on the corner neighbourhoods <= %.12f ;  '
          'lossy passive triangles = %d tips;  boundary triangles without corner: w = 0 exactly' % (float(R0)/S, R0.numerator, 20, kb/2.0**48, nlossy))

if __name__ == '__main__':
    main()
