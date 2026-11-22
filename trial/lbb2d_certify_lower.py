#!/usr/bin/env python
"""
lbb2d_certify_lower.py -- rigorous LOWER bound for kappa (UPPER bound for the inf-sup constant beta) on a polygon,
possibly with polygonal holes, from ONE explicit holomorphic trial function, with Arb ball arithmetic (python-flint).

    kappa = sup_{f in A2_0} |int f^2| / int |f|^2 ,   beta^2 = (1-kappa)/2   (Costabel-Dauge; taken from the literature).

Trial function (all data exact; a_k, b_k, c_{v,j} are binary64 numbers taken as exact dyadic rationals):
    g(z) = sum_{k=1..deg} a_k ((z-z0)/r0)^k  +  sum_{k=1..L} b_k ((z-zh)/r1)^(-k)  +  sum_{corners v} sum_j c_{v,j} g_{v,j}(z),
    g_{v,j} = d/dz exp( delta_j Log W_v(z) ),   delta_j = n_j/M  (n_j positive integers),   Log = principal branch,
    W_v(z) = rho_v (z - v)             corner of the outer boundary  (cut: a ray from v),
    W_v(z) = (z - v)/(z - c'_v)        corner of a hole              (cut: the segment [c'_v, v]),
so g_{v,j} ~ (z-v)^(-1+delta_j) at the corner.  z0, r0, zh, r1, rho_v, c'_v are rational.  It is checked with certified
sign tests that every ray misses the closed domain except for its corner, that every segment [c'_v, v] meets the
boundary only in v with c'_v strictly inside the (convex) hole, and that zh lies strictly inside the hole; hence g is
single valued and holomorphic in the domain and square integrable.  (Trial files of the first version, without holes,
store c_{v,j} as the coefficient of exp((delta_j - 1) Log W_v); they are still accepted and give the same function.)
The mean-zero function is f = g - mean(g).  With |Omega| the area and
    I1 = int g dA,  I2 = int g^2 dA,  N = int |g|^2 dA :
    int f^2 = I2 - I1^2/|Omega| ,   int |f|^2 = N - |I1|^2/|Omega|      (exact identities),
so   kappa >= |I2 - I1^2/|Omega|| / (N - |I1|^2/|Omega|).

Enclosures (Stokes' theorem; the boundary is oriented with the domain on its left, i.e. outer loop counter-clockwise,
holes clockwise; corner singularities are integrable and the small-arc terms vanish):
    I2 = (1/2i) oint (zbar - phi(z)) g(z)^2 dz       phi = polynomial with phi(v) = conj(v) at every vertex
    N  = (i/2)  oint Gt conj(g) dzbar                Gt = single-valued function with d/dz Gt = g:
    I1 = (i/2)  oint Gt dzbar                        Gt = G_s + b_1 r1 log|z - zh|^2,  G_s = explicit antiderivative of g - b_1 r1/(z - zh)
(the term 1/(z - zh) has no single-valued holomorphic antiderivative around the hole; log|z - zh|^2 is single valued, real
analytic away from zh and d/dz log|z - zh|^2 = 1/(z - zh)).  For polygons without holes I1 is also evaluated in closed
form through H, H'' = g, and the two enclosures must overlap.
Every edge is split at its midpoint; on the half edge from corner v, z = v + d u^M (d = half edge vector),
which turns all integrands into functions analytic in u on [0,1] (the negative powers of u cancel algebraically
and are never formed; conj(g) and log|z - zh|^2 are continued analytically from real u).  The integrals over u are
enclosed by acb.integral (Arb's rigorous Gauss-Legendre scheme with analyticity checks forwarded to Log).

Sub-commands
    trial    floating point: Rayleigh-Ritz in the raw basis, writes the exact trial function (JSON).   needs numpy
             and lbb2d_polygon_pipeline.py (quadrature only).  NOT part of the proof.
    certify  ball arithmetic: reads the JSON, encloses I1, I2, N, prints the certified bound.          needs python-flint
"""
import sys, json, time, argparse
from fractions import Fraction

S3 = 'sqrt3'
# vertices (counter-clockwise); each coordinate is (a, b) meaning a + b*sqrt(3) with rational a, b
DOMAINS = {
    'square':   [((-1, 0), (-1, 0)), ((1, 0), (-1, 0)), ((1, 0), (1, 0)), ((-1, 0), (1, 0))],
    'rect2x1':  [((0, 0), (0, 0)), ((2, 0), (0, 0)), ((2, 0), (1, 0)), ((0, 0), (1, 0))],
    'lshape':   [((-1, 0), (-1, 0)), ((1, 0), (-1, 0)), ((1, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (1, 0)), ((-1, 0), (1, 0))],
    'triangle': [((-1, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (0, 1))],
    # doubly connected: list of loops (outer loop counter-clockwise, hole clockwise)
    'square_hole': {'loops': [[((-1, 0), (-1, 0)), ((1, 0), (-1, 0)), ((1, 0), (1, 0)), ((-1, 0), (1, 0))],
                              [(('-1/2', 0), ('-1/2', 0)), (('-1/2', 0), ('1/2', 0)), (('1/2', 0), ('1/2', 0)), (('1/2', 0), ('-1/2', 0))]]},
}
DESCR = {'square': 'square [-1,1]^2', 'rect2x1': 'rectangle [0,2]x[0,1]', 'lshape': 'L-shape [-1,1]^2 minus [0,1]^2',
         'triangle': 'equilateral triangle with vertices -1, 1, i*sqrt(3)',
         'square_hole': 'square (-1,1)^2 minus the closed square [-1/2,1/2]^2'}

# rectangle family R_r = (0,1) x (0,r), scaled by 2: (0,2) x (0,2r) (added for the rectangle-family study)
for _r in ('1', '7/8', '3/4', '5/8', '9/16', '1/2', '3/8', '1/4'):
    _f = Fraction(_r); _h = str(2*_f); _k = 'rect_r%d_%d' % (_f.numerator, _f.denominator)
    DOMAINS[_k] = [((0, 0), (0, 0)), ((2, 0), (0, 0)), ((2, 0), (_h, 0)), ((0, 0), (_h, 0))]
    DESCR[_k] = 'rectangle [0,2]x[0,%s] (R_r with r = %s, scaled by 2)' % (_h, _r)

def loops_of(dom):
    d = DOMAINS[dom]; return d['loops'] if isinstance(d, dict) else [d]

def vfloat(dom):
    f = lambda c: float(Fraction(c[0])) + float(Fraction(c[1]))*3**0.5
    return [[complex(f(x), f(y)) for x, y in lp] for lp in loops_of(dom)]

def qstr(q):
    q = Fraction(q); return f'{q.numerator}/{q.denominator}'

# ----------------------------------------------------------------------------------------------------
# floating-point trial function (not part of the proof)
# ----------------------------------------------------------------------------------------------------
def make_trial(domain, deg, n_list, M, out, rcond=1e-10, ng=16, U=300.0, L=0):
    import numpy as np, os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import lbb2d_polygon_pipeline as P
    loops = vfloat(domain); V = np.concatenate([np.array(l) for l in loops]); poly = P.Poly(loops if len(loops) > 1 else loops[0]); assert np.allclose(poly.V, V)
    nout = len(loops[0]); holes = len(loops) > 1
    zq, wq, cid, off = P.ritz_quadrature(poly, ng=ng, U=U)
    cen = np.array(loops[0]).mean(); z0 = (Fraction(round(cen.real*8), 8), Fraction(round(cen.imag*8), 8))
    z0f = complex(float(z0[0]), float(z0[1])); r0 = Fraction(int(np.ceil(np.abs(V - z0f).max()*8)), 8)
    rho, cpr = [], []
    for v in range(poly.n):
        if v < nout:
            b = poly.t[v]*np.exp(1j*poly.omega[v]/2)                   # inward bisector direction
            rho.append((Fraction(round(b.real*8), 8), -Fraction(round(b.imag*8), 8))); cpr.append(None)    # rho_v = conj(rational bisector)
        else:
            assert len(loops) == 2, 'one hole only'
            hc = np.array(loops[1]).mean(); rho.append(None); cpr.append((Fraction(round(hc.real*8), 8), Fraction(round(hc.imag*8), 8)))
    cols = []; zeta = (zq - z0f)/float(r0)
    for k in range(1, deg+1): cols.append(zeta**k)
    zh = r1 = None
    if L > 0:
        assert holes, 'Laurent terms need a hole'
        hc = np.array(loops[1]).mean(); zh = (Fraction(round(hc.real*8), 8), Fraction(round(hc.imag*8), 8)); zhf = complex(float(zh[0]), float(zh[1]))
        r1 = Fraction(int(np.floor(np.abs(zq - zhf).min()*8)), 8); assert r1 > 0
        zl = float(r1)/(zq - zhf)
        for k in range(1, L+1): cols.append(zl**k)
    for v in range(poly.n):
        dz = np.where(cid == v, off, zq - V[v])
        if rho[v] is not None:
            rv = complex(float(rho[v][0]), float(rho[v][1])); lg = np.log(rv*dz); dlog = 1.0/dz           # W'/W
        else:
            cp = complex(float(cpr[v][0]), float(cpr[v][1])); lg = np.log(dz/(zq - cp)); dlog = (V[v] - cp)/(dz*(zq - cp))
        for n in n_list:
            cols.append((n/M)*np.exp((n/M)*lg)*dlog if holes else np.exp((n/M - 1.0)*lg))
    sw = np.sqrt(wq); W = wq.sum()
    B = np.array(cols).T*sw[:, None]                                   # columns times sqrt(weight): no overflow near the corner tips
    mean = (B*sw[:, None]).sum(axis=0)/W
    Bw = B - mean[None, :]*sw[:, None]
    sc = np.linalg.norm(Bw, axis=0)
    U, S, Vh = np.linalg.svd(Bw/sc[None, :], full_matrices=False)
    r = S > rcond*S[0]; Ur = U[:, r]
    Sm = Ur.T @ Ur
    s_ = np.linalg.svd(Sm, compute_uv=False)
    # maximiser of Re(y^T S y) over unit y (real form; also correct when the top Takagi value is degenerate)
    ev, evec = np.linalg.eigh(np.block([[Sm.real, -Sm.imag], [-Sm.imag, -Sm.real]])); nn = Sm.shape[0]
    y = evec[:nn, -1] + 1j*evec[nn:, -1]
    c = (Vh[r].conj().T @ (y/S[r]))/sc                                  # raw coefficients (binary64 = exact dyadic rationals)
    g = B @ c                                                           # sqrt(weight) * g at the quadrature nodes
    I1, I2, N = (sw*g).sum(), (g*g).sum(), (np.abs(g)**2).sum()
    kap = abs(I2 - I1**2/W)/(N - abs(I1)**2/W)
    hx = lambda x: [float(x.real).hex(), float(x.imag).hex()]
    nc0 = deg + L
    tr = dict(domain=domain, deg=deg, M=M, n_list=list(n_list), z0=[qstr(z0[0]), qstr(z0[1])], r0=qstr(r0),
              rho=[[qstr(a[0]), qstr(a[1])] if a is not None else None for a in rho], poly=[hx(x) for x in c[:deg]],
              corner=[[hx(x) for x in c[nc0 + v*len(n_list): nc0 + (v+1)*len(n_list)]] for v in range(poly.n)],
              float_check=dict(kappa_ritz_orthonormal=float(s_[0]), kappa_from_raw_coefficients=float(kap), rank=int(r.sum()), ndim=int(B.shape[1]),
                               max_abs_coefficient=float(np.abs(c).max()), I1=[I1.real, I1.imag], I2=[I2.real, I2.imag], N=float(N), area=float(W), nquad=int(len(zq))))
    if holes:
        tr.update(format='antiderivative', L=L, laurent=[hx(x) for x in c[deg:deg+L]],
                  zh=[qstr(zh[0]), qstr(zh[1])] if zh is not None else None, r1=qstr(r1) if r1 is not None else None,
                  cprime=[[qstr(a[0]), qstr(a[1])] if a is not None else None for a in cpr])
    json.dump(tr, open(out, 'w'), indent=1)
    print(f"TRIAL {domain}: deg {deg}, Laurent terms {L}, corner exponents -1 + n/{M}, n in {list(n_list)}; dimension {B.shape[1]} (numerical rank {int(r.sum())}); "
          f"kappa (float, orthonormal basis) {s_[0]:.10f}; from the stored raw coefficients {kap:.10f}; max |coefficient| {np.abs(c).max():.3e}")
    return tr

# ----------------------------------------------------------------------------------------------------
# certified evaluation
# ----------------------------------------------------------------------------------------------------
def certify(trial, prec=256, tol_bits=90, out=None, verbose=True):
    from flint import acb, arb, fmpq, ctx
    t00 = time.time(); ctx.prec = prec
    dom = trial['domain']; M = int(trial['M']); nl = [int(n) for n in trial['n_list']]; deg = int(trial['deg'])
    assert all(n >= 1 for n in nl) and M >= 1
    Q = lambda s: fmpq(Fraction(s).numerator, Fraction(s).denominator)
    def A(c):                                                         # coordinate a + b*sqrt(3) as a ball
        return arb(Q(c[0])) + arb(Q(c[1]))*arb(3).sqrt()
    def cx(h):                                                        # exact complex number from two hex floats
        return acb(arb(Q(Fraction(float.fromhex(h[0])))), arb(Q(Fraction(float.fromhex(h[1])))))
    qc = lambda p: acb(arb(Q(p[0])), arb(Q(p[1])))                    # exact complex rational
    loops = loops_of(dom); V = []; nxt = []; prv = []; loop_of = []
    for i, lp in enumerate(loops):
        o = len(V); n = len(lp); V += [acb(A(x), A(y)) for x, y in lp]
        nxt += [o + (k+1) % n for k in range(n)]; prv += [o + (k-1) % n for k in range(n)]; loop_of += [i]*n
    nv = len(V); holes = len(loops) > 1
    newfmt = trial.get('format') == 'antiderivative'; assert newfmt or not holes
    z0 = qc(trial['z0']); r0 = arb(Q(trial['r0']))
    rho = [qc(p) if p is not None else None for p in trial['rho']]
    cpr = [qc(p) if p is not None else None for p in trial.get('cprime', [None]*nv)]
    L = int(trial.get('L', 0)); b = [cx(h) for h in trial.get('laurent', [])]; assert len(b) == L
    zh = qc(trial['zh']) if L else None; r1 = arb(Q(trial['r1'])) if L else None
    a = [cx(h) for h in trial['poly']]; c = [[cx(h) for h in row] for row in trial['corner']]
    assert len(a) == deg and len(c) == nv and all(len(r) == len(nl) for r in c)
    assert all((rho[v] is None) != (cpr[v] is None) for v in range(nv)) and all((cpr[v] is not None) == (loop_of[v] > 0) for v in range(nv))
    dl = [arb(Q(Fraction(n, M))) for n in nl]                         # delta_j = n_j/M
    # coefficient of exp(delta_j Log W_v) in the antiderivative
    cG = [[c[v][j] if newfmt else c[v][j]/(dl[j]*rho[v]) for j in range(len(nl))] for v in range(nv)]
    I = acb(0, 1); log = []
    def say(*x):
        s = ' '.join(str(t) for t in x); log.append(s)
        if verbose: print(s, flush=True)
    ncoef = deg + L + nv*len(nl)
    say(f'CERTIFY {dom} ({DESCR[dom]}); precision {prec} bits; polynomial degree {deg}; Laurent terms {L}; corner exponents -1 + n/{M}, n in {nl}; {ncoef} coefficients')
    def sgn(x):                                                       # certified sign of a real ball: +1, -1, 0 (exactly zero) or None (undecided)
        return 1 if x > 0 else (-1 if x < 0 else (0 if x == 0 else None))
    cross = lambda p, q: (p.conjugate()*q).imag                       # > 0: q is to the left of the direction p
    # ---- geometry: orientation, area (shoelace over all loops), holes strictly inside the convex outer loop
    la = [sum(((V[k].conjugate()*V[nxt[k]]).imag for k in range(nv) if loop_of[k] == i), arb(0))/2 for i in range(len(loops))]
    assert la[0] > 0 and all(x < 0 for x in la[1:]), 'outer loop must be counter-clockwise, holes clockwise'
    area = sum(la, arb(0)); assert area > 0
    if holes:
        out_e = [k for k in range(nv) if loop_of[k] == 0]
        assert all(sgn(cross(V[nxt[k]] - V[k], V[nxt[nxt[k]]] - V[nxt[k]])) == 1 for k in out_e), 'outer loop not certified convex'
        for i in range(1, len(loops)):
            he = [k for k in range(nv) if loop_of[k] == i]
            assert all(sgn(cross(V[nxt[k]] - V[k], V[nxt[nxt[k]]] - V[nxt[k]])) == -1 for k in he), 'hole not certified convex'
            assert all(sgn(cross(V[nxt[k]] - V[k], V[w] - V[k])) == 1 for k in out_e for w in he), 'hole not certified inside the outer loop'
        assert len(loops) == 2, 'one hole only'
        def in_hole(p):                                               # strictly inside the convex hole (loop 1, clockwise)
            return all(sgn(cross(V[nxt[k]] - V[k], p - V[k])) == -1 for k in range(nv) if loop_of[k] == 1)
        say('  geometry: outer loop convex and counter-clockwise, hole convex, clockwise and strictly inside (certified)')
    # ---- branch cuts
    for v in range(nv):
        if rho[v] is not None:                                        # ray: rho_v (z - v) in (-inf, 0]; it must miss every edge except at v
            for k in range(nv):
                p, q = rho[v]*(V[k]-V[v]), rho[v]*(V[nxt[k]]-V[v])
                if k == v or nxt[k] == v:                             # adjacent edge: the open ray from 0 through the other end point
                    e = q if k == v else p
                    ok = sgn(e.imag) in (1, -1) or (sgn(e.imag) == 0 and sgn(e.real) == 1)
                else:                                                 # other edge: the segment [p,q] must miss (-inf, 0]
                    sp, sq = sgn(p.imag), sgn(q.imag)
                    if sp is None or sq is None: ok = False
                    elif sp*sq == 1: ok = True
                    elif sp*sq == -1: ok = sgn(p.real - p.imag*(q.real-p.real)/(q.imag-p.imag)) == 1
                    elif sp == 0 and sq != 0: ok = sgn(p.real) == 1
                    elif sq == 0 and sp != 0: ok = sgn(q.real) == 1
                    else: ok = sgn(p.real) == 1 and sgn(q.real) == 1
                assert ok, f'cut of corner {v} not certified to miss edge {k}'
        else:                                                         # segment [c', v]: c' strictly inside the hole, the segment meets the boundary only in v
            cp = cpr[v]; assert in_hole(cp), f"c' of corner {v} not certified inside the hole"
            for k in range(nv):
                p, q = V[k], V[nxt[k]]
                if k == v or nxt[k] == v:                             # adjacent edge: c' strictly off its line, so the segment meets the line only in v
                    ok = sgn(cross(q - p, cp - p)) in (1, -1)
                else:                                                 # other edge: p, q strictly on one side of line(c', v) or c', v strictly on one side of line(p, q)
                    s1, s2 = sgn(cross(V[v] - cp, p - cp)), sgn(cross(V[v] - cp, q - cp))
                    s3, s4 = sgn(cross(q - p, cp - p)), sgn(cross(q - p, V[v] - p))
                    ok = (s1 is not None and s1 == s2 and s1 != 0) or (s3 is not None and s3 == s4 and s3 != 0)
                assert ok, f'cut of hole corner {v} not certified to miss edge {k}'
    if L: assert in_hole(zh), 'centre of the Laurent terms not certified inside the hole'
    say('  branch cuts: certified outside the closed domain (except for the corner itself) for all corners'
        + ('; centre of the Laurent terms certified strictly inside the hole' if L else ''))
    # ---- Newton form of phi (phi(v_k) = conj(v_k)) with first node v:  phi(z) - conj(v) = (z - v) psi_v(z)
    def newton(order):
        xs = [V[k] for k in order]; dd = [x.conjugate() for x in xs]; n = len(xs)
        for j in range(1, n):
            for i in range(n-1, j-1, -1): dd[i] = (dd[i]-dd[i-1])/(xs[i]-xs[i-j])
        return xs, dd
    def psi(v, z):
        xs, dd = NEWT[v]; r = dd[-1]
        for i in range(len(xs)-2, 0, -1): r = r*(z - xs[i]) + dd[i]
        return r
    NEWT = [newton([v] + [k for k in range(nv) if k != v]) for v in range(nv)]
    # ---- g and Gt (d/dz Gt = g) without the terms of corner `skip`; conj=True gives z -> conj(g(conj z)).
    #      zc is the analytic continuation of conj(z) from the edge (only needed for the log|z - zh|^2 term of Gt).
    def rest(z, skip, analytic, conj=False, zc=None):
        cj = (lambda x: x.conjugate()) if conj else (lambda x: x)
        zeta = (z - cj(z0))/r0; g = acb(0); G = acb(0); p = zeta
        for k in range(1, deg+1):
            g += cj(a[k-1])*p; p = p*zeta; G += cj(a[k-1])*p/(k+1)
        G = G*r0
        if L:
            zi = r1/(z - cj(zh)); p = zi; GL = acb(0)                 # zi = ((z - zh)/r1)^(-1)
            g += cj(b[0])*p
            if zc is not None: G += b[0]*r1*((z - zh)*(zc - zh.conjugate())).log(analytic=analytic)
            for k in range(2, L+1):
                GL += cj(b[k-1])*p/(1-k); p = p*zi; g += cj(b[k-1])*p
            G += GL*r1
        for w in range(nv):
            if w == skip: continue
            if rho[w] is not None:
                rw = cj(rho[w]); Wz = rw*(z - cj(V[w])); dlog = 1/(z - cj(V[w]))
            else:
                cp = cj(cpr[w]); Wz = (z - cj(V[w]))/(z - cp); dlog = (cj(V[w]) - cp)/((z - cj(V[w]))*(z - cp))      # W'/W
            t = (Wz.log(analytic=analytic)/M).exp()
            for j, n in enumerate(nl):
                tn = cj(cG[w][j])*t**n; G += tn; g += dl[j]*tn*dlog
        return g, G
    I1 = None
    if not holes:                                                     # closed form of I1 through H, H'' = g
        def Hval(k):                                                  # second antiderivative at vertex k (corner terms vanish at their own corner)
            z = V[k]; zeta = (z - z0)/r0; h = acb(0); p = zeta*zeta
            for kk in range(1, deg+1):
                p = p*zeta; h += a[kk-1]*p/((kk+1)*(kk+2))
            h = h*r0*r0
            for w in range(nv):
                if w == k: continue
                Wz = rho[w]*(z - V[w]); t = (Wz.log()/M).exp()
                for j, n in enumerate(nl): h += cG[w][j]*(t**n)*Wz/((dl[j]+1)*rho[w])
            return h
        Hv = [Hval(k) for k in range(nv)]
        I1 = acb(0)
        for k in range(nv):
            e = V[nxt[k]] - V[k]; I1 += (e.conjugate()/e)*(Hv[nxt[k]] - Hv[k])
        I1 = I1*I/2
    # ---- half-edge integrals.  On the half edge z = v + d u^M:  W_v = u^M What(u), What = rho d  or  (d/(v-c'))/(1 + q u^M), q = d/(v-c'),
    #      exp(delta Log W_v) = u^n B (1 + q u^M)^(-delta),  B = exp(delta Log(rho d)) or exp(delta Log q)   (|q| < 1 is checked),
    #      d/dz exp(delta Log W_v) = u^(n-M) delta B (1 + q u^M)^(-delta-1) / d.
    tol = arb(2)**(-tol_bits); nev = [0]
    def half(v, x):
        d = (V[x] - V[v])/2
        if rho[v] is not None: base = rho[v]*d; q = None
        else:
            base = d/(V[v] - cpr[v]); q = base
            assert abs(q) < 1, 'half edge too long for the hole-corner expansion'
            assert not (base.imag.contains(0) and not base.real > 0), 'half edge on the cut'
        tb = (base.log()/M).exp()
        Gc = [cG[v][j]*tb**n for j, n in enumerate(nl)]                             # cG B_j
        Ac = [dl[j]*Gc[j]/d for j in range(len(nl))]                                # cG delta_j B_j / d
        dc = d.conjugate(); vc = V[v].conjugate(); qcj = q.conjugate() if q is not None else None
        def parts(u):
            uM = u**M; At = acb(0); Atc = acb(0); Gs = acb(0)
            if q is not None:
                lq = (1 + q*uM).log(analytic=True); lqc = (1 + qcj*uM).log(analytic=True)
            for j, n in enumerate(nl):
                un1 = u**(n-1)
                if q is None:
                    At += Ac[j]*un1; Atc += Ac[j].conjugate()*un1; Gs += Gc[j]*un1*u
                else:
                    e = (-dl[j]*lq).exp(); ec = (-dl[j]*lqc).exp()
                    At += Ac[j]*un1*e/(1 + q*uM); Atc += Ac[j].conjugate()*un1*ec/(1 + qcj*uM); Gs += Gc[j]*un1*u*e
            return uM, At, Atc, Gs
        def f2(u, an):
            nev[0] += 1; uM, At, Atc, Gs = parts(u); z = V[v] + d*uM
            R, _ = rest(z, v, an); K = dc - d*psi(v, z)
            return d*M*K*(u*At*At + 2*uM*At*R + u**(2*M-1)*R*R)
        def fN(u, an):
            nev[0] += 1; uM, At, Atc, Gs = parts(u)
            _, Gr = rest(V[v] + d*uM, v, an, zc=vc + dc*uM); Rc, _ = rest(vc + dc*uM, v, an, conj=True)
            return dc*M*(Gs + Gr)*(Atc + u**(M-1)*Rc)
        def f1(u, an):
            nev[0] += 1; uM, At, Atc, Gs = parts(u)
            _, Gr = rest(V[v] + d*uM, v, an, zc=vc + dc*uM)
            return dc*M*u**(M-1)*(Gs + Gr)
        return [acb.integral(f, 0, 1, rel_tol=tol, abs_tol=tol, eval_limit=10**7, depth_limit=10**5) for f in (f2, fN, f1)]
    S2 = acb(0); SN = acb(0); S1 = acb(0)
    for v in range(nv):
        t0 = time.time(); n0 = nev[0]
        jp = half(v, nxt[v]); jm = half(v, prv[v])
        S2 += jp[0] - jm[0]; SN += jp[1] - jm[1]; S1 += jp[2] - jm[2]
        say(f'  corner {v}: two half edges integrated, {nev[0]-n0} integrand evaluations, {time.time()-t0:.1f} s; radii {max(float(x.rad()) for x in jp+jm):.2e}')
    I2 = S2/(2*I); N = SN*I/2; I1chk = S1*I/2
    if I1 is None: I1 = I1chk
    assert all(x.is_finite() for x in (I1, I2, N, I1chk)), 'non-finite enclosure'
    assert I1.overlaps(I1chk), 'closed form and integrated value of I1 do not overlap'
    assert N.imag.contains(0), 'N must be real'
    num = I2 - I1*I1/area; den = N.real - (I1.real*I1.real + I1.imag*I1.imag)/area
    assert den > 0, 'denominator not certified positive'
    kap = abs(num)/den                                                # arb ball enclosing |int f^2| / int |f|^2
    # ---- certified decimal bounds:  kappa_low < enclosure of the quotient,  beta_up^2 >= (1-kappa_low)/2  (exact rationals)
    kl = Fraction(int(float(kap.mid())*10**12) - 3, 10**12)
    assert kap > arb(Q(kl)), 'decimal lower bound not certified'
    import math
    bu = Fraction(math.isqrt(int((1-kl)/2*10**24)) + 1, 10**12); assert bu*bu >= (1-kl)/2
    b2u = (1-kl)/2
    fc = trial.get('float_check', {})
    say(f'  area                  {area}')
    say(f'  I1 = int g dA         {I1}' + ('' if not holes else '   (integrated; no closed form with holes)'))
    if not holes: say(f'     (integrated)       {I1chk}')
    say(f'  I2 = int g^2 dA       {I2}')
    say(f'  N  = int |g|^2 dA     {N.real}   (imaginary part encloses 0, radius {float(N.imag.rad()):.1e})')
    if fc: say(f"  floating-point values of the same integrals (quadrature, not part of the proof): I1 {fc['I1']}, I2 {fc['I2']}, N {fc['N']}")
    say(f'  quotient enclosure    {kap}')
    say(f'  CERTIFIED  kappa >= {float(kl):.12f}   (exact rational {kl});   beta^2 <= {float(b2u):.12f};   beta <= {float(bu):.12f}')
    say(f'  total time {time.time()-t00:.1f} s, {nev[0]} integrand evaluations')
    res = dict(domain=dom, description=DESCR[dom], deg=deg, L=L, M=M, n_list=nl, ncoef=ncoef, prec_bits=prec, tol_bits=tol_bits,
               kappa_low=float(kl), kappa_low_exact=qstr(kl), beta2_up=float(b2u), beta_up=float(bu), beta_up_exact=qstr(bu),
               quotient_mid=float(kap.mid()), quotient_rad=float(kap.rad()), kappa_float_trial=fc.get('kappa_from_raw_coefficients'),
               I1=[float(I1.real.mid()), float(I1.imag.mid())], I2=[float(I2.real.mid()), float(I2.imag.mid())], N=float(N.real.mid()),
               rad_I1=float(I1.rad()), rad_I2=float(I2.rad()), rad_N=float(N.rad()), n_eval=nev[0], runtime_s=time.time()-t00, log=log)
    if out: json.dump(res, open(out, 'w'), indent=1)
    return res

def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    t = sub.add_parser('trial'); t.add_argument('--domain', required=True); t.add_argument('--deg', type=int, default=12)
    t.add_argument('--M', type=int, default=20); t.add_argument('--n', default='1,2,4,6,10,14,18'); t.add_argument('--out', required=True)
    t.add_argument('--rcond', type=float, default=1e-10); t.add_argument('--ng', type=int, default=16); t.add_argument('--U', type=float, default=300.0)
    t.add_argument('--L', type=int, default=0, help='number of Laurent terms (domains with a hole)')
    c = sub.add_parser('certify'); c.add_argument('--trial', required=True); c.add_argument('--out', required=True)
    c.add_argument('--prec', type=int, default=256); c.add_argument('--tol_bits', type=int, default=90)
    a = ap.parse_args(argv)
    if a.cmd == 'trial':
        make_trial(a.domain, a.deg, [int(x) for x in a.n.split(',')], a.M, a.out, rcond=a.rcond, ng=a.ng, U=a.U, L=a.L)
    else:
        certify(json.load(open(a.trial)), prec=a.prec, tol_bits=a.tol_bits, out=a.out)

if __name__ == '__main__':
    main(sys.argv[1:])
