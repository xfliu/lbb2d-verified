#!/usr/bin/env python
"""
lbb2d_certify_lower.py -- rigorous LOWER bound for kappa (UPPER bound for the inf-sup constant beta) on a polygon
from ONE explicit holomorphic trial function, with Arb ball arithmetic (python-flint).

    kappa = sup_{f in A2_0} |int f^2| / int |f|^2 ,   beta^2 = (1-kappa)/2   (Costabel-Dauge; taken from the literature).

Trial function (all data exact):
    g(z) = sum_{k=1..deg} a_k ((z-z0)/r0)^k  +  sum_{corners v} sum_j c_{v,j} exp( s_j Log( rho_v (z - v) ) ),
    s_j = -1 + n_j/M  (n_j positive integers),  a_k, c_{v,j} binary64 numbers taken as exact dyadic rationals,
    z0, r0, rho_v rational; Log = principal branch; the cut of each corner term is checked to lie outside the
    closed polygon (except for the corner itself), so g is holomorphic in the polygon and square integrable.
The mean-zero function is f = g - mean(g).  With |Omega| the area and
    I1 = int g dA,  I2 = int g^2 dA,  N = int |g|^2 dA :
    int f^2 = I2 - I1^2/|Omega| ,   int |f|^2 = N - |I1|^2/|Omega|      (exact identities),
so   kappa >= |I2 - I1^2/|Omega|| / (N - |I1|^2/|Omega|).

Enclosures (Stokes' theorem on the polygon; corner singularities are integrable and the small-arc terms vanish):
    I1 = (i/2)  oint G dzbar                         G' = g  (explicit);  closed form through H, H'' = g
    I2 = (1/2i) oint (zbar - phi(z)) g(z)^2 dz       phi = polynomial with phi(v) = conj(v) at every vertex
    N  = (i/2)  oint G conj(g) dzbar
Every polygon edge is split at its midpoint; on the half edge from corner v, z = v + d u^M (d = half edge vector),
which turns all integrands into functions analytic in u on [0,1] (the negative powers of u cancel algebraically
and are never formed).  The integrals over u are enclosed by acb.integral (Arb's rigorous Gauss-Legendre scheme
with analyticity checks forwarded to Log).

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
}
DESCR = {'square': 'square [-1,1]^2', 'rect2x1': 'rectangle [0,2]x[0,1]', 'lshape': 'L-shape [-1,1]^2 minus [0,1]^2',
         'triangle': 'equilateral triangle with vertices -1, 1, i*sqrt(3)'}

def vfloat(dom):
    return [complex(x[0] + x[1]*3**0.5, y[0] + y[1]*3**0.5) for x, y in DOMAINS[dom]]

def qstr(q):
    q = Fraction(q); return f'{q.numerator}/{q.denominator}'

# ----------------------------------------------------------------------------------------------------
# floating-point trial function (not part of the proof)
# ----------------------------------------------------------------------------------------------------
def make_trial(domain, deg, n_list, M, out, rcond=1e-10, ng=16, U=300.0):
    import numpy as np, os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import lbb2d_polygon_pipeline as L
    V = np.array(vfloat(domain)); poly = L.Poly(V); assert np.allclose(poly.V, V)
    zq, wq, cid, off = L.ritz_quadrature(poly, ng=ng, U=U)
    cen = V.mean(); z0 = (Fraction(round(cen.real*8), 8), Fraction(round(cen.imag*8), 8))
    z0f = complex(float(z0[0]), float(z0[1])); r0 = Fraction(int(np.ceil(np.abs(V - z0f).max()*8)), 8)
    rho = []
    for v in range(poly.n):
        b = poly.t[v]*np.exp(1j*poly.omega[v]/2)                       # inward bisector direction
        rho.append((Fraction(round(b.real*8), 8), -Fraction(round(b.imag*8), 8)))     # rho_v = conj(rational bisector)
    cols = []; zeta = (zq - z0f)/float(r0)
    for k in range(1, deg+1): cols.append(zeta**k)
    for v in range(poly.n):
        rv = complex(float(rho[v][0]), float(rho[v][1]))
        lg = np.log(rv*np.where(cid == v, off, zq - V[v]))
        for n in n_list: cols.append(np.exp((n/M - 1.0)*lg))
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
    tr = dict(domain=domain, deg=deg, M=M, n_list=list(n_list), z0=[qstr(z0[0]), qstr(z0[1])], r0=qstr(r0),
              rho=[[qstr(a), qstr(b)] for a, b in rho], poly=[hx(x) for x in c[:deg]],
              corner=[[hx(x) for x in c[deg + v*len(n_list): deg + (v+1)*len(n_list)]] for v in range(poly.n)],
              float_check=dict(kappa_ritz_orthonormal=float(s_[0]), kappa_from_raw_coefficients=float(kap), rank=int(r.sum()), ndim=int(B.shape[1]),
                               max_abs_coefficient=float(np.abs(c).max()), I1=[I1.real, I1.imag], I2=[I2.real, I2.imag], N=float(N), area=float(W), nquad=int(len(zq))))
    json.dump(tr, open(out, 'w'), indent=1)
    print(f"TRIAL {domain}: deg {deg}, corner exponents -1 + n/{M}, n in {list(n_list)}; dimension {B.shape[1]} (numerical rank {int(r.sum())}); "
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
    V = [acb(A(x), A(y)) for x, y in DOMAINS[dom]]; nv = len(V)
    z0 = acb(arb(Q(trial['z0'][0])), arb(Q(trial['z0'][1]))); r0 = arb(Q(trial['r0']))
    rho = [acb(arb(Q(a)), arb(Q(b))) for a, b in trial['rho']]
    a = [cx(h) for h in trial['poly']]; c = [[cx(h) for h in row] for row in trial['corner']]
    assert len(a) == deg and len(c) == nv and all(len(r) == len(nl) for r in c)
    I = acb(0, 1); log = []
    def say(*x):
        s = ' '.join(str(t) for t in x); log.append(s)
        if verbose: print(s, flush=True)
    say(f'CERTIFY {dom} ({DESCR[dom]}); precision {prec} bits; polynomial degree {deg}; corner exponents -1 + n/{M}, n in {nl}; {deg + nv*len(nl)} coefficients')
    # ---- area (shoelace) and orientation
    area = sum(((V[k].conjugate()*V[(k+1) % nv]).imag for k in range(nv)), arb(0))/2
    assert area > 0, 'vertices must be counter-clockwise'
    # ---- the cut of every corner term misses the closed polygon minus the corner (rigorous sign tests)
    def sgn(x):                                                       # certified sign of a real ball: +1, -1, 0 (exactly zero) or None (undecided)
        return 1 if x > 0 else (-1 if x < 0 else (0 if x == 0 else None))
    for v in range(nv):
        for k in range(nv):
            p, q = rho[v]*(V[k]-V[v]), rho[v]*(V[(k+1) % nv]-V[v])
            if k == v or (k+1) % nv == v:                             # adjacent edge: the open ray from 0 through the other end point
                e = q if k == v else p
                ok = sgn(e.imag) in (1, -1) or (sgn(e.imag) == 0 and sgn(e.real) == 1)
            else:                                                     # other edge: the segment [p,q] must miss (-inf, 0]
                sp, sq = sgn(p.imag), sgn(q.imag)
                if sp is None or sq is None: ok = False
                elif sp*sq == 1: ok = True
                elif sp*sq == -1: ok = sgn(p.real - p.imag*(q.real-p.real)/(q.imag-p.imag)) == 1
                elif sp == 0 and sq != 0: ok = sgn(p.real) == 1
                elif sq == 0 and sp != 0: ok = sgn(q.real) == 1
                else: ok = sgn(p.real) == 1 and sgn(q.real) == 1
            assert ok, f'cut of corner {v} not certified to miss edge {k}'
    say('  branch cuts: certified outside the closed polygon for all corners')
    sj1 = [arb(Q(Fraction(n, M))) for n in nl]                       # s_j + 1 = n_j/M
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
    # ---- g and its antiderivative G without the terms of corner `skip`; conj=True gives the functions z -> conj(g(conj z)) etc.
    def rest(z, skip, analytic, conj=False):
        cj = (lambda x: x.conjugate()) if conj else (lambda x: x)
        zeta = (z - cj(z0))/r0; g = acb(0); G = acb(0); p = zeta
        for k in range(1, deg+1):
            g += cj(a[k-1])*p; p = p*zeta; G += cj(a[k-1])*p/(k+1)
        G = G*r0
        for w in range(nv):
            if w == skip: continue
            rw = cj(rho[w]); Wz = rw*(z - cj(V[w])); t = (Wz.log(analytic=analytic)/M).exp()
            for j, n in enumerate(nl):
                tn = t**n; g += cj(c[w][j])*tn/Wz; G += cj(c[w][j])*tn/(sj1[j]*rw)
        return g, G
    def Hval(k):                                                      # second antiderivative at vertex k (corner terms vanish at their own corner)
        z = V[k]; zeta = (z - z0)/r0; h = acb(0); p = zeta*zeta
        for kk in range(1, deg+1):
            p = p*zeta; h += a[kk-1]*p/((kk+1)*(kk+2))
        h = h*r0*r0
        for w in range(nv):
            if w == k: continue
            Wz = rho[w]*(z - V[w]); t = (Wz.log()/M).exp()
            for j, n in enumerate(nl): h += c[w][j]*(t**n)*Wz/(sj1[j]*(sj1[j]+1)*rho[w]*rho[w])
        return h
    Hv = [Hval(k) for k in range(nv)]
    I1 = acb(0)
    for k in range(nv):
        e = V[(k+1) % nv] - V[k]; I1 += (e.conjugate()/e)*(Hv[(k+1) % nv] - Hv[k])
    I1 = I1*I/2
    # ---- half-edge integrals
    tol = arb(2)**(-tol_bits); nev = [0]
    def half(v, x):
        d = (V[x] - V[v])/2; base = rho[v]*d; tb = (base.log()/M).exp()
        Ac = [c[v][j]*(tb**n)/base for j, n in enumerate(nl)]                       # c (rho d)^(s_j)
        Gc = [c[v][j]*(tb**n)/(sj1[j]*rho[v]) for j, n in enumerate(nl)]            # c (rho d)^(s_j+1) / ((s_j+1) rho)
        dc = d.conjugate(); vc = V[v].conjugate()
        def parts(u):
            uM = u**M; At = acb(0); Atc = acb(0); Gs = acb(0)
            for j, n in enumerate(nl):
                un1 = u**(n-1); At += Ac[j]*un1; Atc += Ac[j].conjugate()*un1; Gs += Gc[j]*un1*u
            return uM, At, Atc, Gs
        def f2(u, an):
            nev[0] += 1; uM, At, Atc, Gs = parts(u); z = V[v] + d*uM
            R, _ = rest(z, v, an); K = dc - d*psi(v, z)
            return d*M*K*(u*At*At + 2*uM*At*R + u**(2*M-1)*R*R)
        def fN(u, an):
            nev[0] += 1; uM, At, Atc, Gs = parts(u)
            _, Gr = rest(V[v] + d*uM, v, an); Rc, _ = rest(vc + dc*uM, v, an, conj=True)
            return dc*M*(Gs + Gr)*(Atc + u**(M-1)*Rc)
        def f1(u, an):
            nev[0] += 1; uM, At, Atc, Gs = parts(u)
            _, Gr = rest(V[v] + d*uM, v, an)
            return dc*M*u**(M-1)*(Gs + Gr)
        return [acb.integral(f, 0, 1, rel_tol=tol, abs_tol=tol, eval_limit=10**7, depth_limit=10**5) for f in (f2, fN, f1)]
    S2 = acb(0); SN = acb(0); S1 = acb(0)
    for v in range(nv):
        t0 = time.time(); n0 = nev[0]
        jp = half(v, (v+1) % nv); jm = half(v, (v-1) % nv)
        S2 += jp[0] - jm[0]; SN += jp[1] - jm[1]; S1 += jp[2] - jm[2]
        say(f'  corner {v}: two half edges integrated, {nev[0]-n0} integrand evaluations, {time.time()-t0:.1f} s; radii {max(float(x.rad()) for x in jp+jm):.2e}')
    I2 = S2/(2*I); N = SN*I/2; I1chk = S1*I/2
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
    say(f'  I1 = int g dA         {I1}')
    say(f'     (integrated)       {I1chk}')
    say(f'  I2 = int g^2 dA       {I2}')
    say(f'  N  = int |g|^2 dA     {N.real}   (imaginary part encloses 0, radius {float(N.imag.rad()):.1e})')
    if fc: say(f"  floating-point values of the same integrals (quadrature, not part of the proof): I1 {fc['I1']}, I2 {fc['I2']}, N {fc['N']}")
    say(f'  quotient enclosure    {kap}')
    say(f'  CERTIFIED  kappa >= {float(kl):.12f}   (exact rational {kl});   beta^2 <= {float(b2u):.12f};   beta <= {float(bu):.12f}')
    say(f'  total time {time.time()-t00:.1f} s, {nev[0]} integrand evaluations')
    res = dict(domain=dom, description=DESCR[dom], deg=deg, M=M, n_list=nl, ncoef=deg + nv*len(nl), prec_bits=prec, tol_bits=tol_bits,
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
    c = sub.add_parser('certify'); c.add_argument('--trial', required=True); c.add_argument('--out', required=True)
    c.add_argument('--prec', type=int, default=256); c.add_argument('--tol_bits', type=int, default=90)
    a = ap.parse_args(argv)
    if a.cmd == 'trial':
        make_trial(a.domain, a.deg, [int(x) for x in a.n.split(',')], a.M, a.out, rcond=a.rcond, ng=a.ng, U=a.U)
    else:
        certify(json.load(open(a.trial)), prec=a.prec, tol_bits=a.tol_bits, out=a.out)

if __name__ == '__main__':
    main(sys.argv[1:])
