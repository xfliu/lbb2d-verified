#!/usr/bin/env python3
"""
Trial-pair (Rayleigh-Ritz) lower bounds for kappa = upper bounds for the inf-sup constant beta in 3D.

Admissible pairs F=(h,g): grad h = curl g, div g = 0.  kappa >= (|h|^2-|g|^2)/(|h|^2+|g|^2) for int h = 0,
beta <= sqrt((1-kappa)/2).

Parts
  exact   : exact (rational) basis of admissible polynomial pairs by Cauchy-Kovalevskaya extension in x3,
            exact verification of the PDEs and of the dimension count 2(d+1)(d+2);
            exact evaluation of the quotient of a rational polynomial pair on a union of boxes.
  float   : Rayleigh-Ritz in an orthonormal Legendre basis (null space of the constraint matrix by SVD),
            symmetry classes of spec section 7; enrichment by extruded 2D holomorphic functions
            (graded Gauss quadrature, floating point).
Only numpy and the standard library are used.
"""
import sys, json, math, time, itertools, argparse
from fractions import Fraction as Fr
from math import comb, isqrt, gcd
import numpy as np


# =====================================================================================================
#                                           EXACT PART
# =====================================================================================================

def d2(p, ax):
    """derivative of a bivariate polynomial dict {(i,j):c} w.r.t. variable ax (0 or 1)"""
    q = {}
    for (i, j), c in p.items():
        if ax == 0 and i > 0:
            q[(i - 1, j)] = q.get((i - 1, j), 0) + c * i
        if ax == 1 and j > 0:
            q[(i, j - 1)] = q.get((i, j - 1), 0) + c * j
    return q

def padd(p, q, s=1):
    r = dict(p)
    for k, c in q.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c != 0}

def ck_A(F):
    """tangential operator of  d3 F = A F  (F = (h,g1,g2,g3) bivariate dicts):
       d3 h = d1 g2 - d2 g1 ; d3 g1 = d2 h + d1 g3 ; d3 g2 = d2 g3 - d1 h ; d3 g3 = -d1 g1 - d2 g2"""
    h, g1, g2, g3 = F
    return [padd(d2(g2, 0), d2(g1, 1), -1),
            padd(d2(h, 1), d2(g3, 0)),
            padd(d2(g3, 1), d2(h, 0), -1),
            padd({k: -c for k, c in d2(g1, 0).items()}, d2(g2, 1), -1)]

def ck_extend(trace):
    """Cauchy-Kovalevskaya extension F = sum_n x3^n/n! A^n F0 of a polynomial trace on x3 = 0.
       trace: 4 dicts {(i,j):Fraction}.  Returns 4 dicts {(i,j,k):Fraction}."""
    out = [dict() for _ in range(4)]
    cur = [dict(t) for t in trace]
    n = 0
    fact = Fr(1)
    while any(cur):
        for c in range(4):
            for (i, j), v in cur[c].items():
                out[c][(i, j, n)] = v / fact
        cur = ck_A(cur)
        n += 1
        fact *= n
    return out

def d3(p, ax):
    q = {}
    for key, c in p.items():
        if key[ax] > 0:
            k2 = list(key); k2[ax] -= 1; k2 = tuple(k2)
            q[k2] = q.get(k2, 0) + c * key[ax]
    return q

def pde_residuals(F):
    """exact residuals of grad h - curl g (3 comps) and div g; all must be the zero polynomial"""
    h, g1, g2, g3 = F
    r1 = padd(padd(d3(h, 0), d3(g3, 1), -1), d3(g2, 2))
    r2 = padd(padd(d3(h, 1), d3(g1, 2), -1), d3(g3, 0))
    r3 = padd(padd(d3(h, 2), d3(g2, 0), -1), d3(g1, 1))
    r4 = padd(padd(d3(g1, 0), d3(g2, 1)), d3(g3, 2))
    return [r1, r2, r3, r4]

def is_admissible_exact(F):
    return all(len(r) == 0 for r in pde_residuals(F))

def exact_basis_degree(k):
    """exact basis of homogeneous admissible pairs of degree k: CK extensions of (e_c x1^i x2^(k-i))"""
    B = []
    for c in range(4):
        for i in range(k + 1):
            tr = [dict() for _ in range(4)]
            tr[c][(i, k - i)] = Fr(1)
            B.append(ck_extend(tr))
    return B

def monos3(k):
    return [(i, j, k - i - j) for i in range(k + 1) for j in range(k + 1 - i)]

def constraint_matrix_int(k):
    """integer matrix of (grad h - curl g, div g) on homogeneous 4-vectors of degree k (monomial basis)"""
    cols = monos3(k); rows = monos3(k - 1)
    ci = {m: n for n, m in enumerate(cols)}; ri = {m: n for n, m in enumerate(rows)}
    nc, nr = len(cols), len(rows)
    D = np.zeros((4 * nr, 4 * nc), dtype=object)
    # (eq, comp, axis, sign)
    terms = [(0, 0, 0, 1), (0, 3, 1, -1), (0, 2, 2, 1),
             (1, 0, 1, 1), (1, 1, 2, -1), (1, 3, 0, 1),
             (2, 0, 2, 1), (2, 2, 0, -1), (2, 1, 1, 1),
             (3, 1, 0, 1), (3, 2, 1, 1), (3, 3, 2, 1)]
    for (e, c, ax, sg) in terms:
        for m in cols:
            if m[ax] > 0:
                m2 = list(m); m2[ax] -= 1
                D[e * nr + ri[tuple(m2)], c * nc + ci[m]] += sg * m[ax]
    return D

def rank_mod_p(D, p=2147483629):
    A = np.array(D % p, dtype=np.int64)
    m, n = A.shape
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i, c] % p != 0:
                piv = i; break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        nz = np.nonzero(A[:, c])[0]
        nz = nz[nz != r]
        if len(nz):
            A[nz] = (A[nz] - A[nz, c][:, None] * A[r][None, :]) % p
        r += 1
        if r == m:
            break
    return r

def rank_exact(D):
    """exact rank over Q by fraction Gaussian elimination (small matrices only)"""
    A = [[Fr(int(x)) for x in row] for row in D]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pr = A[r]; pv = pr[c]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                f = A[i][c] / pv
                ai = A[i]
                for j in range(c, n):
                    if pr[j] != 0:
                        ai[j] -= f * pr[j]
        r += 1
        if r == m:
            break
    return r

def verify_dimension(dmax, exact_upto=6):
    """For each degree k<=dmax: (i) the 4(k+1) CK elements satisfy the PDEs exactly and are independent
       (distinct traces) => dim >= 4(k+1); (ii) rank of the constraint matrix modulo a prime is a lower bound
       of the rational rank => dim <= 4 C(k+2,2) - rank_p.  Equality proves dim = 4(k+1).
       For k <= exact_upto the rational rank is also computed directly."""
    rows = []
    total = 0
    for k in range(dmax + 1):
        B = exact_basis_degree(k)
        ok_pde = all(is_admissible_exact(F) for F in B)
        # independence: the traces on x3=0 are distinct unit monomial vectors
        traces = set()
        for F in B:
            t = tuple(sorted((c, key[:2]) for c in range(4) for key in F[c] if key[2] == 0))
            traces.add(t)
        ok_ind = (len(traces) == 4 * (k + 1)) and all(len(t) == 1 for t in traces)
        ncol = 4 * comb(k + 2, 2)
        if k == 0:
            rp = 0; rq = 0
        else:
            D = constraint_matrix_int(k)
            rp = rank_mod_p(D)
            rq = rank_exact(D) if k <= exact_upto else None
        upper = ncol - rp
        lower = 4 * (k + 1) if (ok_pde and ok_ind) else None
        total += 4 * (k + 1)
        rows.append(dict(degree=k, n_unknowns=ncol, rank_mod_p=rp, rank_rational=rq,
                         nullity_upper_bound=upper, n_ck_elements=len(B), ck_pde_exact=ok_pde,
                         ck_independent=ok_ind, dim_proved=(lower == upper),
                         dim=4 * (k + 1), cumulative_dim=total, formula_2_dp1_dp2=2 * (k + 1) * (k + 2)))
    return rows

# ---------------- exact quotient of a rational polynomial pair on a union of boxes -------------------

def _lcm(a, b):
    return a * b // gcd(a, b)

def exact_forms(F, boxes):
    """F: 4 dicts {(i,j,k):Fraction} (coordinates y); boxes: list of ((lo1,hi1),(lo2,hi2),(lo3,hi3)) Fractions.
       Returns exact (int h^2, int |g|^2, int h, volume)."""
    deg = max((sum(k) for c in range(4) for k in F[c]), default=0)
    ints = []
    for c in range(4):
        keys = list(F[c].keys())
        Dc = 1
        for k in keys:
            Dc = _lcm(Dc, F[c][k].denominator)
        nums = [int(F[c][k] * Dc) for k in keys]
        ints.append((keys, nums, Dc))
    H = Fr(0); G = Fr(0); Ih = Fr(0); vol = Fr(0)
    for box in boxes:
        tabs = []; lam = []
        for ax in range(3):
            lo, hi = box[ax]
            mom = [(hi ** (n + 1) - lo ** (n + 1)) / (n + 1) for n in range(2 * deg + 1)]
            L = 1
            for m in mom:
                L = _lcm(L, m.denominator)
            tabs.append([int(m * L) for m in mom]); lam.append(L)
        LL = lam[0] * lam[1] * lam[2]
        t1, t2, t3 = tabs
        vol += Fr(t1[0] * t2[0] * t3[0], LL)
        for c in range(4):
            keys, nums, Dc = ints[c]
            n = len(keys)
            S = 0
            for a in range(n):
                ka = keys[a]; na = nums[a]
                if na == 0:
                    continue
                # diagonal
                S += na * na * t1[2 * ka[0]] * t2[2 * ka[1]] * t3[2 * ka[2]]
                acc = 0
                for b in range(a + 1, n):
                    kb = keys[b]
                    acc += nums[b] * t1[ka[0] + kb[0]] * t2[ka[1] + kb[1]] * t3[ka[2] + kb[2]]
                S += 2 * na * acc
            val = Fr(S, Dc * Dc * LL)
            if c == 0:
                H += val
                Ih += Fr(sum(nums[a] * t1[keys[a][0]] * t2[keys[a][1]] * t3[keys[a][2]] for a in range(n)), Dc * LL)
            else:
                G += val
    return H, G, Ih, vol

def floor_dec(q, nd=12):
    s = 10 ** nd
    return Fr((q.numerator * s) // q.denominator, s)

def ceil_dec(q, nd=12):
    s = 10 ** nd
    return Fr(-((-q.numerator * s) // q.denominator), s)

def sqrt_up(t, nd=12):
    """rational upper bound, with nd decimals, of sqrt(t), t >= 0 rational"""
    s = 10 ** (2 * nd)
    a, b = t.numerator * s, t.denominator
    m = isqrt(a // b)
    while m * m * b < a:
        m += 1
    return Fr(m, 10 ** nd)

def dec_str(q, nd=12):
    """exact decimal string of a rational with denominator 10^nd"""
    s = 10 ** nd
    v = q * s
    assert v.denominator == 1
    v = int(v); sign = '-' if v < 0 else ''; v = abs(v)
    return f"{sign}{v // s}.{v % s:0{nd}d}"

def legendre_coeffs(nmax):
    """exact monomial coefficients of P_0..P_nmax"""
    P = [[Fr(1)], [Fr(0), Fr(1)]]
    for n in range(1, nmax):
        a = [Fr(0)] + [Fr(2 * n + 1, n + 1) * c for c in P[n]]
        b = [Fr(n, n + 1) * c for c in P[n - 1]] + [Fr(0), Fr(0)]
        P.append([x - y for x, y in zip(a, b)])
    return P[:nmax + 1]

def legendre_scales(idx, Lfr):
    """float factors s_alpha with  p_alpha (orthonormal) = s_alpha * P_alpha (unnormalised Legendre product)"""
    Lf = [float(x) for x in Lfr]
    return np.array([math.sqrt((2 * a[0] + 1) / (2 * Lf[0])) * math.sqrt((2 * a[1] + 1) / (2 * Lf[1]))
                     * math.sqrt((2 * a[2] + 1) / (2 * Lf[2])) for I in idx for a in I])

def exact_residual(v, idx, ridx, Lfr):
    """exact residual of (grad h - curl g, div g) for the polynomial 4-vector with rational coefficients v in the
       unnormalised Legendre product basis P_a(y1/L1)P_b(y2/L2)P_c(y3/L3); d/dy P_n(y/L) = (1/L) sum_k (2k+1) P_k(y/L),
       k = n-1, n-3, ...  Returns a list of 4 dicts {beta: Fraction} (coefficients w.r.t. the same kind of basis)."""
    coff = np.cumsum([0] + [len(I) for I in idx])
    res = [dict() for _ in range(4)]
    for (e, c, ax, sg) in TERMS:
        re_ = res[e]
        for n, a in enumerate(idx[c]):
            val = v[coff[c] + n]
            if val == 0:
                continue
            for k in range(a[ax] - 1, -1, -2):
                b = list(a); b[ax] = k; b = tuple(b)
                re_[b] = re_.get(b, 0) + sg * (2 * k + 1) * val / Lfr[ax]
    return res

def refine_rational(u, idx, ridx, Lfr, pinv, iters=3):
    """u: float vector (orthonormal Legendre basis) nearly in the null space of the constraint matrix D.
       Returns rational unnormalised coefficients v whose exact constraint residual has been reduced by iterative
       refinement (exact rational residual, floating-point correction with the pseudo-inverse of D)."""
    sc = legendre_scales(idx, Lfr)
    scr = legendre_scales(ridx, Lfr)
    roff = np.cumsum([0] + [len(I) for I in ridx])
    v = [Fr(float(x)) for x in (u * sc)]
    hist = []
    for it in range(iters + 1):
        res = exact_residual(v, idx, ridx, Lfr)
        rho = np.zeros(roff[-1])
        for e in range(4):
            for n, b in enumerate(ridx[e]):
                val = res[e].get(b, 0)
                if val != 0:
                    rho[roff[e] + n] = float(val)
        rho = rho / scr                                   # coefficients w.r.t. the orthonormal basis
        hist.append(float(np.linalg.norm(rho)))
        if it == iters or pinv is None or hist[-1] == 0.0:
            break
        du = -pinv(rho)
        dv = du * sc
        v = [x + Fr(float(y)) for x, y in zip(v, dv)]
    return v, hist

def exact_certificate(u, idx, Lfr, boxes_y, bits=96, ridx=None, pinv=None):
    """u: float coefficient vector (orthonormal Legendre basis on the bounding box, comps concatenated),
       idx: 4 index lists, Lfr: half lengths (Fractions), boxes_y: boxes in centred coordinates (Fractions).
       0. (optional) iterative refinement of the constraint residual with exact rational residuals;
       1. trace on y3 = 0 of the polynomial, converted exactly to monomials and rounded to a dyadic grid;
       2. exact CK extension => exactly admissible rational pair; exact PDE check;
       3. exact integrals; mean of h removed exactly.
       Returns dict with exact quotient etc.  Only steps 1-3 matter for the validity of the bound."""
    dmax = max(sum(a) for I in idx for a in I)
    P = legendre_coeffs(dmax)
    if ridx is not None:
        vv, hist = refine_rational(u, idx, ridx, Lfr, pinv)
    else:
        vv = [Fr(float(x)) for x in (u * legendre_scales(idx, Lfr))]; hist = []
    trace = [dict() for _ in range(4)]
    pos = 0
    for c in range(4):
        for a in idx[c]:
            val = vv[pos]; pos += 1
            if a[2] % 2 == 1 or val == 0:
                continue
            v = val * P[a[2]][0]
            for i, ci in enumerate(P[a[0]]):
                if ci == 0:
                    continue
                for j, cj in enumerate(P[a[1]]):
                    if cj == 0:
                        continue
                    key = (i, j)
                    trace[c][key] = trace[c].get(key, 0) + v * ci * cj / (Lfr[0] ** i * Lfr[1] ** j)
    mx = max((abs(v) for t in trace for v in t.values()), default=Fr(1))
    # dyadic grid 2^-q with 2^-q <= mx * 2^-bits
    q = bits - (mx.numerator.bit_length() - mx.denominator.bit_length()) + 1
    scale = Fr(2) ** q
    tr_r = []
    for t in trace:
        tr = {}
        for k, v in t.items():
            r = Fr(round(v * scale)) / scale
            if r != 0:
                tr[k] = r
        tr_r.append(tr)
    F = ck_extend(tr_r)
    adm = is_admissible_exact(F)
    H, G, Ih, vol = exact_forms(F, boxes_y)
    H0 = H - Ih * Ih / vol            # h replaced by h - mean(h): exact mean zero
    quot = (H0 - G) / (H0 + G)
    kap_lo = floor_dec(quot)
    beta_up = sqrt_up((1 - kap_lo) / 2)
    return dict(admissible_exact=adm, quotient=quot, kappa_lower=kap_lo, beta_upper=beta_up,
                trace=tr_r, mean_h=Ih / vol, dyadic_exponent=q, refinement_residuals=hist,
                n_trace_coeffs=sum(len(t) for t in tr_r))

def trace_to_json(tr):
    return [{f"{i},{j}": f"{v.numerator}/{v.denominator}" for (i, j), v in t.items()} for t in tr]

def trace_from_json(js):
    out = []
    for t in js:
        d = {}
        for k, v in t.items():
            i, j = k.split(','); n, m = v.split('/')
            d[(int(i), int(j))] = Fr(int(n), int(m))
        out.append(d)
    return out

def verify_certificate(cert):
    """recompute the exact quotient from a stored certificate (rational trace + domain boxes)"""
    tr = trace_from_json(cert['trace'])
    boxes = [tuple((Fr(a), Fr(b)) for a, b in box) for box in cert['boxes_centred']]
    F = ck_extend(tr)
    adm = is_admissible_exact(F)
    H, G, Ih, vol = exact_forms(F, boxes)
    H0 = H - Ih * Ih / vol
    quot = (H0 - G) / (H0 + G)
    return adm, quot

# =====================================================================================================
#                                     FLOATING-POINT RITZ (polynomials)
# =====================================================================================================

DOMAINS = {
    # centre and half lengths of the bounding box, boxes in ORIGINAL coordinates, symmetric axes
    'cube':    dict(centre=(Fr(0), Fr(0), Fr(0)), L=(Fr(1), Fr(1), Fr(1)),
                    boxes=[((-1, 1), (-1, 1), (-1, 1))], symaxes=(True, True, True), isbox=True),
    'box211':  dict(centre=(Fr(1), Fr(1, 2), Fr(1, 2)), L=(Fr(1), Fr(1, 2), Fr(1, 2)),
                    boxes=[((0, 2), (0, 1), (0, 1))], symaxes=(True, True, True), isbox=True),
    'lprism':  dict(centre=(Fr(0), Fr(0), Fr(1, 2)), L=(Fr(1), Fr(1), Fr(1, 2)),
                    boxes=[((-1, 0), (-1, 1), (0, 1)), ((0, 1), (-1, 0), (0, 1))],
                    symaxes=(False, False, True), isbox=False),
    'fichera': dict(centre=(Fr(0), Fr(0), Fr(0)), L=(Fr(1), Fr(1), Fr(1)),
                    boxes=[((-1, 0), (-1, 1), (-1, 1)), ((0, 1), (-1, 0), (-1, 1)), ((0, 1), (0, 1), (-1, 0))],
                    symaxes=(False, False, False), isbox=False),
}

def domain_classes(name):
    sa = DOMAINS[name]['symaxes']
    opts = [(0, 1) if s else (None,) for s in sa]
    return list(itertools.product(*opts))

def boxes_centred(name):
    dom = DOMAINS[name]
    return [tuple((Fr(lo) - dom['centre'][ax], Fr(hi) - dom['centre'][ax]) for ax, (lo, hi) in enumerate(box))
            for box in dom['boxes']]

def comp_parities(sym):
    """parity (0 even, 1 odd, None free) of h,g1,g2,g3 in each coordinate, class sym (spec section 7)"""
    par = []
    par.append(tuple(None if s is None else 1 - s for s in sym))
    for j in range(3):
        par.append(tuple(None if s is None else (s ^ (1 if i == j else 0)) for i, s in enumerate(sym)))
    return par

def eq_parities(sym):
    ph = comp_parities(sym)[0]
    out = []
    for i in range(3):
        out.append(tuple(None if p is None else (p ^ (1 if k == i else 0)) for k, p in enumerate(ph)))
    out.append(tuple(sym))
    return out

def index_set(d, par):
    out = []
    for a in range(d + 1):
        if par[0] is not None and a % 2 != par[0]:
            continue
        for b in range(d + 1 - a):
            if par[1] is not None and b % 2 != par[1]:
                continue
            for c in range(d + 1 - a - b):
                if par[2] is not None and c % 2 != par[2]:
                    continue
                out.append((a, b, c))
    return out

def class_dim(d, sym):
    """dimension of the class: number of trace monomials on x3=0 of the components even in x3"""
    n = 0
    for par in comp_parities(sym):
        if par[2] == 1:
            continue
        for i in range(d + 1):
            if par[0] is not None and i % 2 != par[0]:
                continue
            for j in range(d + 1 - i):
                if par[1] is not None and j % 2 != par[1]:
                    continue
                n += 1
    return n

TERMS = [(0, 0, 0, 1), (0, 3, 1, -1), (0, 2, 2, 1),
         (1, 0, 1, 1), (1, 1, 2, -1), (1, 3, 0, 1),
         (2, 0, 2, 1), (2, 2, 0, -1), (2, 1, 1, 1),
         (3, 1, 0, 1), (3, 2, 1, 1), (3, 3, 2, 1)]   # (equation, component, axis, sign)

def constraint_matrix_legendre(d, L, sym):
    """matrix of (grad h - curl g, div g) in the orthonormal Legendre basis of the box prod(-L_i,L_i)"""
    idx = [index_set(d, p) for p in comp_parities(sym)]
    ridx = [index_set(d - 1, p) for p in eq_parities(sym)]
    coff = np.cumsum([0] + [len(I) for I in idx]); roff = np.cumsum([0] + [len(I) for I in ridx])
    rmap = [{a: n for n, a in enumerate(I)} for I in ridx]
    D = np.zeros((roff[-1], coff[-1]))
    sq = np.sqrt(2 * np.arange(d + 2) + 1.0)
    for (e, c, ax, sg) in TERMS:
        for n, a in enumerate(idx[c]):
            for k in range(a[ax] - 1, -1, -2):
                b = list(a); b[ax] = k
                D[roff[e] + rmap[e][tuple(b)], coff[c] + n] += sg * sq[a[ax]] * sq[k] / L[ax]
    return D, idx, coff, ridx

def null_space(D, expected):
    n = D.shape[1]
    if D.shape[0] == 0 or not np.any(D):
        if n != expected:
            raise RuntimeError(f"null space dimension {n} != expected {expected}")
        return np.eye(n), dict(n_unknowns=n, nullity=n, expected=expected, smallest_kept_sv=None,
                               largest_dropped_sv=0.0, sv_max=0.0, pinv=None)
    U, s, Vt = np.linalg.svd(D, full_matrices=True)
    sfull = np.concatenate([s, np.zeros(n - len(s))])
    tol = 1e-9 * s[0]
    rank = int(np.sum(sfull > tol))
    nul = n - rank
    info = dict(n_unknowns=n, nullity=nul, expected=expected, smallest_kept_sv=float(sfull[rank - 1]),
                largest_dropped_sv=float(sfull[rank]) if rank < n else 0.0, sv_max=float(s[0]))
    if nul != expected:
        raise RuntimeError(f"null space dimension {nul} != expected {expected}: {info}")
    Ur = U[:, :rank].copy(); Vr = Vt[:rank].T.copy(); sr = s[:rank].copy()
    info['pinv'] = lambda rho: Vr @ ((Ur.T @ rho) / sr)
    return Vt[rank:].T.copy(), info

def leg_orthonormal(nmax, x, L):
    """values of the orthonormal Legendre polynomials on (-L,L) at points x: array (nmax+1, len(x))"""
    xi = np.asarray(x) / L
    P = np.zeros((nmax + 1, len(xi)))
    P[0] = 1.0
    if nmax >= 1:
        P[1] = xi
    for n in range(1, nmax):
        P[n + 1] = ((2 * n + 1) * xi * P[n] - n * P[n - 1]) / (n + 1)
    return P * np.sqrt((2 * np.arange(nmax + 1) + 1) / (2 * L))[:, None]

def domain_1d_grams(name, d):
    """per box and axis: 1D Gram matrices and 1D integrals of the orthonormal bounding-box Legendre polynomials"""
    dom = DOMAINS[name]
    out = []
    xg, wg = np.polynomial.legendre.leggauss(d + 2)
    for box in boxes_centred(name):
        g = []; m = []
        for ax in range(3):
            lo, hi = float(box[ax][0]), float(box[ax][1])
            x = 0.5 * (hi - lo) * xg + 0.5 * (hi + lo); w = 0.5 * (hi - lo) * wg
            P = leg_orthonormal(d, x, float(dom['L'][ax]))
            g.append((P * w) @ P.T); m.append(P @ w)
        out.append((g, m))
    return out

def gram_block(I, J, grams):
    A = np.array(I); B = np.array(J)
    G = np.zeros((len(I), len(J)))
    for (g, m) in grams:
        G += g[0][np.ix_(A[:, 0], B[:, 0])] * g[1][np.ix_(A[:, 1], B[:, 1])] * g[2][np.ix_(A[:, 2], B[:, 2])]
    return G

def poly_space(name, d, sym):
    """orthonormal (in L2 of the bounding box) basis Z of admissible polynomial pairs of degree <= d in class sym,
       and the matrices of the two quadratic forms on the domain: M = |h|^2+|g|^2, N = |h|^2-|g|^2,
       plus the vector of integrals of h."""
    dom = DOMAINS[name]
    L = [float(x) for x in dom['L']]
    D, idx, coff, ridx = constraint_matrix_legendre(d, L, sym)
    Z, info = null_space(D, class_dim(d, sym))
    pinv = info.pop('pinv')
    nh = coff[1]
    if dom['isbox']:
        Zh = Z[:nh]
        N = 2 * Zh.T @ Zh - np.eye(Z.shape[1])           # Z^T J Z, with Z^T Z = I
        M = np.eye(Z.shape[1])
        mu = np.zeros(Z.shape[1])
        if (0, 0, 0) in idx[0]:
            vol = 8 * L[0] * L[1] * L[2]
            mu = Z[idx[0].index((0, 0, 0))] * math.sqrt(vol)
        GZ = None
    else:
        grams = domain_1d_grams(name, d)
        M = np.zeros((Z.shape[1],) * 2); N = np.zeros_like(M)
        for c in range(4):
            Zc = Z[coff[c]:coff[c + 1]]
            Gc = gram_block(idx[c], idx[c], grams)
            T = Zc.T @ Gc @ Zc
            M += T; N += T if c == 0 else -T
        A = np.array(idx[0])
        q = np.zeros(len(idx[0]))
        for (g, m) in grams:
            q += m[0][A[:, 0]] * m[1][A[:, 1]] * m[2][A[:, 2]]
        mu = Z[:nh].T @ q
    return dict(Z=Z, idx=idx, coff=coff, M=M, N=N, mu=mu, info=info, ridx=ridx, pinv=pinv)

def top_eig(M, N, mu, isbox, rtol=1e-11):
    """largest eigenpair of N v = lam M v on the subspace mu.v = 0 (mean-zero pairs)"""
    n = M.shape[0]
    if np.linalg.norm(mu) > 1e-12:
        # orthonormal basis of mu-perp
        U, s, Vt = np.linalg.svd(mu[None, :], full_matrices=True)
        T = Vt[1:].T
    else:
        T = np.eye(n)
    if T.shape[1] == 0:
        return None, None, 1.0, np.zeros(0)
    M0 = T.T @ M @ T; N0 = T.T @ N @ T
    M0 = 0.5 * (M0 + M0.T); N0 = 0.5 * (N0 + N0.T)
    if isbox:
        w, V = np.linalg.eigh(N0)
        cond = 1.0
    else:
        em, Em = np.linalg.eigh(M0)
        keep = em > rtol * em[-1]
        W = Em[:, keep] / np.sqrt(em[keep])
        w, V = np.linalg.eigh(W.T @ N0 @ W)
        V = W @ V
        cond = float(em[-1] / em[keep][0])
    v = T @ V[:, -1]
    return float(w[-1]), v, cond, w

def run_poly(name, dlist, exact_for=None, log=print, only_classes=None):
    """polynomial Rayleigh-Ritz for every symmetry class; exact certificate for degrees in exact_for
       (best class only unless exact_all)"""
    dom = DOMAINS[name]
    res = []
    for d in dlist:
        t0 = time.time()
        best = None
        for sym in domain_classes(name):
            if class_dim(d, sym) == 0 or (only_classes and sym not in only_classes):
                continue
            ps = poly_space(name, d, sym)
            lam, v, cond, w = top_eig(ps['M'], ps['N'], ps['mu'], dom['isbox'])
            if lam is None:
                continue
            u = ps['Z'] @ v
            row = dict(domain=name, d=d, sym=[s for s in sym], dim=int(ps['Z'].shape[1]),
                       ritz_float=lam, second_float=float(w[-2]) if len(w) > 1 else None,
                       condM=cond, sv_gap=[ps['info']['smallest_kept_sv'], ps['info']['largest_dropped_sv']])
            res.append(row)
            if best is None or lam > best[0]:
                best = (lam, sym, u, ps['idx'], row, ps['ridx'], ps['pinv'])
            log(f"[{name}] d={d:2d} class={sym} dim={row['dim']:5d} ritz={lam:.12f} second={row['second_float']} condM={cond:.2e}")
        if exact_for and d in exact_for:
            lam, sym, u, idx, row, ridx, pinv = best
            cert = exact_certificate(u, idx, dom['L'], boxes_centred(name), ridx=ridx, pinv=pinv)
            row['exact'] = dict(admissible_exact=cert['admissible_exact'],
                                kappa_lower_exact=dec_str(cert['kappa_lower']),
                                beta_upper_exact=dec_str(cert['beta_upper']),
                                quotient_float_of_exact=float(cert['quotient']),
                                quotient_minus_ritz=float(cert['quotient']) - lam,
                                n_trace_coeffs=cert['n_trace_coeffs'], dyadic_exponent=cert['dyadic_exponent'],
                                mean_h=float(cert['mean_h']), refinement_residuals=cert['refinement_residuals'],
                                quotient_num_den_digits=[len(str(cert['quotient'].numerator)), len(str(cert['quotient'].denominator))])
            row['_cert'] = dict(domain=name, d=d, sym=[s for s in sym], centre=[str(c) for c in dom['centre']],
                                boxes_centred=[[[str(a), str(b)] for a, b in box] for box in boxes_centred(name)],
                                trace=trace_to_json(cert['trace']),
                                kappa_lower_exact=dec_str(cert['kappa_lower']), beta_upper_exact=dec_str(cert['beta_upper']))
            log(f"[{name}] d={d} EXACT: admissible={cert['admissible_exact']} kappa>={dec_str(cert['kappa_lower'])} "
                f"beta<={dec_str(cert['beta_upper'])}  (exact-float diff {row['exact']['quotient_minus_ritz']:.2e})")
        log(f"[{name}] d={d} done in {time.time()-t0:.1f}s")
    return res


# =====================================================================================================
#      ENRICHMENT BY EXTRUDED 2D HOLOMORPHIC FUNCTIONS  f(x_a + i x_b)  (box domains, floating point)
#      (a,b,c) cyclic;  h = Re f,  g = Im f * e_c   (then grad h = curl g, div g = 0)
# =====================================================================================================

def graded_rule(L, sigma, K, p):
    """composite Gauss-Legendre rule on (0,L) in s = distance to the end point:
       panels [L sigma^(k+1), L sigma^k], k=0..K-1, and [0, L sigma^K], p points each. Returns (s, w)."""
    xg, wg = np.polynomial.legendre.leggauss(p)
    br = [L * sigma ** k for k in range(K + 1)] + [0.0]
    S = []; W = []
    for k in range(K + 1):
        hi, lo = br[k], br[k + 1]
        S.append(0.5 * (hi - lo) * xg + 0.5 * (hi + lo)); W.append(0.5 * (hi - lo) * wg)
    return np.concatenate(S), np.concatenate(W)

def f_eval(spec, da, db, La, Lb):
    """holomorphic function singular at the corner c0=(La,Lb) of the cross-section; da,db = distances to the
       corner along the two axes (z - c0 = -(da + i db)).  Branch cuts run from the corner outwards."""
    z = da + 1j * db                                    # = -(z - c0), argument in [0, pi/2]
    if spec['kind'] == 'mobius':                        # ((z-c0)/(z-c'))^(-1+delta), c' = c0 + rho*min(La,Lb)*(1+i)
        r = spec['rho'] * min(La, Lb)
        w = z / (z + r * (1 + 1j))
        return np.exp((-1.0 + spec['delta']) * np.log(w))
    if spec['kind'] == 'power':                         # (z-c0)^lam, cut along the outward diagonal
        eta = np.exp(-0.25j * np.pi) * z
        return np.exp(spec['lam'] * np.log(eta))
    raise ValueError(spec)

PHASES = [1.0, 1j]

def default_specs(which):
    sp = []
    if which in ('mobius', 'both'):
        for rho in (0.5, 2.0):
            for delta in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.75, 0.9):
                sp.append(dict(kind='mobius', delta=delta, rho=rho))
    if which in ('power', 'both'):
        for lam in (-0.9, -0.8, -0.7, -0.6, -0.5, -0.4, -0.3, -0.2, -0.1, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9):
            sp.append(dict(kind='power', lam=lam))
    return sp

def build_axis(c, sym, specs, L, rules, d, idx, coff):
    """class-projected extruded functions along axis c (requires sym[c]==1) on the quadrant grid, with
       Gram matrices, Legendre coefficient vectors, marginals of h and means."""
    a, b = (c + 1) % 3, (c + 2) % 3
    La, Lb, Lc = L[a], L[b], L[c]
    sa, wa = rules[a]; sb, wb = rules[b]
    sgh = ((-1.0) ** (1 - sym[a]), (-1.0) ** (1 - sym[b]))      # parity signs of h in x_a, x_b
    sgv = ((-1.0) ** sym[a], (-1.0) ** sym[b])                  # parity signs of g_c
    H = []; V = []; labels = []
    Wq = wa[:, None] * wb[None, :]
    for spec in specs:
        fs = {}
        for ea in (1, -1):
            for eb in (1, -1):
                da = sa if ea > 0 else 2 * La - sa
                db = sb if eb > 0 else 2 * Lb - sb
                fs[(ea, eb)] = f_eval(spec, da[:, None], db[None, :], La, Lb)
        for ph in PHASES:
            h = np.zeros((len(sa), len(sb))); v = np.zeros_like(h)
            for (ea, eb), f in fs.items():
                g = ph * f
                h += (sgh[0] if ea < 0 else 1.0) * (sgh[1] if eb < 0 else 1.0) * g.real
                v += (sgv[0] if ea < 0 else 1.0) * (sgv[1] if eb < 0 else 1.0) * g.imag
            h *= 0.25; v *= 0.25
            nrm2 = 2 * Lc * 4 * np.sum(Wq * (h * h + v * v))
            if nrm2 < 1e-24:
                continue
            H.append(h / math.sqrt(nrm2)); V.append(v / math.sqrt(nrm2))
            labels.append(dict(axis=c, phase='1' if ph == 1.0 else 'i', **spec))
    nE = len(H)
    H = np.array(H).reshape(nE, -1); V = np.array(V).reshape(nE, -1)
    w = Wq.reshape(-1)
    GH = 2 * Lc * 4 * (H * w) @ H.T; GV = 2 * Lc * 4 * (V * w) @ V.T
    # Legendre coefficient vectors (L2 projection onto the polynomial 4-vector space, unknown ordering)
    xa = La - sa; xb = Lb - sb
    Pa = leg_orthonormal(d, xa, La) * wa; Pb = leg_orthonormal(d, xb, Lb) * wb
    Hm = H.reshape(nE, len(sa), len(sb)); Vm = V.reshape(nE, len(sa), len(sb))
    mh = 4 * np.einsum('ia,eab,jb->eij', Pa, Hm, Pb, optimize=True)
    mv = 4 * np.einsum('ia,eab,jb->eij', Pa, Vm, Pb, optimize=True)
    m = np.zeros((coff[-1], nE))
    fac = math.sqrt(2 * Lc)
    for comp, mom in ((0, mh), (1 + c, mv)):
        for n, al in enumerate(idx[comp]):
            if al[c] == 0:
                m[coff[comp] + n] = fac * mom[:, al[a], al[b]]
    # marginals of h (full-range integrals over one cross-section coordinate)
    marg = {}
    if sym[a] == 1:
        marg[b] = 2 * np.einsum('a,eab->eb', wa, Hm)      # function of x_b
    if sym[b] == 1:
        marg[a] = 2 * np.einsum('b,eab->ea', wb, Hm)      # function of x_a
    mean = 2 * Lc * 4 * H @ w
    return dict(c=c, nE=nE, GH=GH, GV=GV, m=m, marg=marg, mean=mean, labels=labels)

def whitened_top(M, N, mu, rtol):
    n = M.shape[0]
    if np.linalg.norm(mu) > 1e-12:
        U, sv, Vt = np.linalg.svd(mu[None, :], full_matrices=True)
        T = Vt[1:].T
    else:
        T = np.eye(n)
    M0 = T.T @ M @ T; N0 = T.T @ N @ T
    M0 = 0.5 * (M0 + M0.T); N0 = 0.5 * (N0 + N0.T)
    em, Em = np.linalg.eigh(M0)
    keep = em > rtol * em[-1]
    Wm = Em[:, keep] / np.sqrt(em[keep])
    A = Wm.T @ N0 @ Wm
    w, V = np.linalg.eigh(0.5 * (A + A.T))
    return float(w[-1]), int(keep.sum()), float(em[0] / em[-1]), T @ (Wm @ V[:, -1])

def enriched_ritz(name, d, sym, which, quad, rtols=(1e-8, 1e-10, 1e-12), axes=None):
    """Ritz value of polynomials (degree <= d, class sym) + extruded singular functions along all axes c with
       sym[c]==1 (or the given subset). Floating point."""
    dom = DOMAINS[name]
    assert dom['isbox']
    L = [float(x) for x in dom['L']]
    ps = poly_space(name, d, sym)
    Z, idx, coff = ps['Z'], ps['idx'], ps['coff']
    nb = Z.shape[1]
    rules = [graded_rule(L[i], quad['sigma'], quad['K'], quad['p']) for i in range(3)]
    specs = default_specs(which)
    ax = [c for c in range(3) if sym[c] == 1 and (axes is None or c in axes)]
    if not ax or not specs:
        lam, v, cond, w = top_eig(ps['M'], ps['N'], ps['mu'], True)
        return dict(ritz={}, poly_only=lam, nE=0, nb=nb)
    data = [build_axis(c, sym, specs, L, rules, d, idx, coff) for c in ax]
    nE = sum(dd['nE'] for dd in data)
    off = np.cumsum([0] + [dd['nE'] for dd in data])
    GM = np.zeros((nE, nE)); GN = np.zeros((nE, nE)); mE = np.zeros((coff[-1], nE)); muE = np.zeros(nE)
    for i, di in enumerate(data):
        sl = slice(off[i], off[i + 1])
        GM[sl, sl] = di['GH'] + di['GV']; GN[sl, sl] = di['GH'] - di['GV']
        mE[:, sl] = di['m']; muE[sl] = di['mean']
        for j, dj in enumerate(data):
            if j <= i:
                continue
            e = 3 - di['c'] - dj['c']                     # shared coordinate
            se, we = rules[e]
            X = 2 * (di['marg'][e] * we) @ dj['marg'][e].T      # int h_i h_j  (g parts are orthogonal vectors)
            sj = slice(off[j], off[j + 1])
            GM[sl, sj] = X; GM[sj, sl] = X.T; GN[sl, sj] = X; GN[sj, sl] = X.T
    nh = coff[1]
    CM = Z.T @ mE
    CN = Z[:nh].T @ mE[:nh] - Z[nh:].T @ mE[nh:]
    M = np.block([[np.eye(nb), CM], [CM.T, GM]])
    N = np.block([[ps['N'], CN], [CN.T, GN]])
    mu = np.concatenate([ps['mu'], muE])
    lam0, v, cond, w = top_eig(ps['M'], ps['N'], ps['mu'], True)
    out = dict(poly_only=lam0, nE=nE, nb=nb, ritz={}, kept={})
    for rt in rtols:
        lam, kept, cnd, vec = whitened_top(M, N, mu, rt)
        out['ritz'][f"{rt:g}"] = lam; out['kept'][f"{rt:g}"] = kept; out['min_over_max_eig_M'] = cnd
    # singular functions alone (no 3D polynomials): the "2D-type" trial space extruded along the axes
    lamE, keptE, cE, _ = whitened_top(GM, GN, muE, 1e-10)
    out['singular_only'] = lamE
    return out

# ---------------------------- pure 2D reference problem on the cross-section --------------------------

def ritz_2d(La, Lb, d2, s2, which, quad, rtol=1e-10):
    """2D Rayleigh-Ritz on the rectangle (-La,La)x(-Lb,Lb): holomorphic polynomials of degree <= d2 (class s2 =
       (s_a,s_b), h has parities (1-s_a,1-s_b), g has (s_a,s_b)) + the same singular functions. Floating point."""
    ph = (1 - s2[0], 1 - s2[1]); pv = (s2[0], s2[1])
    def iset(dd, par):
        return [(i, j) for i in range(dd + 1) if i % 2 == par[0] for j in range(dd + 1 - i) if j % 2 == par[1]]
    Ih, Iv = iset(d2, ph), iset(d2, pv)
    R1, R2 = iset(d2 - 1, (ph[0] ^ 1, ph[1])), iset(d2 - 1, (ph[0], ph[1] ^ 1))   # d_a h - d_b v ; d_b h + d_a v
    r1 = {a: n for n, a in enumerate(R1)}; r2 = {a: n for n, a in enumerate(R2)}
    D = np.zeros((len(R1) + len(R2), len(Ih) + len(Iv)))
    sq = np.sqrt(2 * np.arange(d2 + 2) + 1.0); LL = (La, Lb)
    def add(row_map, roff, col, al, ax, sg):
        for k in range(al[ax] - 1, -1, -2):
            be = list(al); be[ax] = k
            D[roff + row_map[tuple(be)], col] += sg * sq[al[ax]] * sq[k] / LL[ax]
    for n, al in enumerate(Ih):
        add(r1, 0, n, al, 0, 1.0); add(r2, len(R1), n, al, 1, 1.0)
    for n, al in enumerate(Iv):
        add(r1, 0, len(Ih) + n, al, 1, -1.0); add(r2, len(R1), len(Ih) + n, al, 0, 1.0)
    expected = sum(1 for n in range(d2 + 1) if n % 2 == (ph[0] + ph[1]) % 2)
    Z, info = null_space(D, expected)
    info.pop('pinv', None)
    nb = Z.shape[1]; nh = len(Ih)
    Nz = Z[:nh].T @ Z[:nh] - Z[nh:].T @ Z[nh:]
    muZ = np.zeros(nb)
    if (0, 0) in Ih:
        muZ = Z[Ih.index((0, 0))] * math.sqrt(4 * La * Lb)
    lam_poly = None
    if nb > (1 if np.linalg.norm(muZ) > 1e-12 else 0):
        lam_poly = whitened_top(np.eye(nb), Nz, muZ, rtol)[0]
    specs = default_specs(which)
    if not specs:
        return dict(poly_only=lam_poly, ritz=None, nb=nb, nE=0)
    sa, wa = graded_rule(La, quad['sigma'], quad['K'], quad['p']); sb, wb = graded_rule(Lb, quad['sigma'], quad['K'], quad['p'])
    sgh = ((-1.0) ** ph[0], (-1.0) ** ph[1]); sgv = ((-1.0) ** pv[0], (-1.0) ** pv[1])
    Wq = wa[:, None] * wb[None, :]
    H = []; V = []
    for spec in specs:
        fs = {}
        for ea in (1, -1):
            for eb in (1, -1):
                da = sa if ea > 0 else 2 * La - sa; db = sb if eb > 0 else 2 * Lb - sb
                fs[(ea, eb)] = f_eval(spec, da[:, None], db[None, :], La, Lb)
        for phs in PHASES:
            h = np.zeros(Wq.shape); v = np.zeros(Wq.shape)
            for (ea, eb), f in fs.items():
                g = phs * f
                h += (sgh[0] if ea < 0 else 1.0) * (sgh[1] if eb < 0 else 1.0) * g.real
                v += (sgv[0] if ea < 0 else 1.0) * (sgv[1] if eb < 0 else 1.0) * g.imag
            h *= 0.25; v *= 0.25
            n2 = 4 * np.sum(Wq * (h * h + v * v))
            if n2 < 1e-24:
                continue
            H.append(h / math.sqrt(n2)); V.append(v / math.sqrt(n2))
    nE = len(H); H = np.array(H); V = np.array(V)
    Hf = H.reshape(nE, -1); Vf = V.reshape(nE, -1); w = Wq.reshape(-1)
    GH = 4 * (Hf * w) @ Hf.T; GV = 4 * (Vf * w) @ Vf.T
    Pa = leg_orthonormal(d2, La - sa, La) * wa; Pb = leg_orthonormal(d2, Lb - sb, Lb) * wb
    mh = 4 * np.einsum('ia,eab,jb->eij', Pa, H, Pb, optimize=True)
    mv = 4 * np.einsum('ia,eab,jb->eij', Pa, V, Pb, optimize=True)
    m = np.zeros((len(Ih) + len(Iv), nE))
    for n, al in enumerate(Ih):
        m[n] = mh[:, al[0], al[1]]
    for n, al in enumerate(Iv):
        m[nh + n] = mv[:, al[0], al[1]]
    CM = Z.T @ m; CN = Z[:nh].T @ m[:nh] - Z[nh:].T @ m[nh:]
    M = np.block([[np.eye(nb), CM], [CM.T, GH + GV]]); N = np.block([[Nz, CN], [CN.T, GH - GV]])
    mu = np.concatenate([muZ, 4 * Hf @ w])
    lam, kept, cnd, _ = whitened_top(M, N, mu, rtol)
    return dict(poly_only=lam_poly, ritz=lam, nb=nb, nE=nE, kept=kept)

def check_extruded_admissible(L=(1.0, 1.0, 1.0), nsamp=40, step=1e-5, seed=1):
    """finite-difference check of grad h = curl g, div g = 0 for the extruded pairs (all three axes, all function
       kinds, both phases, raw and class-projected).  Returns the largest residual relative to |grad h|."""
    rng = np.random.default_rng(seed)
    worst = 0.0
    specs = [dict(kind='mobius', delta=0.3, rho=0.5), dict(kind='mobius', delta=0.75, rho=2.0),
             dict(kind='power', lam=-0.6), dict(kind='power', lam=0.4)]
    for c in range(3):
        a, b = (c + 1) % 3, (c + 2) % 3
        for spec in specs:
            for ph in PHASES:
                for proj in (None, (0, 0), (1, 0), (0, 1), (1, 1)):
                    def F(x):
                        tot_h = 0.0; tot_v = 0.0
                        combos = [(1, 1)] if proj is None else [(1, 1), (1, -1), (-1, 1), (-1, -1)]
                        for ea, eb in combos:
                            f = ph * f_eval(spec, L[a] - ea * x[a], L[b] - eb * x[b], L[a], L[b])
                            if proj is None:
                                sh = sv = 1.0
                            else:
                                sh = ((-1.0) ** (1 - proj[0]) if ea < 0 else 1.0) * ((-1.0) ** (1 - proj[1]) if eb < 0 else 1.0)
                                sv = ((-1.0) ** proj[0] if ea < 0 else 1.0) * ((-1.0) ** proj[1] if eb < 0 else 1.0)
                            tot_h += sh * f.real; tot_v += sv * f.imag
                        g = np.zeros(3); g[c] = tot_v
                        return tot_h, g
                    for _ in range(nsamp):
                        x = rng.uniform(-0.9, 0.9, 3) * np.array(L)
                        gh = np.zeros(3); Jg = np.zeros((3, 3))
                        for k in range(3):
                            e = np.zeros(3); e[k] = step
                            hp, gp = F(x + e); hm, gm = F(x - e)
                            gh[k] = (hp - hm) / (2 * step); Jg[:, k] = (gp - gm) / (2 * step)
                        curl = np.array([Jg[2, 1] - Jg[1, 2], Jg[0, 2] - Jg[2, 0], Jg[1, 0] - Jg[0, 1]])
                        res = max(np.max(np.abs(gh - curl)), abs(np.trace(Jg))) / (np.linalg.norm(gh) + np.linalg.norm(Jg) + 1e-300)
                        worst = max(worst, res)
    return worst


# =====================================================================================================
#   VERTEX CONE: homogeneous admissible pairs of degree -3/2 (Weyl sequences at a vertex), floating point
#   Pairs from harmonic potentials u of degree mu=-1/2:  P_0(u) = (0, grad u),  P_j(u) = (d_j u, grad u x e_j).
#   If Phi is such a pair, r^eps * (degree -3/2+eps analogue) is admissible and L2 on the cube; as eps -> 0 its
#   quotient tends to the angular quotient  int_T (|h|^2-|g|^2) dS / int_T (|h|^2+|g|^2) dS  on the spherical
#   section T of the cone, so the angular Ritz value is a lower bound for kappa (not certified here).
# =====================================================================================================

def octant_quadrature(sigma, K, p):
    """quadrature on the spherical triangle {x in S^2, x_i > 0}, geometrically graded towards the three corners.
       Returns unit points (nq,3) and weights (sum = pi/2)."""
    s, w = graded_rule(1.0, sigma, K, p)
    S, T = np.meshgrid(s, s, indexing='ij'); WW = w[:, None] * w[None, :]
    S = S.ravel(); T = T.ravel(); WW = WW.ravel()
    E = np.eye(3); C = np.ones(3) / 3
    pts = []; wts = []
    for i in range(3):
        V = E[i]; M1 = 0.5 * (E[i] + E[(i + 1) % 3]); M2 = 0.5 * (E[i] + E[(i + 2) % 3])
        X = ((1 - S) * (1 - T))[:, None] * V + (S * (1 - T))[:, None] * M1 + ((1 - S) * T)[:, None] * M2 + (S * T)[:, None] * C
        Xs = (1 - T)[:, None] * (M1 - V) + T[:, None] * (C - M2)
        Xt = (1 - S)[:, None] * (M2 - V) + S[:, None] * (C - M1)
        det = np.abs(np.einsum('ni,ni->n', X, np.cross(Xs, Xt)))
        nrm = np.linalg.norm(X, axis=1)
        pts.append(X / nrm[:, None]); wts.append(WW * det / nrm ** 3)
    return np.vstack(pts), np.concatenate(wts)

def hyp_series(mu, alpha, t, nterms=90):
    """F = 2F1(-mu, mu+1; 1+alpha; t) and dF/dt by the power series (0 <= t <= 1/2)"""
    c = 1.0
    F = np.ones_like(t); dF = np.zeros_like(t); tk = np.ones_like(t)
    for k in range(nterms):
        c = c * (k - mu) * (k + mu + 1) / ((k + 1 + alpha) * (k + 1))
        dF = dF + (k + 1) * c * tk
        tk = tk * t
        F = F + c * tk
    return F, dF

def cone_potential(frame, alpha, x, mu=-0.5):
    """u = r^mu P_mu^{-alpha}(cos theta) e^{i alpha phi} (up to a constant) about the axis frame[2], at unit points x.
       Returns (u, grad u) at r = 1 (complex)."""
    ex, ey, ez = frame
    ct = x @ ez; sx = x @ ex; sy = x @ ey
    st = np.sqrt(sx * sx + sy * sy)
    phi = np.arctan2(sy, sx)
    T = st / (1 + ct)
    t = st * st / (2 * (1 + ct))
    F, dF = hyp_series(mu, alpha, t)
    eia = np.exp(1j * alpha * phi)
    if alpha == 0:
        Ta = np.ones_like(T); Tam1 = np.zeros_like(T)
    else:
        Ta = T ** alpha; Tam1 = alpha * T ** (alpha - 1)
    u = Ta * F * eia
    dth = (Tam1 * F / (1 + ct) + Ta * dF * st / 2) * eia
    dph = 1j * Tam1 * F * eia / (1 + ct)
    cph = sx / st; sph = sy / st
    eth = (ct * cph)[:, None] * ex + (ct * sph)[:, None] * ey - st[:, None] * ez
    eph = (-sph)[:, None] * ex + cph[:, None] * ey
    G = mu * u[:, None] * x + dth[:, None] * eth + dph[:, None] * eph
    return u, G

def pairs_from_grad(G):
    """the four complex pairs P_0..P_3 from grad u: arrays (4 pairs, n, 4 comps)"""
    z = np.zeros(G.shape[0], dtype=complex)
    P0 = np.stack([z, G[:, 0], G[:, 1], G[:, 2]], axis=1)
    P1 = np.stack([G[:, 0], z, G[:, 2], -G[:, 1]], axis=1)
    P2 = np.stack([G[:, 1], -G[:, 2], z, G[:, 0]], axis=1)
    P3 = np.stack([G[:, 2], G[:, 1], -G[:, 0], z], axis=1)
    return [P0, P1, P2, P3]

def cone_frames(cone):
    E = np.eye(3)
    def frame_about(n):
        n = n / np.linalg.norm(n)
        a = np.cross(n, [0.3, -0.5, 0.8]); a /= np.linalg.norm(a)
        return (a, np.cross(n, a), n)
    if cone == 'octant':
        return frame_about(np.ones(3)), [(E[(c + 1) % 3], E[(c + 2) % 3], E[c]) for c in range(3)], [np.ones(3)]
    if cone == 'lune':       # quarter space x1>0, x2>0 (edge of opening pi/2, no vertex)
        return frame_about(np.array([1.0, 1.0, 0.0])), [], [np.ones(3), np.array([1.0, 1.0, -1.0])]
    if cone == 'half':       # half space x3>0 (smooth boundary point)
        return (E[0], E[1], E[2]), [], [np.array([a, b, 1.0]) for a in (1, -1) for b in (1, -1)]
    raise ValueError(cone)

def cone_basis_matrix(cone, M, alphas, x, mu=-0.5):
    """real pair functions evaluated at the unit points x: array (n, 4, nf)"""
    reg, sing, _ = cone_frames(cone)
    cols = []; labels = []
    def add(frame, alpha, tag):
        u, G = cone_potential(frame, alpha, x, mu)
        for j, P in enumerate(pairs_from_grad(G)):
            cols.append(P.real); labels.append((tag, alpha, j, 're'))
            if alpha != 0:
                cols.append(P.imag); labels.append((tag, alpha, j, 'im'))
    for m in range(M + 1):
        add(reg, float(m), 'reg')
    for c, fr in enumerate(sing):
        for al in alphas:
            add(fr, al, f'edge{c}')
    return np.stack(cols, axis=2), labels

def cone_fd_check(cone='octant', nsamp=30, step=1e-5, seed=3, mu=-0.5):
    """finite-difference check of grad h = curl g, div g = 0 for the homogeneous pairs (degree mu-1)"""
    rng = np.random.default_rng(seed)
    worst = 0.0
    def Fall(xx):
        r = np.linalg.norm(xx)
        B, _ = cone_basis_matrix(cone, 3, [0.3, 0.7, 1.4], (xx / r)[None, :], mu)
        return B[0] * r ** (mu - 1)          # (4, nf)
    for _ in range(nsamp):
        xx = rng.uniform(0.15, 1.0, 3)
        Jac = np.zeros((4, 3, Fall(xx).shape[1]))
        for k in range(3):
            e = np.zeros(3); e[k] = step
            Jac[:, k, :] = (Fall(xx + e) - Fall(xx - e)) / (2 * step)
        gh = Jac[0]                                           # (3, nf)
        curl = np.stack([Jac[3, 1] - Jac[2, 2], Jac[1, 2] - Jac[3, 0], Jac[2, 0] - Jac[1, 1]])
        div = Jac[1, 0] + Jac[2, 1] + Jac[3, 2]
        sc = np.sqrt(np.sum(Jac ** 2, axis=(0, 1))) + 1e-300
        worst = max(worst, float(np.max(np.abs(gh - curl) / sc)), float(np.max(np.abs(div) / sc)))
    return worst

def cone_ritz(cone, M, alphas, quad, rtol=1e-10, mu=-0.5):
    x0, w0 = octant_quadrature(quad['sigma'], quad['K'], quad['p'])
    _, _, signs = cone_frames(cone)
    x = np.vstack([x0 * sg for sg in signs]); w = np.concatenate([w0] * len(signs))
    B, labels = cone_basis_matrix(cone, M, alphas, x, mu)          # (n, 4, nf)
    n, _, nf = B.shape
    A = (B * np.sqrt(w)[:, None, None]).transpose(1, 0, 2).reshape(4 * n, nf)   # rows: h block, then g1,g2,g3
    del B
    A /= np.linalg.norm(A, axis=0)
    Q, R = np.linalg.qr(A)
    del A
    U, sv, Vt = np.linalg.svd(R)
    keep = sv > rtol * sv[0]
    Bh = Q[:n] @ U[:, keep]
    Nm = 2 * Bh.T @ Bh - np.eye(int(keep.sum()))
    ev = np.linalg.eigvalsh(0.5 * (Nm + Nm.T))
    return dict(cone=cone, M=M, n_alpha=len(alphas), nf=nf, kept=int(keep.sum()), area=float(w.sum()),
                ritz=float(ev[-1]), second=float(ev[-2]) if len(ev) > 1 else None, third=float(ev[-3]) if len(ev) > 2 else None,
                rtol=rtol, quad=quad, nq=int(n))

def cube_vertex_ritz(eps, M, alphas, quad, rtol=1e-10):
    """Explicit L2 trial pairs on the cube (0,2)^3 (congruent to (-1,1)^3): admissible pairs homogeneous of degree
       -3/2+eps about the vertex 0 (regular + edge-singular angular functions), restricted to the cube.
       int_cube f = int_T f(w) R(w)^(deg+3)/(deg+3) dS,  R(w) = 2/max_i w_i  (smooth on each quadrature patch).
       The mean of h over the cube is removed exactly at the level of the quadratic forms. Floating point."""
    mu = -0.5 + eps
    x, w = octant_quadrature(quad['sigma'], quad['K'], quad['p'])
    Rw = 2.0 / np.max(x, axis=1)
    B, labels = cone_basis_matrix('octant', M, alphas, x, mu)
    n, _, nf = B.shape
    wq = w * Rw ** (2 * eps) / (2 * eps)                       # weights of the quadratic forms on the cube
    wm = w * Rw ** (eps + 1.5) / (eps + 1.5)                   # weights of the integral of h over the cube
    A = (B * np.sqrt(wq)[:, None, None]).transpose(1, 0, 2).reshape(4 * n, nf)
    hmean = wm @ B[:, 0, :]
    del B
    cn = np.linalg.norm(A, axis=0)
    good = cn > 1e-13 * cn.max()
    A = A[:, good] / cn[good]; hmean = hmean[good] / cn[good]
    Q, R = np.linalg.qr(A)
    del A
    U, sv, Vt = np.linalg.svd(R)
    keep = sv > rtol * sv[0]
    Bh = Q[:n] @ U[:, keep]
    k = int(keep.sum())
    Nm = 2 * Bh.T @ Bh - np.eye(k)
    # coordinates c of the kept orthonormal functions: function = A V S^-1 c ; mean vector accordingly
    mvec = (hmean @ Vt.T[:, keep]) / sv[keep]
    vol = 8.0
    Mp = np.eye(k) - np.outer(mvec, mvec) / vol
    Np = Nm - np.outer(mvec, mvec) / vol
    em, Em = np.linalg.eigh(Mp)
    Wm = Em / np.sqrt(em)
    ev = np.linalg.eigvalsh(Wm.T @ Np @ Wm)
    ev0 = np.linalg.eigvalsh(0.5 * (Nm + Nm.T))
    return dict(eps=eps, degree=-1.5 + eps, M=M, n_alpha=len(alphas), nf=nf, kept=k, ritz_cube_meanzero=float(ev[-1]),
                ritz_without_mean_correction=float(ev0[-1]), min_eig_Mprime=float(em[0]), rtol=rtol, quad=quad, nq=int(n))


# =====================================================================================================
#                                               CLI
# =====================================================================================================

def strip_private(rows):
    return [{k: v for k, v in r.items() if not k.startswith('_')} for r in rows]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['dims', 'poly', 'verify', 'enrich', 'ref2d', 'fdcheck', 'vertex', 'cubevertex'])
    ap.add_argument('--epslist', default='0.2,0.1,0.05')
    ap.add_argument('--cone', default='octant')
    ap.add_argument('--Mlist', default='4,8')
    ap.add_argument('--alphas', default='')
    ap.add_argument('--rtol', default='1e-10')
    ap.add_argument('--classes', default='')
    ap.add_argument('--which', default='both')
    ap.add_argument('--sigma', type=float, default=0.15)
    ap.add_argument('--K', type=int, default=67)
    ap.add_argument('--p', type=int, default=26)
    ap.add_argument('--rect', default='1,1')
    ap.add_argument('--domain', default='cube')
    ap.add_argument('--dlist', default='1-8')
    ap.add_argument('--exact', default='')
    ap.add_argument('--dmax', type=int, default=12)
    ap.add_argument('--exact-upto', type=int, default=6)
    ap.add_argument('--out', default='out.json')
    ap.add_argument('--cert', default='')
    a = ap.parse_args()

    def parse(sp):
        out = []
        for tok in sp.split(','):
            if not tok:
                continue
            if '-' in tok:
                lo, hi = tok.split('-'); out += list(range(int(lo), int(hi) + 1))
            else:
                out.append(int(tok))
        return out

    def log(msg):
        print(msg, flush=True)

    t0 = time.time()
    if a.cmd == 'dims':
        rows = verify_dimension(a.dmax, a.exact_upto)
        for r in rows:
            log(str(r))
        json.dump(dict(kind='dimension_check', rows=rows, all_proved=all(r['dim_proved'] for r in rows),
                       seconds=time.time() - t0), open(a.out, 'w'), indent=1)
    elif a.cmd == 'poly':
        only = [tuple(None if ch == 'x' else int(ch) for ch in cl) for cl in a.classes.split(',')] if a.classes else None
        rows = run_poly(a.domain, parse(a.dlist), exact_for=set(parse(a.exact)), log=log, only_classes=only)
        certs = [r['_cert'] for r in rows if '_cert' in r]
        json.dump(dict(kind='poly_ritz', domain=a.domain, rows=strip_private(rows), seconds=time.time() - t0),
                  open(a.out, 'w'), indent=1)
        json.dump(certs, open(a.out.replace('.json', '_certs.json'), 'w'))
    elif a.cmd == 'verify':
        certs = json.load(open(a.cert))
        out = []
        for c in certs:
            adm, q = verify_certificate(c)
            kl = dec_str(floor_dec(q)); bu = dec_str(sqrt_up((1 - floor_dec(q)) / 2))
            ok = adm and kl == c['kappa_lower_exact'] and bu == c['beta_upper_exact']
            log(f"{c['domain']} d={c['d']} sym={c['sym']} admissible={adm} kappa>={kl} beta<={bu} matches_stored={ok}")
            out.append(dict(domain=c['domain'], d=c['d'], sym=c['sym'], admissible_exact=adm, kappa_lower_exact=kl,
                            beta_upper_exact=bu, matches_stored=ok))
        json.dump(out, open(a.out, 'w'), indent=1)
    elif a.cmd == 'enrich':
        quad = dict(sigma=a.sigma, K=a.K, p=a.p)
        rows = []
        for d in parse(a.dlist):
            for cl in a.classes.split(','):
                sym = tuple(int(ch) for ch in cl)
                for which in a.which.split(','):
                    t1 = time.time()
                    r = enriched_ritz(a.domain, d, sym, which, quad)
                    row = dict(domain=a.domain, d=d, sym=list(sym), which=which, quad=quad, **r, seconds=time.time() - t1)
                    rows.append(row)
                    log(json.dumps(row))
                    json.dump(dict(kind='enriched_ritz', rows=rows), open(a.out, 'w'), indent=1)
    elif a.cmd == 'ref2d':
        quad = dict(sigma=a.sigma, K=a.K, p=a.p)
        La, Lb = [float(x) for x in a.rect.split(',')]
        rows = []
        for d2 in parse(a.dlist):
            for cl in a.classes.split(','):
                s2 = tuple(int(ch) for ch in cl)
                for which in a.which.split(','):
                    r = ritz_2d(La, Lb, d2, s2, which, quad)
                    row = dict(rect_half_lengths=[La, Lb], d2=d2, s2=list(s2), which=which, quad=quad, **r)
                    rows.append(row); log(json.dumps(row))
                    json.dump(dict(kind='ref2d', rows=rows), open(a.out, 'w'), indent=1)
    elif a.cmd == 'fdcheck':
        rows = []
        for st in (1e-3, 1e-4, 1e-5):
            for LL in ((1.0, 1.0, 1.0), (1.0, 0.5, 0.5)):
                rows.append(dict(step=st, L=list(LL), max_rel_residual=check_extruded_admissible(L=LL, step=st)))
                log(str(rows[-1]))
        json.dump(dict(kind='fd_admissibility_check', rows=rows), open(a.out, 'w'), indent=1)
    elif a.cmd == 'vertex':
        quad = dict(sigma=a.sigma, K=a.K, p=a.p)
        rows = []
        fd = [dict(step=st, max_rel_residual=cone_fd_check(a.cone, step=st)) for st in (1e-3, 1e-4, 1e-5)]
        log(str(fd))
        asets = [[float(v) for v in tok.split(':') if v] for tok in a.alphas.split(';')] if a.alphas else [[]]
        for al in asets:
            for M in parse(a.Mlist):
                for rt in a.rtol.split(','):
                    t1 = time.time()
                    r = cone_ritz(a.cone, M, al, quad, rtol=float(rt))
                    r['alphas'] = al; r['seconds'] = time.time() - t1
                    rows.append(r); log(json.dumps(r))
                    json.dump(dict(kind='vertex_cone_ritz', fd_check=fd, rows=rows), open(a.out, 'w'), indent=1)
    elif a.cmd == 'cubevertex':
        quad = dict(sigma=a.sigma, K=a.K, p=a.p)
        rows = []
        asets = [[float(v) for v in tok.split(':') if v] for tok in a.alphas.split(';')] if a.alphas else [[]]
        for al in asets:
            for M in parse(a.Mlist):
                for ep in a.epslist.split(','):
                    t1 = time.time()
                    r = cube_vertex_ritz(float(ep), M, al, quad, rtol=float(a.rtol.split(',')[0]))
                    r['alphas'] = al; r['seconds'] = time.time() - t1
                    rows.append(r); log(json.dumps(r))
                    json.dump(dict(kind='cube_vertex_homogeneous_ritz', rows=rows), open(a.out, 'w'), indent=1)
    log(f"DONE_MARKER {a.cmd} {time.time()-t0:.1f}s")

if __name__ == '__main__':
    main()
