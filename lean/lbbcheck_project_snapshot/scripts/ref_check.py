#!/usr/bin/env python3
"""Exact reference implementation (python-flint fmpz_mat + Fraction) of the conditions checked by the
Lean checker Lbbcheck/Checker.lean on an LBBX1 export.  Independent cross-check, not on the Lean trust path."""
import sys, time
from fractions import Fraction as Fr
from math import isqrt
from flint import fmpz_mat, fmpz

def parse(path):
    toks = open(path).read().split()
    pos = [0]
    def nxt():
        t = toks[pos[0]]; pos[0] += 1; return t
    assert nxt() == 'LBBX1'
    d = {}
    assert nxt() == 'n'; n = int(nxt()); d['n'] = n
    for key in ['kappa0', 'eta', 'eps']:
        assert nxt() == key; d[key] = (int(nxt()), int(nxt()))
    for key in ['delta', 'lambda1', 'q', 'fnorm', 'Lambda_up', 'total']:
        assert nxt() == key; d[key] = (int(nxt()), int(nxt()))
    assert nxt() == 'certified'; d['certified'] = int(nxt())
    for key in ['R_mid', 'R_rad', 'Q_mid', 'Q_rad', 'F', 'V']:
        assert nxt() == key; s = int(nxt())
        vals = [int(nxt()) for _ in range(n * n)]
        d[key] = (s, vals)
    assert nxt() == 'END'
    return d

def main(path):
    t0 = time.time()
    d = parse(path); n = d['n']
    print('parsed n =', n, '%.1f s' % (time.time() - t0))
    M = lambda key: fmpz_mat(n, n, d[key][1])
    sR, Rm = d['R_mid'][0], M('R_mid'); sRr, Rr = d['R_rad'][0], M('R_rad')
    sQ, Qm = d['Q_mid'][0], M('Q_mid'); sQr, Qr = d['Q_rad'][0], M('Q_rad')
    sF, F = d['F'][0], M('F'); sV, V = d['V'][0], M('V')
    dm, ds = d['delta']; lm, ls = d['lambda1']; en, ed = d['eps']
    print('scales sR %d sRr %d sQ %d sQr %d sF %d sV %d ; delta scale %d lambda scale %d' % (sR, sRr, sQ, sQr, sF, sV, ds, ls))
    W = F * V; FF = F * F.transpose(); Y = W.transpose() * (Qm * W); G = V.transpose() * V
    print('products %.1f s' % (time.time() - t0))
    ok = {}
    ok['delta>0'] = dm > 0; ok['lambda>=0'] = lm >= 0
    # (hR)
    S = max(sR, 2 * sF, sRr)
    tot = 0
    for i in range(n):
        for j in range(n):
            e = abs(int(Rm[i, j]) * 2 ** (S - sR) - int(FF[i, j]) * 2 ** (S - 2 * sF)) + int(Rr[i, j]) * 2 ** (S - sRr)
            tot += e * e
    ok['hR'] = tot * 2 ** (2 * ds) <= dm * dm * 2 ** (2 * S)
    print('hR: sum e^2 / delta^2 = %.12f' % (Fr(tot * 2 ** (2 * ds), dm * dm * 2 ** (2 * S))))
    # Gershgorin
    sY = sQ + 2 * sF + 2 * sV; sG = 2 * sV
    worst = Fr(-10**9); okg = True
    for i in range(n):
        Nn = 2 * int(Y[i, i]) + sum(abs(int(Y[i, j])) + abs(int(Y[j, i])) for j in range(n) if j != i)
        Dd = 2 * int(G[i, i]) - sum(abs(int(G[i, j])) + abs(int(G[j, i])) for j in range(n) if j != i)
        if not Dd > 0: okg = False; break
        if not Nn * 2 ** (ls + sG) <= lm * Dd * 2 ** sY: okg = False
        worst = max(worst, Fr(Nn * 2 ** sG, Dd * 2 ** sY))
    ok['gersh'] = okg
    print('Gershgorin: max num/den = %.15f ; lambda1 (export) = %.15f' % (float(worst), lm / 2 ** ls))
    # sums
    rows = lambda A: [sum(abs(int(A[i, j])) for j in range(n)) for i in range(n)]
    cols = lambda A: [sum(abs(int(A[i, j])) for i in range(n)) for j in range(n)]
    qQi = max(rows(Qm) + cols(Qm)); qEi = max(rows(Qr) + cols(Qr))
    F2i = sum(int(F[i, j]) ** 2 for i in range(n) for j in range(n))
    qQ = Fr(qQi, 2 ** sQ); qE = Fr(qEi, 2 ** sQr); f2 = Fr(F2i, 2 ** (2 * sF)); delta = Fr(dm, 2 ** ds); lam = Fr(lm, 2 ** ls)
    eps = Fr(en, ed)
    k = ds + 2 * sF
    ti = isqrt(dm * F2i * 2 ** k); t = Fr(ti, 2 ** k)
    A = lam + delta * qQ * f2 / t + 2 * qE * f2
    B = qQ * t + delta * qQ + 2 * qE * delta
    ok['t>0'] = ti > 0; ok['hA'] = A <= 1 - eps; ok['hB'] = B <= 1 - eps
    print('qQ %.6e qE %.3e f2 %.6f t %.6e' % (qQ, qE, f2, t))
    print('A = %.12f  B = %.12f  1-eps = %.12f   max(A,B)+eps = %.12f  (verifier total %.12f)'
          % (A, B, 1 - eps, max(A, B) + eps, d['total'][0] / 2 ** d['total'][1]))
    print('conditions:', ok, ' ALL_OK =', all(ok.values()), ' %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main(sys.argv[1])
