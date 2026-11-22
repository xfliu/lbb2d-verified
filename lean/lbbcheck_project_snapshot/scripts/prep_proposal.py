#!/usr/bin/env python3
"""Untrusted proposal generator for the Lean checker (format LBBP1).
Reads a verifier export (LBBX1), forms F' = round(F V) (entries < 2^BITS), V' = I,
delta' = (isqrt(sum E^2)+1)/2^S  (E = |R_mid - F'F'^T| + R_rad at common scale 2^-S),
lambda' = ceil(2^LS * max_i gNum_i / (2 * 2^sY)) / 2^LS  (Gershgorin of Y = F'^T Q_mid F', G = I),
and reports the exact values of the final inequalities (A, B) for the best t = 2^-k.
Nothing here is trusted: Lean re-checks every inequality.  Usage: prep_proposal.py EXPORT OUT [BITS]"""
import sys, time, hashlib
from fractions import Fraction as Fr
from math import isqrt
from flint import fmpz_mat

def read_export(path):
    hdr = {}; mats = {}
    with open(path) as fh:
        assert fh.readline().strip() == 'LBBX1'
        n = int(fh.readline().split()[1]); hdr['n'] = n
        for _ in range(10):
            t = fh.readline().split(); hdr[t[0]] = tuple(int(x) for x in t[1:])
        for _ in range(6):
            name, s = fh.readline().split()
            rows = [[int(x) for x in fh.readline().split()] for _ in range(n)]
            assert all(len(r) == n for r in rows)
            mats[name] = (int(s), rows)
        assert fh.readline().strip() == 'END'
    return hdr, mats

def main(ex, out, BITS=60, LS=64):
    t0 = time.time()
    hdr, mats = read_export(ex); n = hdr['n']
    print('read n=%d  %.0f s' % (n, time.time() - t0), flush=True)
    sF, F = mats['F']; sV, V = mats['V']
    W0 = fmpz_mat(F) * fmpz_mat(V); del F, V
    w = [[int(W0[i, j]) for j in range(n)] for i in range(n)]; del W0
    e = max(abs(x) for r in w for x in r).bit_length()
    sh = max(0, e - BITS); s1 = sF + sV - sh
    Fp = [[(x + (1 << (sh - 1))) >> sh if sh > 0 else x for x in r] for r in w]; del w
    print("F' = round(F V): scale %d, max bits %d  %.0f s" % (s1, max(abs(x) for r in Fp for x in r).bit_length(), time.time() - t0), flush=True)
    Fm = fmpz_mat(Fp)
    FF = Fm * Fm.transpose()
    sR, Rm = mats.pop('R_mid'); sRr, Rr = mats.pop('R_rad')
    S = max(sR, 2 * s1, sRr)
    p1, p2, p3 = 1 << (S - sR), 1 << (S - 2 * s1), 1 << (S - sRr)
    tot = 0
    for i in range(n):
        Ri = Rm[i]; Ei = Rr[i]
        for j in range(n):
            x = abs(Ri[j] * p1 - int(FF[i, j]) * p2) + Ei[j] * p3
            tot += x * x
    del Rm, Rr, FF
    dm = isqrt(tot) + 1; ds = S
    delta = Fr(dm, 1 << ds)
    print("delta' = %.6e  %.0f s" % (float(delta), time.time() - t0), flush=True)
    sQ, Qm = mats.pop('Q_mid'); sQr, Qr = mats.pop('Q_rad')
    Qmm = fmpz_mat(Qm)
    Y = Fm.transpose() * (Qmm * Fm); del Qmm
    sY = sQ + 2 * s1
    best = 0
    for i in range(n):
        num = 2 * int(Y[i, i]) + sum(abs(int(Y[i, j])) + abs(int(Y[j, i])) for j in range(n) if j != i)
        best = max(best, num)
    del Y
    lm = -((-best << LS) // (2 << sY)); ls = LS          # ceil(best * 2^LS / 2^(sY+1))
    lam = Fr(lm, 1 << ls)
    print("lambda' (Gershgorin, G = I) = %.12f  %.0f s" % (float(lam), time.time() - t0), flush=True)
    qQ = Fr(max(max(sum(abs(x) for x in r) for r in Qm), max(sum(abs(Qm[i][j]) for i in range(n)) for j in range(n))), 1 << sQ)
    qE = Fr(max(max(sum(r) for r in Qr), max(sum(Qr[i][j] for i in range(n)) for j in range(n))), 1 << sQr)
    f2 = Fr(sum(x * x for r in Fp for x in r), 1 << (2 * s1))
    eps = Fr(*hdr['eps']); one = 1 - eps
    res = []
    for k in range(64):
        t = Fr(1, 1 << k)
        A = lam + delta * qQ * f2 / t + 2 * qE * f2
        B = qQ * t + delta * qQ + 2 * qE * delta
        res.append((max(A, B), k, A, B))
    m, k, A, B = min(res)
    ok = A <= one and B <= one
    print('qQ %.6f qE %.3e f2 %.3f eps %.6e ; best k=%d: A=%.12f B=%.6f ; max(A,B)+eps = %.12f ; verifier total %.12f ; OK=%s'
          % (qQ, qE, f2, eps, k, A, B, m + eps, Fr(*hdr['total']) / 1 if False else hdr['total'][0] / 2 ** hdr['total'][1], ok), flush=True)
    hsh = hashlib.sha256()
    with open(out, 'w') as fh:
        def emit(t):
            fh.write(t); hsh.update(t.encode())
        emit('LBBP1\nn %d\ndelta %d %d\nlambda1 %d %d\nF %d\n' % (n, dm, ds, lm, ls, s1))
        for r in Fp: emit(' '.join(map(str, r)) + '\n')
        emit('V 0\n')
        for i in range(n): emit(' '.join('1' if j == i else '0' for j in range(n)) + '\n')
        emit('END\n')
    print('proposal written: %s sha256 %s ; total %.0f s' % (out, hsh.hexdigest(), time.time() - t0))

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], *(int(a) for a in sys.argv[3:]))
