#!/usr/bin/env python3
"""Generate data/sqf64_mesh.txt (exact integers) from sqf_n64.npz for LbbFull/Sqf64Mesh.lean.

Usage: python3 gen_sqf64_mesh.py sqf_n64.npz [out.txt] [export.json]
All quantities are recomputed in exact rational arithmetic (fractions.Fraction):
  * affine piece alpha z + beta conj(z) + gamma of the multiplier on every triangle
    (interpolates the nodal values M = (Mre + i Mim)/2^Km at P/2^K), w_T = 1 - beta_T
  * wbar_T = ceil-dyadic sqrt(|w_T|^2) on 2^-48 grid (verifier convention), em_T, cell r^2
Token layout (whitespace separated ints; rationals as num den pairs), offsets printed at the end.
If export.json (lbbx_sqf64_*.json) is given, the recomputed eps is compared with the exported eps.
"""
import sys, json, hashlib
import numpy as np
from fractions import Fraction as Fr
from math import isqrt

npz = sys.argv[1]; out = sys.argv[2] if len(sys.argv) > 2 else 'sqf64_mesh.txt'
z = np.load(npz)
K = int(z['K']); Km = int(z['Km']); p = int(z['p'])
P = [(int(a), int(b)) for a, b in z['P']]; tri = [tuple(int(v) for v in t) for t in z['tri']]
Mre = [int(v) for v in z['Mre']]; Mim = [int(v) for v in z['Mim']]; pas = [bool(v) for v in z['pas']]
cpar = [int(v) for v in z['cell_par']]; cpath = z['cell_path']; assign = [int(v) for v in z['assign']]
cen = [(int(a), int(b)) for a, b in z['cen']]; R_int = [int(v) for v in z['R_int']]; Rrep = [int(v) for v in z['Rrep']]
assert (cpath >= 0).sum() == 0, "cells must be whole triangles (empty cell paths)"
nt = len(tri); nc = len(cen)

def det3(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
            + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))

def solve3(A, b):
    D = det3(A); res = []
    for c in range(3):
        Mc = [row[:] for row in A]
        for r in range(3): Mc[r][c] = b[r]
        res.append(det3(Mc) / D)
    return res

def solve_aff(T):
    Z = [(Fr(P[v][0], 1 << K), Fr(P[v][1], 1 << K)) for v in T]
    Mv = [(Fr(Mre[v], 1 << Km), Fr(Mim[v], 1 << Km)) for v in T]
    A = [[Z[k][0], Z[k][1], Fr(1)] for k in range(3)]
    a1, a2, a3 = solve3(A, [Mv[k][0] for k in range(3)]); b1, b2, b3 = solve3(A, [Mv[k][1] for k in range(3)])
    al = ((a1 + b2) / 2, (b1 - a2) / 2); be = ((a1 - b2) / 2, (b1 + a2) / 2); ga = (a3, b3)
    return al, be, ga

alpha, beta, gamma, w = [], [], [], []
for T in tri:
    (x0, y0), (x1, y1), (x2, y2) = (P[v] for v in T)
    assert (x1-x0)*(y2-y0)-(y1-y0)*(x2-x0) > 0
    al, be, ga = solve_aff(T); alpha.append(al); beta.append(be); gamma.append(ga); w.append((1-be[0], -be[1]))
zero = [a == 0 and b == 0 for a, b in w]
wbar = [Fr(0)] * nt
for t in range(nt):
    if not zero[t]:
        a2 = w[t][0]**2 + w[t][1]**2; r = isqrt((a2.numerator << 96) // a2.denominator) + 1
        wb = Fr(r, 1 << 48); assert wb * wb >= a2; wbar[t] = wb
lossy = [t for t in range(nt) if (not zero[t]) and pas[t]]
act = [t for t in range(nt) if (not zero[t]) and not pas[t]]
assert sorted(act) == sorted(cpar) and len(set(cpar)) == len(cpar)
r2 = []; coefW = [Fr(0)] * nc
for i in range(len(cpar)):
    a = assign[i]; pts = [P[v] for v in tri[cpar[i]]]
    rr = max((x-cen[a][0])**2 + (y-cen[a][1])**2 for x, y in pts); r2.append(rr); assert rr < R_int[a]**2
    coefW[a] += wbar[cpar[i]] * Fr(rr, R_int[a]**2)**(p+2)
em_l = []; rho0 = []
for T in tri:
    pts = [P[v] for v in T]
    em = isqrt(max((pts[(i+1) % 3][0]-pts[i][0])**2 + (pts[(i+1) % 3][1]-pts[i][1])**2 for i in range(3))) + 1
    em_l.append(em)
    S = [a for a in range(nc) if not all((x-cen[a][0])**2 + (y-cen[a][1])**2 >= (R_int[a]+em)**2 for x, y in pts)]
    rho0.append(sum((coefW[a] for a in S), Fr(0)))
if len(sys.argv) > 3:
    d = json.load(open(sys.argv[3]))
    k0 = Fr(d['kappa0']); eta = Fr(d['eta'])
    cT = [k0] * nt
    for t in lossy: cT[t] = k0 - wbar[t]
    eps = (1 + 1/eta) * max(rho0[t]/cT[t] for t in range(nt))
    print("eps recomputed == exported:", eps == Fr(d['eps']), float(eps))

toks = []; off = {}
def put(name, vals):
    off[name] = len(toks); toks.extend(int(v) for v in vals)
def putq(name, qs):
    off[name] = len(toks)
    for q in qs: toks.extend([q.numerator, q.denominator])
put('PX', [x for x, y in P]); put('PY', [y for x, y in P]); put('TV', [v for T in tri for v in T])
actset = set(act); put('ACT', [1 if t in actset else 0 for t in range(nt)])
putq('ALR', [a[0] for a in alpha]); putq('ALI', [a[1] for a in alpha])
putq('BER', [b[0] for b in beta]); putq('BEI', [b[1] for b in beta])
putq('GAR', [g[0] for g in gamma]); putq('GAI', [g[1] for g in gamma])
putq('WB', wbar); put('EM', em_l); put('CP', cpar); put('AS', assign); put('R2', r2)
put('CX', [a for a, b in cen]); put('CY', [b for a, b in cen]); put('RI', R_int); put('RR', Rrep)
put('MR', Mre); put('MI', Mim)
txt = ' '.join(str(v) for v in toks) + '\n'
open(out, 'w').write(txt)
print(len(toks), "tokens", len(txt), "bytes sha256", hashlib.sha256(txt.encode()).hexdigest())
print(json.dumps(off))
