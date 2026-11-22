#!/usr/bin/env python
"""Writes trial_bounds.json from lbb2d_runs.csv: all enclosed trial-function bounds (rows of kind 'certified_lower').

    python make_trial_bounds.py [lbb2d_runs.csv] [trial_bounds.json]

kappa_lower is the certified rational lower bound of the CSV (column kappa_cert_low_exact) rounded DOWN to 12 decimals,
beta_upper is sqrt((1 - kappa_lower)/2) rounded UP to 12 decimals; both roundings are done in exact integer arithmetic
and are written as decimal strings (the float fields are for convenience only)."""
import csv, json, sys, math
from fractions import Fraction
src = sys.argv[1] if len(sys.argv) > 1 else 'lbb2d_runs.csv'
out = sys.argv[2] if len(sys.argv) > 2 else 'trial_bounds.json'
ROUND = {'square': 2, 'rect2x1': 2, 'lshape': 2, 'triangle': 2, 'square_hole': 3}
DESCR = {'square': 'square [-1,1]^2', 'rect2x1': 'rectangle [0,2]x[0,1]', 'lshape': 'L-shape [-1,1]^2 minus [0,1]^2',
         'triangle': 'equilateral triangle with vertices -1, 1, i*sqrt(3)', 'square_hole': 'square (-1,1)^2 minus the closed square [-1/2,1/2]^2'}
S = 10**12
def dec(n):                                          # integer n -> decimal string of n/10^12
    return f'{n // S}.{n % S:012d}'
rows = []
for r in csv.DictReader(open(src)):
    if r['kind'] != 'certified_lower': continue
    k = Fraction(r['kappa_cert_low_exact']); assert 0 < k < 1
    kd = (k.numerator*S)//k.denominator                                  # floor(k * 10^12)
    t = (1 - Fraction(kd, S))/2                                          # beta^2 bound from the rounded-down kappa (exact)
    bu = math.isqrt((t.numerator*S*S)//t.denominator)                    # floor(sqrt(floor(t * 10^24)))
    while Fraction(bu, S)**2 < t: bu += 1                                # smallest integer with (bu/10^12)^2 >= t
    assert Fraction(kd, S) <= k and Fraction(bu, S)**2 >= (1 - k)/2
    rows.append(dict(domain=r['domain'], description=DESCR[r['domain']], round=ROUND[r['domain']], trial_label=r['tag'],
                     n_coefficients=int(float(r['cert_ncoef'])), kappa_lower=dec(kd), beta_upper=dec(bu),
                     kappa_lower_float=kd/S, beta_upper_float=bu/S, kappa_lower_exact=r['kappa_cert_low_exact']))
rows.sort(key=lambda r: (r['round'], r['domain'], r['n_coefficients'], r['trial_label']))
best = {}
for r in rows:
    if r['domain'] not in best or Fraction(r['kappa_lower_exact']) > Fraction(best[r['domain']]['kappa_lower_exact']): best[r['domain']] = r
doc = dict(note='Enclosed (Arb ball arithmetic) lower bounds for kappa and upper bounds for beta = sqrt((1-kappa)/2) from explicit trial functions; '
                'kappa_lower is rounded down and beta_upper is rounded up to 12 decimals. beta^2 = (1-kappa)/2 is taken from Costabel-Dauge.',
           best_per_domain={d: dict(trial_label=r['trial_label'], n_coefficients=r['n_coefficients'], kappa_lower=r['kappa_lower'], beta_upper=r['beta_upper']) for d, r in best.items()},
           bounds=rows)
json.dump(doc, open(out, 'w'), indent=1)
print('wrote', out, len(rows), 'bounds')
