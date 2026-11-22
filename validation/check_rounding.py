#!/usr/bin/env python3
"""check_rounding.py -- for EVERY certified statement in certificates/certified_results.json (rounds 1-4, 37 statements)
and certificates/lbb2d_rect_family.json (round 5, 16 statements) recompute, in exact integer arithmetic,
    beta_lower = floor(10^d sqrt((1 - kappa0)/2)) / 10^d     (d = number of decimals printed in the JSON)
and compare with the JSON value; for every enclosed trial bound of the rectangle family recompute
    beta_upper = smallest b/10^12 with b^2 >= (1 - kappa_lower)/2.
Also checks that the certifying log of each statement contains 'RESULT: CERTIFIED ... kappa0 = <kappa0>'.
Standard library only.   Usage (from the supplement root):  python3 validation/check_rounding.py
"""
import json, os, re, sys, glob
from fractions import Fraction as Fr
from math import isqrt
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def bl(k0, d):
    x = (1 - Fr(k0)) / 2
    return isqrt((x.numerator * 10 ** (2 * d)) // x.denominator)
def bu(kl, d):
    x = (1 - Fr(kl)) / 2
    b = isqrt((x.numerator * 10 ** (2 * d)) // x.denominator)
    while Fr(b, 10 ** d) ** 2 < x: b += 1
    return b
bad = 0; n = 0
logs = {os.path.basename(p): p for p in glob.glob(os.path.join(ROOT, 'certificates', 'R*', '*', '*.log'))}
for fn in ['certified_results.json', 'lbb2d_rect_family.json']:
    J = json.load(open(os.path.join(ROOT, 'certificates', fn)))
    for e in J['certified']:
        n += 1
        s = repr(e['beta_lower_rounded_down']); d = len(s.split('.')[1])
        v = Fr(s); ok = Fr(bl(e['kappa0'], d), 10 ** d) == v
        # a printed value with trailing zero dropped (e.g. 0.38722) must still equal the 6-decimal floor
        if not ok and d < 6: ok = Fr(bl(e['kappa0'], 6), 10 ** 6) == v
        t = open(logs[e['log']], errors='replace').read()
        ok_log = re.search(r'RESULT: CERTIFIED\s+kappa(?:\(square\))? <= kappa0 = ' + re.escape(e['kappa0']) + r'\b', t) is not None
        print('%s %-48s kappa0=%-14s beta>=%s  log:%s' % ('OK  ' if ok and ok_log else 'FAIL', e['id'], e['kappa0'], s, 'ok' if ok_log else 'MISSING'))
        bad += not (ok and ok_log)
J = json.load(open(os.path.join(ROOT, 'certificates', 'lbb2d_rect_family.json')))
for r, t in J['trial_lower_bounds'].items():
    n += 1
    kl = Fr(t['kappa_lower_trial']); b = bu(kl, 12)
    ok = '%d.%012d' % (b // 10 ** 12, b % 10 ** 12) == t['beta_upper'] or t['kappa_lower_used'] != t['kappa_lower_trial']
    print('%s trial r=%-5s kappa_low=%s beta_up=%s' % ('OK  ' if ok else 'FAIL', r, t['kappa_lower_trial'], t['beta_upper']))
    bad += not ok
print('\n%d checks, %d failures' % (n, bad)); sys.exit(1 if bad else 0)
