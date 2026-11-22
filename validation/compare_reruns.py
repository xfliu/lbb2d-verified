#!/usr/bin/env python3
"""compare_reruns.py -- compare the outputs of validation/run_validation.sh (validation/out/) with the stored results.
Standard library only.  Prints one line per comparison and a summary."""
import os, re, json, glob, hashlib, csv
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'validation', 'out')
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def rd(p): return open(p, errors='replace').read()
res = []
def rep(ok, what, detail):
    res.append(ok); print('%s %-58s %s' % ('OK  ' if ok else ('FAIL' if ok is False else 'N/A '), what, detail))

print('== 1-2. integrity and manifest')
for f in ['sha256_check.txt', 'check_manifest.txt', 'check_rounding.txt']:
    p = os.path.join(OUT, f)
    if os.path.exists(p):
        t = rd(p).strip().splitlines(); rep(t[-1].endswith(' 0'), f, t[-2] if len(t) > 1 else t[-1])
    else: rep(None, f, 'not run')

print('== 3. verifier reruns (rerun log vs original log, same kappa0)')
def blocks(t, k0):
    parts = re.split(r'\n--- kappa0 = ', t)
    for b in parts[1:]:
        if b.split()[0] == k0: return b
    return None
for rerun, orig, k0 in [('rerun_sqf64_n1.log', 'certificates/R4/cert_mw_sqf64_n1/cert_mw_sqf64_n1.log', '15919/25000'),
                        ('rerun_sq3_n1.log', 'certificates/R4/cert_mw_sq3_n1/cert_mw_sq3_n1.log', '319/500')]:
    p = os.path.join(OUT, 'verifier', rerun)
    if not os.path.exists(p): rep(None, rerun, 'not run'); continue
    a, b = blocks(rd(p), k0), blocks(rd(os.path.join(ROOT, orig)), k0)
    if a is None: rep(False, rerun, 'no block for kappa0 in rerun log'); continue
    for pat, name in [(r'correctors.*?sha256 = ([0-9a-f]{64})', 'corrector sha256'), (r'Lambda_up \+ eps <= ([0-9.]+)', 'Lambda_up+eps'),
                      (r'(RESULT: .*?)\s+\[', 'RESULT line')]:
        x = re.findall(pat, a); y = re.findall(pat, b)
        rep(bool(x) and x == y, '%s  %s' % (rerun, name), (x[-1][:40] if x else '-') + (' == original' if x == y else ' != original ' + (y[-1][:40] if y else '-')))
    da = re.search(r'sha256 ([0-9a-f]{64})', rd(p)).group(1); db = re.search(r'sha256 ([0-9a-f]{64})', rd(os.path.join(ROOT, orig))).group(1)
    rep(da == db, '%s  data sha256' % rerun, da[:16])
    w = re.search(r'total wall time (\d+) s ;  peak memory ([0-9.]+) GB', rd(p))
    if w: print('     wall %s s, peak %s GB' % w.groups())

print('== 4. trial bounds (rerun certify vs stored certificate)')
for t in open(os.path.join(ROOT, 'validation', 'trial_jobs.txt')).read().split():
    p = os.path.join(OUT, 'trial', os.path.basename(t))
    if not os.path.exists(p): rep(None, t, 'not run'); continue
    a = json.load(open(p)); b = json.load(open(os.path.join(ROOT, t)))
    rep(a['kappa_low_exact'] == b['kappa_low_exact'] and a['ncoef'] == b['ncoef'], os.path.basename(t), 'kappa_low %s (stored %s), %.1f s' % (a['kappa_low_exact'], b['kappa_low_exact'], a.get('runtime_s', 0)))

print('== 5. data files rebuilt with the packaged builder(s)')
for line in open(os.path.join(ROOT, 'validation', 'rebuild_jobs.txt')):
    mode, f, builder = line.split()[:3]
    p = os.path.join(OUT, 'rebuild', '%s_%s' % (mode, f))
    if not os.path.exists(p): rep(None, '%s %s' % (mode, f), 'no output (see .log)'); continue
    same = sha(p) == sha(os.path.join(ROOT, 'data', f))
    if mode == 'rebuild_orig' or same: rep(same, '%s %s (%s)' % (mode, f, os.path.basename(builder)), 'bit-identical' if same else 'differs: ' + sha(p)[:16])
    else: print('     %s %s with final builder differs (%s); see rebuild_orig line' % (mode, f, sha(p)[:16])); res.append(None)

print('== 6. Stokes (small meshes)')
p = os.path.join(OUT, 'stokes', 'results_square_ks3.csv')
if os.path.exists(p):
    new = list(csv.DictReader(open(p))); old = {(r['s'], r['alpha']): r for r in csv.DictReader(open(os.path.join(ROOT, 'stokes/results/p2/results_square_ks3.csv')))}
    for r in new:
        o = old.get((r['s'], r['alpha']))
        if o is None: rep(False, 'square s=%s alpha=%s' % (r['s'], r['alpha']), 'no stored row'); continue
        dev = max(abs(float(r[c]) - float(o[c])) / abs(float(o[c])) for c in ['etaR', 'etaD', 'Eu_cert', 'Ep_cert'])
        rep(dev < 1e-9, 'Stokes square s=%s alpha=%s' % (r['s'], r['alpha']), 'max rel. deviation of etaR, etaD, Eu, Ep: %.1e' % dev)
else: rep(None, 'Stokes rerun', 'not run')
p = os.path.join(OUT, 'stokes', 'lam_lshape_8.log')
if os.path.exists(p):
    x = re.search(r'lambda1 >= ([0-9.]+)', rd(p)); y = re.search(r'lambda1 >= ([0-9.]+)', rd(os.path.join(ROOT, 'stokes/results/p1/lam_lshape_8.log')))
    rep(bool(x) and x.group(1) == y.group(1), 'lambda1 lshape h=1/8', (x.group(1) if x else '-') + ' vs stored ' + y.group(1))
print('\nsummary: %d OK, %d FAIL, %d not run / informational' % (sum(1 for r in res if r is True), sum(1 for r in res if r is False), sum(1 for r in res if r is None)))
