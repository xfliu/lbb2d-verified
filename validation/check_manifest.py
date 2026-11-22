#!/usr/bin/env python3
"""check_manifest.py -- re-derive every number listed in MANIFEST.csv from the files of this supplement and compare it
with the value printed in the paper.  Standard library only (Python >= 3.8); exact integer / rational arithmetic.

    python3 validation/check_manifest.py            (run from the supplement root)

For each MANIFEST row the column `kind` selects the rule below; `paper_value` is the string printed in the paper and
`source_value` the exact value read from the source file.  The script prints one line per row and a summary; exit code 0
iff every checkable row matches.  Rows with status MISSING / INFO / FLOAT_NOT_CERTIFIED / ANALYTIC_LITERATURE are listed but
are only checked where a rule exists.

What this script does NOT do: it does not re-run the verifier.  It checks that (a) the certified rational kappa0 in the
certificate JSON and in the RESULT line of the log equal the paper value, (b) the decimal roundings of beta are correct,
(c) the margins, fan constants, N, corrector-node counts agree with the logs, (d) trial bounds agree with the Arb
certificates, (e) the Stokes table cells agree with stokes/reference_outputs/tables.tex (regenerate that file with
stokes/code/make_tables.py, see README).  Re-running the verifier is described in README.md section 4.
"""
import csv, json, re, sys, os
from fractions import Fraction as Fr
from math import isqrt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ---------------------------------------------------------------- rigorous rational enclosure of pi (Machin)
def _atan_inv(n, terms):
    """enclosure [lo, hi] of arctan(1/n) from the alternating series with `terms` terms"""
    s = Fr(0)
    for k in range(terms):
        s += Fr((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
    nxt = Fr(1, (2 * terms + 1) * n ** (2 * terms + 1))
    return (s, s + nxt) if terms % 2 == 0 else (s - nxt, s)
def pi_enclosure(terms=40):
    a_lo, a_hi = _atan_inv(5, terms); b_lo, b_hi = _atan_inv(239, terms)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo
PI_LO, PI_HI = pi_enclosure()
assert Fr(314159265358979, 10 ** 14) < PI_LO < PI_HI < Fr(314159265358980, 10 ** 14) and PI_HI - PI_LO < Fr(1, 10 ** 50)

def dec(s):  return Fr(s)                                  # exact value of a decimal string
def floor_dec(x, d): return (x.numerator * 10 ** d) // x.denominator
def ceil_dec(x, d):  return -((-x.numerator * 10 ** d) // x.denominator)
def fmt(n, d):  return '%d.%0*d' % (n // 10 ** d, d, n % 10 ** d)
def sqrt_floor_dec(x, d):            # floor(10^d sqrt(x)) for rational x >= 0
    return isqrt((x.numerator * 10 ** (2 * d)) // x.denominator)
def sqrt_ceil_dec(x, d):             # smallest b with (b/10^d)^2 >= x
    b = isqrt((x.numerator * 10 ** (2 * d)) // x.denominator)
    while Fr(b, 10 ** d) ** 2 < x: b += 1
    return b
def sig2(x):                         # x > 0 rounded to 2 significant digits, as 'a.b e k'
    from decimal import Decimal, ROUND_HALF_EVEN
    d = Decimal(str(x)); e = d.adjusted()
    m = (d.scaleb(-e)).quantize(Decimal('0.1'), rounding=ROUND_HALF_EVEN)
    if m >= 10: m = m / 10; e += 1
    return '%se%d' % (m, e)

def load_json(p):
    with open(os.path.join(ROOT, p)) as f: return json.load(f)
def read(p):
    with open(os.path.join(ROOT, p), errors='replace') as f: return f.read()

def cert_entry(cert_json, kappa0):
    c = load_json(cert_json)
    for e in c['certified_entries']:
        if e['kappa0'] == kappa0: return c, e
    raise KeyError('kappa0 %s not in %s' % (kappa0, cert_json))

def log_block(log, kappa0):
    t = read(log)
    parts = re.split(r'\n--- kappa0 = ', t)
    if len(parts) == 1: return t, t
    for b in parts[1:]:
        if b.split()[0] == kappa0: return t, b
    raise KeyError(kappa0)

def tex_rows(tex, label):
    """rows (lists of cells) of the tabular following \\label{label}"""
    i = tex.index('\\label{%s}' % label)
    j = tex.index('\\midrule', i); k = tex.index('\\bottomrule', j)
    body = tex[j + len('\\midrule'):k]
    rows = [r.strip() for r in body.split('\\\\') if r.strip()]
    return [[c.strip() for c in r.split('&')] for r in rows]

def check(row):
    k = row['kind']; pv = row['paper_value']; sv = row['source_value']
    if k == 'kappa0':
        c, e = cert_entry(row['certificate_json'], sv)
        t, b = log_block(row['log_file'], sv)
        ok_log = re.search(r'RESULT: CERTIFIED\s+kappa(?:\(square\))? <= kappa0 = ' + re.escape(sv) + r'\b', b) is not None
        return dec(pv) == Fr(sv) and ok_log, 'certificate JSON + RESULT line of log'
    if k == 'not_certified':
        t, b = log_block(row['log_file'], sv)
        ok = re.search(r'RESULT: NOT CERTIFIED', b) is not None and re.search(r'RESULT: CERTIFIED', b) is None
        return ok and dec(pv) == Fr(sv), 'log block for kappa0=%s ends NOT CERTIFIED' % sv
    if k == 'beta_lower':
        b = sqrt_floor_dec((1 - Fr(sv)) / 2, 6)
        return fmt(b, 6) == pv, 'floor(10^6 sqrt((1-kappa0)/2)) = %s' % fmt(b, 6)
    if k == 'margin':
        t, b = log_block(row['log_file'], sv)
        lam = re.findall(r'Lambda_up \+ eps <= ([0-9.]+)', b)[-1]
        m = 1 - Fr(lam)
        return sig2(float(m)) == pv, '1 - %s = %s' % (lam, sig2(float(m)))
    if k == 'kappa_P':
        if row['log_file'].endswith('.json'):
            v = Fr(str(load_json(row['log_file'])['square_512']['certified_fan_floor_passive_constant']))
        else:
            v = Fr(re.search(r'max \|w_T\| over lossy passive triangles <= ([0-9.]+)', read(row['log_file'])).group(1))
        n = (v * 10 ** 6 + Fr(1, 2)).__floor__()
        return fmt(n, 6) == pv, 'log value %s' % float(v)
    if k in ('N', 'nodes'):
        c, e = cert_entry(row['certificate_json'], sv)
        key = 'N' if k == 'N' else 'corrector_interior_nodes'
        return str(e['parameters'][key]) == pv.replace(' ', ''), '%s = %s' % (key, e['parameters'][key])
    if k == 'trial_kappa_lower':
        d = load_json(row['certificate_json'])
        x = Fr(d['kappa_low_exact'])
        ok = fmt(floor_dec(x, 12), 12) == pv and Fr(d['kappa_low_exact']) == Fr(sv)
        if row.get('ncoef'): ok = ok and int(d['ncoef']) == int(row['ncoef'])
        return ok, 'kappa_low_exact = %s, ncoef %s' % (d['kappa_low_exact'], d['ncoef'])
    if k == 'trial_beta_upper':
        x = Fr(fmt(floor_dec(Fr(sv), 12), 12))       # kappa lower bound rounded down to 12 decimals
        b = sqrt_ceil_dec((1 - x) / 2, 6)
        return fmt(b, 6) == pv, 'ceil(10^6 sqrt((1-kappa_low)/2)) = %s' % fmt(b, 6)
    if k == 'ess_beta_upper':                         # sqrt(1/2 - 1/pi) rounded up
        b = sqrt_ceil_dec(Fr(1, 2) - 1 / PI_HI, 6)
        b2 = sqrt_ceil_dec(Fr(1, 2) - 1 / PI_LO, 6)
        return b == b2 and fmt(b, 6) == pv, 'sqrt(1/2-1/pi) rounded up = %s' % fmt(b, 6)
    if k == 'kess_decimal':
        lo, hi = 2 / PI_HI, 2 / PI_LO
        n1 = (lo * 10 ** 6 + Fr(1, 2)).__floor__(); n2 = (hi * 10 ** 6 + Fr(1, 2)).__floor__()
        return n1 == n2 and fmt(n1, 6) == pv, '2/pi rounded = %s' % fmt(n1, 6)
    if k == 'kess_symbol':
        return pv in ('2/pi', '2/\\pi'), 'kappa >= kappa_ess = 2/pi (Lemma kess; essential spectrum, literature)'
    if k == 'dist_kess':
        x = Fr(sv) - 2 / PI_LO; y = Fr(sv) - 2 / PI_HI
        return sig2(float(x)) == pv and sig2(float(y)) == pv, 'kappa0 - 2/pi = %s' % sig2(float(x))
    if k == 'trial_minus_kess':
        x = Fr(sv) - 2 / PI_LO
        return sig2(float(x)) == pv, 'trial - 2/pi = %s' % sig2(float(x))
    if k == 'isolated':                               # yes iff the enclosed trial lower bound exceeds 2/pi
        vals = [Fr(v) for v in sv.split(';')]
        if pv == 'yes': return all(v > 2 / PI_LO for v in vals), 'trial kappa_low > 2/pi (rigorous)'
        return all(v < 2 / PI_HI for v in vals), 'no trial bound exceeds 2/pi -> open'
    if k == 'stokes_cell':
        tex = read('stokes/reference_outputs/tables.tex')
        lab, ri, ci = row['source_value'].rsplit(':', 2)
        cell = tex_rows(tex, lab)[int(ri)][int(ci)]
        return cell.strip('$') == pv.strip('$'), 'tables.tex %s row %s col %s = %s' % (lab, ri, ci, cell)
    if k == 'lambda1':
        v = Fr(re.search(r'lambda1 >= ([0-9.]+)', read(row['log_file'])).group(1))
        return fmt(floor_dec(v, 6), 6) == pv, 'lambda1 >= %s (log)' % float(v)
    if k == 'cf_upper':
        v = Fr(re.search(r'lambda1 >= ([0-9.]+)', read(row['log_file'])).group(1))
        lam = Fr(fmt(floor_dec(v, 6), 6))
        c = 1
        lo, hi = 0, 10 ** 5
        while lo < hi:                                 # smallest c/10^5 with (c/10^5)^2 lam >= 1
            mid = (lo + hi) // 2
            if Fr(mid, 10 ** 5) ** 2 * lam >= 1: hi = mid
            else: lo = mid + 1
        return fmt(lo, 5) == pv, 'C_F <= %s' % fmt(lo, 5)
    return None, 'no automatic rule (status %s)' % row['status']

def main():
    rows = list(csv.DictReader(open(os.path.join(ROOT, 'MANIFEST.csv'))))
    nok = nbad = nskip = 0
    for r in rows:
        try:
            ok, how = check(r)
        except Exception as ex:
            ok, how = False, 'ERROR %s: %s' % (type(ex).__name__, ex)
        tag = 'SKIP' if ok is None else ('OK  ' if ok else 'FAIL')
        if ok is None: nskip += 1
        elif ok: nok += 1
        else: nbad += 1
        print('%s %-6s %-28s %-22s paper=%-16s  %s' % (tag, r['item'], r['location'][:28], r['quantity'][:22], r['paper_value'], how))
    print('\nsummary: %d rows, %d OK, %d FAIL, %d without automatic rule' % (len(rows), nok, nbad, nskip))
    sys.exit(1 if nbad else 0)

if __name__ == '__main__':
    main()
