# =====================================================================================================================
# EXPORT of the final stage (M7) -- added for the Lean check; reads the data of stage_kappa0_mw, changes nothing
# =====================================================================================================================
def _exact_me(x):
    """(mantissa, exponent) of an exact arb x"""
    m, e = x.man_exp()
    return int(m), int(e)

def _common_scale(pairs):
    """pairs (m, e) with value m*2^e  ->  (s, ints) with value = int * 2^-s, s >= 0 the smallest such common scale"""
    emin = min([e for m, e in pairs if m != 0] + [0])
    return -emin, [m << (e - emin) if m != 0 else 0 for m, e in pairs]

def _export_final(prefix, kappa0, eta, eps, NC, Rent, Mq, Fm, Vm, delta, lam1, qn, fn, Lam, total, ok, Gm, corr_sha):
    """Text format LBBX1 (whitespace separated): scalars as exact dyadics 'int s' (value int/2^s) or rationals 'num den';
    matrices as 'name s' followed by NC*NC integers (row-major), value = int/2^s.
      R_mid, R_rad : midpoint / radius of the ball matrix R_up of (M6): every entry satisfies |R_up[i,j] - R_mid| <= R_rad
      Q_mid, Q_rad : midpoint / radius of the ball matrix Mq (real form of Q, with the functional scalings and eta)
      F, V         : the exact dyadic matrices of (M7) (factor proposed by eigh, congruence)
      delta, lambda1, q, fnorm, Lambda_up, total : exact upper ends of the balls printed in [E2], [E3], [F]."""
    import json
    t0 = time.time()
    path = '%s_k%d_%d.txt' % (prefix, kappa0.numerator, kappa0.denominator)
    def dy(x):
        m, e = _exact_me(x); s = max(0, -e); return '%d %d' % (m << (e + s), s)
    def mat(name, pairs):
        s, ints = _common_scale(pairs)
        out = ['%s %d' % (name, s)]
        for i in range(NC):
            out.append(' '.join(str(v) for v in ints[i*NC:(i+1)*NC]))
        return '\n'.join(out)
    Rm = [_exact_me(x.mid()) for x in Rent]; Rr = [_exact_me(x.rad()) for x in Rent]
    Qe = Mq.entries()
    Qm = [_exact_me(x.mid()) for x in Qe]; Qr = [_exact_me(x.rad()) for x in Qe]
    Fe = Fm.entries(); Ve = Vm.entries()
    require(all(x.rad() == 0 for x in Fe) and all(x.rad() == 0 for x in Ve), 'F, V exact dyadic')
    Fp = [_exact_me(x.mid()) for x in Fe]; Vp = [_exact_me(x.mid()) for x in Ve]
    hdr = ['LBBX1', 'n %d' % NC,
           'kappa0 %d %d' % (kappa0.numerator, kappa0.denominator),
           'eta %d %d' % (eta.numerator, eta.denominator),
           'eps %d %d' % (eps.numerator, eps.denominator),
           'delta ' + dy(delta.upper()), 'lambda1 ' + dy(lam1.upper()), 'q ' + dy(qn.upper()), 'fnorm ' + dy(fn.upper()),
           'Lambda_up ' + dy(Lam.upper()), 'total ' + dy(total.upper()), 'certified %d' % (1 if ok else 0)]
    hsh = hashlib.sha256(); nbytes = [0]
    with open(path, 'w') as fh:
        def emit(t):
            fh.write(t); hsh.update(t.encode()); nbytes[0] += len(t)
        emit('\n'.join(hdr) + '\n')
        for name, pairs in (('R_mid', Rm), ('R_rad', Rr), ('Q_mid', Qm), ('Q_rad', Qr), ('F', Fp), ('V', Vp)):
            s_, ints = _common_scale(pairs)
            emit('%s %d\n' % (name, s_))
            for i in range(NC):
                emit(' '.join(str(v) for v in ints[i*NC:(i+1)*NC]) + '\n')
            del ints
        emit('END\n')
    txt_sha = hsh.hexdigest()
    meta = dict(file=os.path.basename(path), sha256=txt_sha, kappa0=str(kappa0), eta=str(eta),
                eps=str(eps), n=NC, certified=bool(ok), delta_upper=float(delta.upper()), lambda1_upper=float(lam1.upper()),
                q_upper=float(qn.upper()), fnorm_upper=float(fn.upper()), Lambda_up_upper=float(Lam.upper()),
                total_upper=float(total.upper()), nref=Gm.get('nref'), corrector_sha256=corr_sha,
                format='LBBX1: scalars "int s" (= int/2^s) or "num den"; matrices "name s" + n*n row-major ints (= int/2^s)')
    json.dump(meta, open(path[:-4] + '.json', 'w'), indent=1)
    log('[X] EXPORT (not on the proof path): final-stage data written to %s (sha256 %s, %.1f MB)  [%.0f s]'
        % (path, meta['sha256'], nbytes[0]/1e6, time.time()-t0))

