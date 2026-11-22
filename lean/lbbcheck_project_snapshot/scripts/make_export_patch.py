"""apply the EXPORT hooks to lbb_polygon_certify.py rev4 (only inside stage_kappa0_mw)"""
import sys
fn_src = open(sys.argv[2]).read()
src = open(sys.argv[1]).read()
k = src.index("def stage_kappa0_mw(Gm, kappa0, args):\n")
k2 = src.index("class MemWatch")
head, mw, tail = src[:k], src[k:k2], src[k2:]
a = "    Rm_ = arb_mat(NC, NC, Rent)\n    del Rent\n"
assert mw.count(a) == 1
mw = mw.replace(a, "    Rm_ = arb_mat(NC, NC, Rent)\n    _exp_R = Rent if getattr(args, 'export', None) else None          # EXPORT (read-only reference)\n    del Rent\n")
b = "    ok = bool(total < 1)\n"
assert mw.count(b) == 1
mw = mw.replace(b, b + "    if getattr(args, 'export', None):                                                  # EXPORT (no influence on ok)\n"
                "        _export_final(args.export, kappa0, eta, eps, NC, _exp_R, Mq, Fm, Vm, delta, lam1, qn, fn, Lam, total, ok, Gm, hsh.hexdigest())\n"
                "        del _exp_R\n")
c_ = "    ap.add_argument('--dump', default=None,"
assert tail.count(c_) == 1
tail = tail.replace(c_, "    ap.add_argument('--export', default=None, help='EXPORT: prefix of the files receiving the exact data of the final stage (M7) for each kappa0 (no influence on the proof logic)')\n" + c_)
open(sys.argv[1], 'w').write(head + fn_src + mw + tail)
