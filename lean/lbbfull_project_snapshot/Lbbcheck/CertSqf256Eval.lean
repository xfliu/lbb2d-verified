import Lbbcheck.Checker

/-!
# Level B certificate (evaluation): square, `sqf_n256.npz`, nref 2, κ0 = 3979/6250

The exported data (`data/lbbx_sqf256_n2_k3979_6250.txt`, format LBBX1, written by the export option
of `lbb_polygon_certify.py`) are read at compile time (`include_str`).  The decision `check` is
evaluated by `native_decide` (trust: Lean compiler + runtime, axiom `Lean.ofReduceBool`); everything
else is kernel-checked.
-/

open LbbExec LbbCheck

def sqf256Str : String := include_str "../data/lbbx_sqf256_n2_k3979_6250.txt"

def sqf256 : Cert := (parse sqf256Str).getD default

/-- the whole evaluated decision: data parsed, sizes and κ0 as expected, final check accepted. -/
def sqf256Ok : Bool :=
  (parse sqf256Str).isSome && sqf256.n == 572 && sqf256.k0n == 3979 && sqf256.k0d == 6250 && check sqf256

theorem sqf256Ok_true : sqf256Ok = true := by native_decide

#print axioms sqf256Ok_true
