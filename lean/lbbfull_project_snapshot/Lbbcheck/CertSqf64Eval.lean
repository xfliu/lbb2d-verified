import Lbbcheck.Checker

/-!
# Level B certificate (evaluation): square, `sqf_n64.npz`, nref 1, κ0 = 15919/25000

The exported data (`data/lbbx_sqf64_n1_k15919_25000.txt`, format LBBX1, written by the export option
of `lbb_polygon_certify.py`) are read at compile time (`include_str`).  The decision `check` is
evaluated by `native_decide` (trust: Lean compiler + runtime, axiom `Lean.ofReduceBool`); everything
else is kernel-checked.
-/

open LbbExec LbbCheck

def sqf64Str : String := include_str "../data/lbbx_sqf64_n1_k15919_25000.txt"

def sqf64 : Cert := (parse sqf64Str).getD default

/-- the whole evaluated decision: data parsed, sizes and κ0 as expected, final check accepted. -/
def sqf64Ok : Bool :=
  (parse sqf64Str).isSome && sqf64.n == 572 && sqf64.k0n == 15919 && sqf64.k0d == 25000 && check sqf64

theorem sqf64Ok_true : sqf64Ok = true := by native_decide

#print axioms sqf64Ok_true
