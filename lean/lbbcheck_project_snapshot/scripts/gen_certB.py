#!/usr/bin/env python3
"""Generate Lbbcheck/Cert<Tag>.lean (Level B, one certificate).  Usage: gen_certB.py TAG NAME N K0N K0D T DESCRIPTION"""
import sys
tag, name, n, k0n, k0d, T, desc = sys.argv[1:8]
src = f"""import Lbbcheck.Checker

/-!
# Level B certificate: {desc}

* `data/lbbx_{tag}.txt`: the verifier export (format LBBX1), byte for byte as written by the
  export option of `lbb_polygon_certify.py`; used: `kappa0`, `eps`, `R_mid`, `R_rad`, `Q_mid`, `Q_rad`.
* `data/prop_{tag}.txt`: untrusted proposal (format LBBP1): factor `F`, congruence `V`, `delta`, `lambda1`
  (`scripts/prep_proposal.py`); every inequality they enter is re-checked here.
The decision `check` is evaluated by `native_decide` with {T} parallel tasks (trust: Lean compiler and
runtime, precompiled `LbbExec`); `check_sound` and everything else is kernel-checked.
-/

open Matrix LbbExec LbbCheck

namespace {name}

def exStr : String := include_str "../data/lbbx_{tag}.txt"
def prStr : String := include_str "../data/prop_{tag}.txt"

def cert : Cert := (parse2 exStr.toUTF8 prStr.toUTF8).getD default

/-- the evaluated decision: size and κ0 as expected, final check accepted -/
def ok : Bool := cert.n == {n} && cert.k0n == {k0n} && cert.k0d == {k0d} && check false {T} cert

theorem ok_true : ok = true := by native_decide

theorem kappa0_eq : cert.n = {n} ∧ cert.k0n = {k0n} ∧ cert.k0d = {k0d} := by
  have h := ok_true
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- **Level B result ({desc}).**  With `R_up := F Fᵀ + δ I` (`F`, `δ` from the proposal):
`R_up` is positive definite, dominates (Loewner) every matrix in the exported enclosure of the Gram form,
and `Q_R(R_up α) ≤ (1 - eps) αᵀ R_up α` for all `α` and every matrix of `Q_R` in the exported enclosure;
`eps` is the exported exact rational. -/
theorem final :
    (rRup cert).PosDef ∧
    (∀ R : Matrix (Fin cert.n) (Fin cert.n) ℝ, (∀ i j, |R i j - rRm cert i j| ≤ rRr cert i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ (rRup cert *ᵥ x)) ∧
    (∀ MQ : Matrix (Fin cert.n) (Fin cert.n) ℝ, (∀ i j, |MQ i j - rQm cert i j| ≤ rQr cert i j) →
        Crit (rRup cert) MQ (rEps cert)) := by
  have h := ok_true
  simp only [ok, Bool.and_eq_true] at h
  exact check_sound false {T} cert h.2

end {name}

#print axioms Lbb.final_step
#print axioms LbbCheck.check_sound
#print axioms {name}.ok_true
#print axioms {name}.final
"""
open(f"Lbbcheck/{name}.lean", "w").write(src)
print("wrote", name)
