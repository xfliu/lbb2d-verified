import Lbbcheck.Checker

/-!
# Level B certificate: rectangle (0,2)x(0,1), rect_r002.npz, nref 2, kappa0 = 3501/5000

* `data/lbbx_rect_n2_k3501_5000.txt`: the verifier export (format LBBX1), byte for byte as written by the
  export option of `lbb_polygon_certify.py`; used: `kappa0`, `eps`, `R_mid`, `R_rad`, `Q_mid`, `Q_rad`.
* `data/prop_rect_n2_k3501_5000.txt`: untrusted proposal (format LBBP1): factor `F`, congruence `V`, `delta`, `lambda1`
  (`scripts/prep_proposal.py`); every inequality they enter is re-checked here.
The decision `check` is evaluated by `native_decide` with 12 parallel tasks (trust: Lean compiler and
runtime, precompiled `LbbExec`); `check_sound` and everything else is kernel-checked.
-/

open Matrix LbbExec LbbCheck

namespace CertRect

def exStr : String := include_str "../data/lbbx_rect_n2_k3501_5000.txt"
def prStr : String := include_str "../data/prop_rect_n2_k3501_5000.txt"

def cert : Cert := (parse2 exStr.toUTF8 prStr.toUTF8).getD default

/-- the evaluated decision: size and κ0 as expected, final check accepted -/
def ok : Bool := cert.n == 2054 && cert.k0n == 3501 && cert.k0d == 5000 && check false 12 cert

theorem ok_true : ok = true := by native_decide

theorem kappa0_eq : cert.n = 2054 ∧ cert.k0n = 3501 ∧ cert.k0d = 5000 := by
  have h := ok_true
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- **Level B result (rectangle (0,2)x(0,1), rect_r002.npz, nref 2, kappa0 = 3501/5000).**  With `R_up := F Fᵀ + δ I` (`F`, `δ` from the proposal):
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
  exact check_sound false 12 cert h.2

end CertRect

#print axioms Lbb.final_step
#print axioms LbbCheck.check_sound
#print axioms CertRect.ok_true
#print axioms CertRect.final
