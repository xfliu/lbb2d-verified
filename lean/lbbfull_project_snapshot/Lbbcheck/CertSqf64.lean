import Lbbcheck.CertSqf64Eval

/-! # Level B certificate (statement): square, `sqf_n64.npz`, nref 1, κ0 = 15919/25000 -/

open Matrix LbbExec LbbCheck

theorem sqf64_n : sqf64.n = 572 := by
  have h := sqf64Ok_true
  simp only [sqf64Ok, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem sqf64_kappa0 : sqf64.k0n = 15919 ∧ sqf64.k0d = 25000 := by
  have h := sqf64Ok_true
  simp only [sqf64Ok, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

/-- **Level B result (sqf_n64, nref 1, κ0 = 15919/25000).**  With `R_up := F Fᵀ + δ I` built from the
exported exact dyadic `F, δ`: `R_up` is positive definite, dominates (Loewner) every matrix in the
exported enclosure of the Gram form, and `Q_R(R_up α) ≤ (1 - eps) αᵀ R_up α` for all `α` and every
matrix of `Q_R` in the exported enclosure; `eps` is the exported exact rational. -/
theorem sqf64_final :
    (rRup sqf64).PosDef ∧
    (∀ R : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ, (∀ i j, |R i j - rRm sqf64 i j| ≤ rRr sqf64 i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ (rRup sqf64 *ᵥ x)) ∧
    (∀ MQ : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ, (∀ i j, |MQ i j - rQm sqf64 i j| ≤ rQr sqf64 i j) →
        Crit (rRup sqf64) MQ (rEps sqf64)) := by
  have h := sqf64Ok_true
  simp only [sqf64Ok, Bool.and_eq_true] at h
  exact check_sound sqf64 h.2

#print axioms Lbb.final_step
#print axioms LbbCheck.check_sound
#print axioms sqf64Ok_true
#print axioms sqf64_final
