import Lbbcheck.CertSqf256Eval

/-! # Level B certificate (statement): square, `sqf_n256.npz`, nref 2, κ0 = 3979/6250 -/

open Matrix LbbExec LbbCheck

theorem sqf256_n : sqf256.n = 572 := by
  have h := sqf256Ok_true
  simp only [sqf256Ok, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem sqf256_kappa0 : sqf256.k0n = 3979 ∧ sqf256.k0d = 6250 := by
  have h := sqf256Ok_true
  simp only [sqf256Ok, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

/-- **Level B result (sqf_n256, nref 2, κ0 = 3979/6250).**  With `R_up := F Fᵀ + δ I` built from the
exported exact dyadic `F, δ`: `R_up` is positive definite, dominates (Loewner) every matrix in the
exported enclosure of the Gram form, and `Q_R(R_up α) ≤ (1 - eps) αᵀ R_up α` for all `α` and every
matrix of `Q_R` in the exported enclosure; `eps` is the exported exact rational. -/
theorem sqf256_final :
    (rRup sqf256).PosDef ∧
    (∀ R : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ, (∀ i j, |R i j - rRm sqf256 i j| ≤ rRr sqf256 i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ (rRup sqf256 *ᵥ x)) ∧
    (∀ MQ : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ, (∀ i j, |MQ i j - rQm sqf256 i j| ≤ rQr sqf256 i j) →
        Crit (rRup sqf256) MQ (rEps sqf256)) := by
  have h := sqf256Ok_true
  simp only [sqf256Ok, Bool.and_eq_true] at h
  exact check_sound sqf256 h.2

#print axioms Lbb.final_step
#print axioms LbbCheck.check_sound
#print axioms sqf256Ok_true
#print axioms sqf256_final
