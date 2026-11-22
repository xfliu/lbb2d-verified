import Mathlib
import LbbReliab.Crit

/-!
# Step (3): the finite-dimensional lemma

If `(y ⬝ v)^2 ≤ (yᵀ R y) s` for all `y`, and `R` is invertible (e.g. positive definite),
then `v = R α` with `αᵀ R α ≤ s`.
-/

open Matrix

namespace LbbReliab

theorem exists_rep_of_dual {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : IsUnit R.det) (v : n → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ y : n → ℝ, (y ⬝ᵥ v) ^ 2 ≤ (y ⬝ᵥ (R *ᵥ y)) * s) :
    ∃ α : n → ℝ, R *ᵥ α = v ∧ α ⬝ᵥ (R *ᵥ α) ≤ s := by
  have hv : R *ᵥ (R⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR, Matrix.one_mulVec]
  refine ⟨R⁻¹ *ᵥ v, hv, ?_⟩
  have h1 := h (R⁻¹ *ᵥ v)
  rw [hv] at h1 ⊢
  set x := (R⁻¹ *ᵥ v) ⬝ᵥ v
  by_contra hcon
  rw [not_le] at hcon
  have hx : 0 < x := lt_of_le_of_lt hs hcon
  nlinarith

theorem exists_rep_of_dual_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R.PosDef) (v : n → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ y : n → ℝ, (y ⬝ᵥ v) ^ 2 ≤ (y ⬝ᵥ (R *ᵥ y)) * s) :
    ∃ α : n → ℝ, R *ᵥ α = v ∧ α ⬝ᵥ (R *ᵥ α) ≤ s :=
  exists_rep_of_dual R (isUnit_iff_ne_zero.mpr hR.det_pos.ne') v s hs h

end LbbReliab
