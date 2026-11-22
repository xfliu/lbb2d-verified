import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-!
# The matrix criterion (crit) — the ONE shared declaration

Used by both the checker (`Lbbcheck`, `check_sound`) and the reliability theorem (`LbbReliab`).
-/

open Matrix

/-- Criterion (crit) of the paper / (M5) of the audit: for all `α`,
`Q(R_up α) ≤ (1 - eps) αᵀ R_up α`, where `MQ` is the matrix of the real quadratic form `Q`. -/
def Crit {m : ℕ} (Rup MQ : Matrix (Fin m) (Fin m) ℝ) (eps : ℝ) : Prop :=
  ∀ α : Fin m → ℝ, (Rup *ᵥ α) ⬝ᵥ (MQ *ᵥ (Rup *ᵥ α)) ≤ (1 - eps) * (α ⬝ᵥ (Rup *ᵥ α))
