import Mathlib

open Matrix

/-- Criterion (M5) of the matrix-weight method: for all `α`,
`Q_R(R_up α) ≤ (1 - eps) αᵀ R_up α`, where `MQ` is the matrix of the real quadratic form `Q_R`. -/
def Crit {m : ℕ} (Rup MQ : Matrix (Fin m) (Fin m) ℝ) (eps : ℝ) : Prop :=
  ∀ α : Fin m → ℝ, (Rup *ᵥ α) ⬝ᵥ (MQ *ᵥ (Rup *ᵥ α)) ≤ (1 - eps) * (α ⬝ᵥ (Rup *ᵥ α))
