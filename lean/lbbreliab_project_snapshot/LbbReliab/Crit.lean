import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-!
# The matrix criterion (crit) — shared interface

This small file is meant to be shared with the finite checker track.
`Crit Rup MQ ε` is the statement checked by the verifier:
`Q(Rup α) ≤ (1 - ε) αᵀ Rup α` for all `α ∈ ℝ^m`, where the real quadratic form `Q`
is given by the real `m × m` matrix `MQ` (`m = 2N`; coordinates `(Re l, Im l)` as in the
audit, index `j = s N + a`, `s = 0` real part, `s = 1` imaginary part).
-/

open Matrix

namespace LbbReliab

/-- Criterion (crit) of the paper / (M5) of the audit. -/
def Crit {m : ℕ} (Rup MQ : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) : Prop :=
  ∀ α : Fin m → ℝ, (Rup *ᵥ α) ⬝ᵥ (MQ *ᵥ (Rup *ᵥ α)) ≤ (1 - ε) * (α ⬝ᵥ (Rup *ᵥ α))

end LbbReliab
