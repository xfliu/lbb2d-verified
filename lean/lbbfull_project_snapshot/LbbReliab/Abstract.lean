import Mathlib
import LbbReliab.Crit
import LbbReliab.FinDim

/-!
# Abstract reliability theorem (logical core, no measure theory)

`F` is an arbitrary type of "functions", `S ⊆ F`. The functionals are arbitrary real-valued maps:
* `A f`   stands for `Re ∫ f²`,
* `Nrm f` stands for `∫ |f|²`,
* `qn f`  stands for `‖f‖_q²`,
* `act f` stands for `∑_{active T} Re (w_T ∫_T f²)`,
* `L f ∈ ℝ^m` stands for the realified Taylor functionals `ℓ̂(f)`,
* `rem f` stands for the Taylor remainder term `∑_cells |w|(1+1/η)‖f - t‖²`.
-/

open Matrix

namespace LbbReliab

/-- Assembly (7) without phase rotation: from the identity (6), the duality bound (2)+(H-Up),
the cell bound (4)+(5) and (crit) one gets `Re ∫ f² ≤ κ₀ ‖f‖²`. -/
theorem abstract_reliability {F : Type*} {m : ℕ} (S : Set F)
    (A Nrm qn act : F → ℝ) (L : F → Fin m → ℝ)
    (Rup MQ : Matrix (Fin m) (Fin m) ℝ) (κ0 ε : ℝ)
    (hε1 : ε ≤ 1) (hR : IsUnit Rup.det)
    (hid : ∀ f ∈ S, A f - κ0 * Nrm f = act f - qn f)
    (hqn : ∀ f ∈ S, 0 ≤ qn f)
    (hdual : ∀ f ∈ S, ∀ y : Fin m → ℝ, (y ⬝ᵥ L f) ^ 2 ≤ (y ⬝ᵥ (Rup *ᵥ y)) * qn f)
    (hcell : ∀ f ∈ S, act f ≤ L f ⬝ᵥ (MQ *ᵥ L f) + ε * qn f)
    (hcrit : Crit Rup MQ ε) :
    ∀ f ∈ S, A f ≤ κ0 * Nrm f := by
  intro f hf
  obtain ⟨α, hα, hαs⟩ := exists_rep_of_dual Rup hR (L f) (qn f) (hqn f hf) (hdual f hf)
  have h1 := hcell f hf
  have h2 := hcrit α
  rw [hα] at h2 hαs
  have h3 : (1 - ε) * (α ⬝ᵥ L f) ≤ (1 - ε) * qn f :=
    mul_le_mul_of_nonneg_left hαs (by linarith)
  have h4 := hid f hf
  nlinarith

/-- Variant with the cell inequality split into the Young/Taylor part and the remainder part. -/
theorem abstract_reliability' {F : Type*} {m : ℕ} (S : Set F)
    (A Nrm qn act rem Qv : F → ℝ) (L : F → Fin m → ℝ)
    (Rup MQ : Matrix (Fin m) (Fin m) ℝ) (κ0 ε : ℝ)
    (hε1 : ε ≤ 1) (hR : IsUnit Rup.det)
    (hid : ∀ f ∈ S, A f - κ0 * Nrm f = act f - qn f)
    (hqn : ∀ f ∈ S, 0 ≤ qn f)
    (hdual : ∀ f ∈ S, ∀ y : Fin m → ℝ, (y ⬝ᵥ L f) ^ 2 ≤ (y ⬝ᵥ (Rup *ᵥ y)) * qn f)
    (hyoung : ∀ f ∈ S, act f ≤ Qv f + rem f)
    (hQ : ∀ f ∈ S, Qv f ≤ L f ⬝ᵥ (MQ *ᵥ L f))
    (hrem : ∀ f ∈ S, rem f ≤ ε * qn f)
    (hcrit : Crit Rup MQ ε) :
    ∀ f ∈ S, A f ≤ κ0 * Nrm f :=
  abstract_reliability S A Nrm qn act L Rup MQ κ0 ε hε1 hR hid hqn hdual
    (fun f hf => by linarith [hyoung f hf, hQ f hf, hrem f hf]) hcrit

end LbbReliab
