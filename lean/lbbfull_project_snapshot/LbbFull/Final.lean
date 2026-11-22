import LbbFull.Sqf64Cover
import LbbFull.Sqf256Cover

/-!
# Final end-to-end statements (square, sqf64 and sqf256)

All mesh/geometry hypotheses are discharged (decided checks + `LbbFull.MeshGen`).  What remains is
bundled into one proposition per certificate, `Enc_sqf64` / `Enc_sqf256`: existence of the
oracle objects (scalings `sc ≠ 0`, Lipschitz correctors `χ` vanishing off the square, constants `γ`)
for which the exported Gram and `Q` enclosures dominate the analytic forms.
-/

open MeasureTheory Metric Complex ComplexConjugate Matrix Function Set LbbExec LbbCheck

namespace LbbFull

open LbbReliab

/-- **Remaining hypothesis for sqf64** (oracle objects + the two Arb enclosures): there are scalings
`sc`, correctors `χ` (Lipschitz, vanishing off the square) and constants `γ` such that (b) the Gram
form of the representers lies below a matrix of the exported Gram enclosure and (c) the cell form
`Q` lies below a matrix of the exported `Q` enclosure. -/
def Enc_sqf64 : Prop :=
  ∃ (sc : Fin 286 → ℂ) (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal)
    (γ : Fin (286 + 286) → ℂ),
    (∀ b, sc b ≠ 0) ∧ (∀ j, LipschitzWith (Lχ j) (χ j)) ∧ (∀ j, ∀ z ∉ squareΩ, χ j z = 0) ∧
    (∃ R : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |R i j - rRm sqf64 i j| ≤ rRr sqf64 i j) ∧
      ∀ y : Fin sqf64.n → ℝ, gramR (volume.restrict squareΩ) Sqf64M.Tm (15919/25000 : ℝ) Sqf64M.wM Sqf64M.pasM
        (fun j => bergRep Sqf64M.ctrB Sqf64M.degB sc Sqf64M.RrB χ γ (Fin.cast sqf64_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y)) ∧
    (∃ MQ : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf64 i j| ≤ rQr sqf64 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) Sqf64M.Cm Sqf64M.wM Sqf64M.parentN
          (phiB Sqf64M.aM sc Sqf64M.idxM) Sqf64M.idxM (1/256 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf64_hn k)) ⬝ᵥ
            (MQ *ᵥ (fun k => realify c (Fin.cast sqf64_hn k))))

/-- **End-to-end (sqf64).**  The only hypothesis is `Enc_sqf64`. -/
theorem square_sqf64_kappa_le_enc (h : Enc_sqf64) : kappaOf squareΩ ≤ 15919/25000 := by
  obtain ⟨sc, χ, Lχ, γ, hsc, hχ, hχ0, hGram, hQenc⟩ := h
  exact square_sqf64_kappa_le_full sc hsc χ Lχ hχ hχ0 γ hGram hQenc

/-- Conditional consequence for `β` (sqf64): if `β² = (1 - κ)/2`, then `β² ≥ (1 - κ₀)/2`. -/
theorem square_sqf64_beta_sq_enc (h : Enc_sqf64) (β : ℝ) (hβ : β ^ 2 = (1 - kappaOf squareΩ) / 2) :
    (1 - 15919/25000) / 2 ≤ β ^ 2 := by
  have := square_sqf64_kappa_le_enc h
  rw [hβ]; linarith

/-- **Remaining hypothesis for sqf256** (oracle objects + the two Arb enclosures): there are scalings
`sc`, correctors `χ` (Lipschitz, vanishing off the square) and constants `γ` such that (b) the Gram
form of the representers lies below a matrix of the exported Gram enclosure and (c) the cell form
`Q` lies below a matrix of the exported `Q` enclosure. -/
def Enc_sqf256 : Prop :=
  ∃ (sc : Fin 286 → ℂ) (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal)
    (γ : Fin (286 + 286) → ℂ),
    (∀ b, sc b ≠ 0) ∧ (∀ j, LipschitzWith (Lχ j) (χ j)) ∧ (∀ j, ∀ z ∉ squareΩ, χ j z = 0) ∧
    (∃ R : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |R i j - rRm sqf256 i j| ≤ rRr sqf256 i j) ∧
      ∀ y : Fin sqf256.n → ℝ, gramR (volume.restrict squareΩ) Sqf256M.Tm (3979/6250 : ℝ) Sqf256M.wM Sqf256M.pasM
        (fun j => bergRep Sqf256M.ctrB Sqf256M.degB sc Sqf256M.RrB χ γ (Fin.cast sqf256_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y)) ∧
    (∃ MQ : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf256 i j| ≤ rQr sqf256 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) Sqf256M.Cm Sqf256M.wM Sqf256M.parentN
          (phiB Sqf256M.aM sc Sqf256M.idxM) Sqf256M.idxM (1/128 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf256_hn k)) ⬝ᵥ
            (MQ *ᵥ (fun k => realify c (Fin.cast sqf256_hn k))))

/-- **End-to-end (sqf256).**  The only hypothesis is `Enc_sqf256`. -/
theorem square_sqf256_kappa_le_enc (h : Enc_sqf256) : kappaOf squareΩ ≤ 3979/6250 := by
  obtain ⟨sc, χ, Lχ, γ, hsc, hχ, hχ0, hGram, hQenc⟩ := h
  exact square_sqf256_kappa_le_full sc hsc χ Lχ hχ hχ0 γ hGram hQenc

/-- Conditional consequence for `β` (sqf256): if `β² = (1 - κ)/2`, then `β² ≥ (1 - κ₀)/2`. -/
theorem square_sqf256_beta_sq_enc (h : Enc_sqf256) (β : ℝ) (hβ : β ^ 2 = (1 - kappaOf squareΩ) / 2) :
    (1 - 3979/6250) / 2 ≤ β ^ 2 := by
  have := square_sqf256_kappa_le_enc h
  rw [hβ]; linarith

end LbbFull
