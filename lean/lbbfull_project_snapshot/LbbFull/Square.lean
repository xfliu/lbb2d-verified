import Mathlib
import LbbFull.Bridge
import LbbFull.EpsEval
import Lbbcheck.CertSqf64
import Lbbcheck.CertSqf256

/-!
# End-to-end certificates for the square `(-1,1)²`
-/

open MeasureTheory Metric Complex ComplexConjugate Matrix Function Set LbbExec LbbCheck

namespace LbbFull

open LbbReliab

/-- The open square `(-1,1)² ⊆ ℂ`. -/
def squareΩ : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1 : ℝ) 1 ∧ z.im ∈ Ioo (-1 : ℝ) 1}

lemma isOpen_squareΩ : IsOpen squareΩ :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

lemma isBounded_squareΩ : Bornology.IsBounded squareΩ := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  have h2 : |z.re| < 1 := abs_lt.mpr ⟨hz.1.1, hz.1.2⟩
  have h3 : |z.im| < 1 := abs_lt.mpr ⟨hz.2.1, hz.2.2⟩
  linarith

theorem sqf64_hn : sqf64.n = 286 + 286 := by rw [sqf64_n]
theorem sqf256_hn : sqf256.n = 286 + 286 := by rw [sqf256_n]

/-- **End-to-end certificate (sqf_n256.npz, nref 2).**  Remaining hypotheses: (a) data/geometry of triangles,
cells, disks, multiplier and correctors; (b) `hGram`: the Gram form of the explicit representers is
dominated by some matrix of the exported Gram enclosure; (c) `hQenc`: the cell form `Q` is dominated by
a matrix of the exported Q enclosure (the verifier's Q uses `wbar_T ≥ |w_T|` in its H-part).  Everything numerical is decided by the checker (`sqf256_final`) and by
`sqf256EpsOk`. -/
theorem square_sqf256_kappa_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set ℂ)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, T i) (hTfr : ∀ i, volume (frontier (T i)) = 0)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (hpas : ∀ i, passive i → ‖w i‖ < (3979/6250 : ℝ))
    (m : ℂ → ℂ) (Lm : NNReal) (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ squareΩ, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    {J : Type*} [Fintype J] (C : J → Set ℂ) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (a : J → ℂ) (r Rd : J → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < Rd j)
    (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (hDΩ : ∀ j, ball (a j) (Rd j) ⊆ squareΩ)
    (p : ℕ) (ctr : Fin 286 → ℂ) (deg : Fin 286 → ℕ) (sc : Fin 286 → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (idx : J → Fin (p + 1) → Fin 286) (hidx_c : ∀ j n, ctr (idx j n) = a j)
    (hidx_d : ∀ j n, deg (idx j n) = n)
    (Rr : Fin 286 → ℝ) (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ squareΩ)
    (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ squareΩ, χ j z = 0) (γ : Fin (286 + 286) → ℂ)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / (1/128 : ℝ)) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ rEps sqf256 * cT (3979/6250 : ℝ) w passive i)
    (hGram : ∃ R : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |R i j - rRm sqf256 i j| ≤ rRr sqf256 i j) ∧
      ∀ y : Fin sqf256.n → ℝ, gramR (volume.restrict squareΩ) T (3979/6250 : ℝ) w passive
        (fun j => bergRep ctr deg sc Rr χ γ (Fin.cast sqf256_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf256 i j| ≤ rQr sqf256 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) C w parent (phiB a sc idx) idx (1/128 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf256_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf256_hn k)))) :
    kappaOf squareΩ ≤ 3979/6250 :=
  kappa_le_of_check isOpen_squareΩ isBounded_squareΩ T hTm hTd hTc hTfr w passive (3979/6250 : ℝ) (by norm_num) hpas m Lm hm hm0 hm_aff
    C parent hCm hCd hCpar hCcov a r Rd hr0 hrR hCball hDΩ p ctr deg sc hsc idx hidx_c hidx_d
    Rr hRr hRrΩ χ Lχ hχ hχ0 γ (1/128 : ℝ) (rEps sqf256) (by norm_num) hρ sqf256_hn
    (rRup sqf256) (rRm sqf256) (rRr sqf256) (rQm sqf256) (rQr sqf256) sqf256_final
    (rEps_bounds sqf256 sqf256EpsOk) hGram hQenc

/-- Conditional consequence for `β`: if `β² = (1 - κ)/2` (not formalised here), then
`β² ≥ (1 - κ₀)/2`. -/
theorem square_sqf256_beta_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set ℂ)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, T i) (hTfr : ∀ i, volume (frontier (T i)) = 0)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (hpas : ∀ i, passive i → ‖w i‖ < (3979/6250 : ℝ))
    (m : ℂ → ℂ) (Lm : NNReal) (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ squareΩ, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    {J : Type*} [Fintype J] (C : J → Set ℂ) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (a : J → ℂ) (r Rd : J → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < Rd j)
    (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (hDΩ : ∀ j, ball (a j) (Rd j) ⊆ squareΩ)
    (p : ℕ) (ctr : Fin 286 → ℂ) (deg : Fin 286 → ℕ) (sc : Fin 286 → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (idx : J → Fin (p + 1) → Fin 286) (hidx_c : ∀ j n, ctr (idx j n) = a j)
    (hidx_d : ∀ j n, deg (idx j n) = n)
    (Rr : Fin 286 → ℝ) (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ squareΩ)
    (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ squareΩ, χ j z = 0) (γ : Fin (286 + 286) → ℂ)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / (1/128 : ℝ)) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ rEps sqf256 * cT (3979/6250 : ℝ) w passive i)
    (hGram : ∃ R : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |R i j - rRm sqf256 i j| ≤ rRr sqf256 i j) ∧
      ∀ y : Fin sqf256.n → ℝ, gramR (volume.restrict squareΩ) T (3979/6250 : ℝ) w passive
        (fun j => bergRep ctr deg sc Rr χ γ (Fin.cast sqf256_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf256 i j| ≤ rQr sqf256 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) C w parent (phiB a sc idx) idx (1/128 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf256_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf256_hn k))))
    (β : ℝ) (hβ : β ^ 2 = (1 - kappaOf squareΩ) / 2) :
    (1 - 3979/6250) / 2 ≤ β ^ 2 := by
  have h := kappa_le_of_check isOpen_squareΩ isBounded_squareΩ T hTm hTd hTc hTfr w passive (3979/6250 : ℝ) (by norm_num) hpas m Lm hm hm0 hm_aff
        C parent hCm hCd hCpar hCcov a r Rd hr0 hrR hCball hDΩ p ctr deg sc hsc idx hidx_c hidx_d
        Rr hRr hRrΩ χ Lχ hχ hχ0 γ (1/128 : ℝ) (rEps sqf256) (by norm_num) hρ sqf256_hn
        (rRup sqf256) (rRm sqf256) (rRr sqf256) (rQm sqf256) (rQr sqf256) sqf256_final
        (rEps_bounds sqf256 sqf256EpsOk) hGram hQenc
  rw [hβ]
  linarith

/-- **End-to-end certificate (sqf_n64.npz, nref 1).**  Remaining hypotheses: (a) data/geometry of triangles,
cells, disks, multiplier and correctors; (b) `hGram`: the Gram form of the explicit representers is
dominated by some matrix of the exported Gram enclosure; (c) `hQenc`: the cell form `Q` is dominated by
a matrix of the exported Q enclosure (the verifier's Q uses `wbar_T ≥ |w_T|` in its H-part).  Everything numerical is decided by the checker (`sqf64_final`) and by
`sqf64EpsOk`. -/
theorem square_sqf64_kappa_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set ℂ)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, T i) (hTfr : ∀ i, volume (frontier (T i)) = 0)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (hpas : ∀ i, passive i → ‖w i‖ < (15919/25000 : ℝ))
    (m : ℂ → ℂ) (Lm : NNReal) (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ squareΩ, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    {J : Type*} [Fintype J] (C : J → Set ℂ) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (a : J → ℂ) (r Rd : J → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < Rd j)
    (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (hDΩ : ∀ j, ball (a j) (Rd j) ⊆ squareΩ)
    (p : ℕ) (ctr : Fin 286 → ℂ) (deg : Fin 286 → ℕ) (sc : Fin 286 → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (idx : J → Fin (p + 1) → Fin 286) (hidx_c : ∀ j n, ctr (idx j n) = a j)
    (hidx_d : ∀ j n, deg (idx j n) = n)
    (Rr : Fin 286 → ℝ) (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ squareΩ)
    (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ squareΩ, χ j z = 0) (γ : Fin (286 + 286) → ℂ)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / (1/256 : ℝ)) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ rEps sqf64 * cT (15919/25000 : ℝ) w passive i)
    (hGram : ∃ R : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |R i j - rRm sqf64 i j| ≤ rRr sqf64 i j) ∧
      ∀ y : Fin sqf64.n → ℝ, gramR (volume.restrict squareΩ) T (15919/25000 : ℝ) w passive
        (fun j => bergRep ctr deg sc Rr χ γ (Fin.cast sqf64_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf64 i j| ≤ rQr sqf64 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) C w parent (phiB a sc idx) idx (1/256 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf64_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf64_hn k)))) :
    kappaOf squareΩ ≤ 15919/25000 :=
  kappa_le_of_check isOpen_squareΩ isBounded_squareΩ T hTm hTd hTc hTfr w passive (15919/25000 : ℝ) (by norm_num) hpas m Lm hm hm0 hm_aff
    C parent hCm hCd hCpar hCcov a r Rd hr0 hrR hCball hDΩ p ctr deg sc hsc idx hidx_c hidx_d
    Rr hRr hRrΩ χ Lχ hχ hχ0 γ (1/256 : ℝ) (rEps sqf64) (by norm_num) hρ sqf64_hn
    (rRup sqf64) (rRm sqf64) (rRr sqf64) (rQm sqf64) (rQr sqf64) sqf64_final
    (rEps_bounds sqf64 sqf64EpsOk) hGram hQenc

/-- Conditional consequence for `β`: if `β² = (1 - κ)/2` (not formalised here), then
`β² ≥ (1 - κ₀)/2`. -/
theorem square_sqf64_beta_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set ℂ)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, T i) (hTfr : ∀ i, volume (frontier (T i)) = 0)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (hpas : ∀ i, passive i → ‖w i‖ < (15919/25000 : ℝ))
    (m : ℂ → ℂ) (Lm : NNReal) (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ squareΩ, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    {J : Type*} [Fintype J] (C : J → Set ℂ) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (a : J → ℂ) (r Rd : J → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < Rd j)
    (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (hDΩ : ∀ j, ball (a j) (Rd j) ⊆ squareΩ)
    (p : ℕ) (ctr : Fin 286 → ℂ) (deg : Fin 286 → ℕ) (sc : Fin 286 → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (idx : J → Fin (p + 1) → Fin 286) (hidx_c : ∀ j n, ctr (idx j n) = a j)
    (hidx_d : ∀ j n, deg (idx j n) = n)
    (Rr : Fin 286 → ℝ) (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ squareΩ)
    (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ squareΩ, χ j z = 0) (γ : Fin (286 + 286) → ℂ)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / (1/256 : ℝ)) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ rEps sqf64 * cT (15919/25000 : ℝ) w passive i)
    (hGram : ∃ R : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |R i j - rRm sqf64 i j| ≤ rRr sqf64 i j) ∧
      ∀ y : Fin sqf64.n → ℝ, gramR (volume.restrict squareΩ) T (15919/25000 : ℝ) w passive
        (fun j => bergRep ctr deg sc Rr χ γ (Fin.cast sqf64_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf64 i j| ≤ rQr sqf64 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) C w parent (phiB a sc idx) idx (1/256 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf64_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf64_hn k))))
    (β : ℝ) (hβ : β ^ 2 = (1 - kappaOf squareΩ) / 2) :
    (1 - 15919/25000) / 2 ≤ β ^ 2 := by
  have h := kappa_le_of_check isOpen_squareΩ isBounded_squareΩ T hTm hTd hTc hTfr w passive (15919/25000 : ℝ) (by norm_num) hpas m Lm hm hm0 hm_aff
        C parent hCm hCd hCpar hCcov a r Rd hr0 hrR hCball hDΩ p ctr deg sc hsc idx hidx_c hidx_d
        Rr hRr hRrΩ χ Lχ hχ hχ0 γ (1/256 : ℝ) (rEps sqf64) (by norm_num) hρ sqf64_hn
        (rRup sqf64) (rRm sqf64) (rRr sqf64) (rQm sqf64) (rQr sqf64) sqf64_final
        (rEps_bounds sqf64 sqf64EpsOk) hGram hQenc
  rw [hβ]
  linarith

end LbbFull
