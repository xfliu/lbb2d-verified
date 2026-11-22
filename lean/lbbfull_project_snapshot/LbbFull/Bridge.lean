import Mathlib
import LbbReliab.Bergman.Assemble

/-!
# Bridge: the checker's conclusion ⇒ `κ(Ω) ≤ κ₀`
-/

open MeasureTheory Metric Complex ComplexConjugate Matrix Function Set

namespace LbbFull

open LbbReliab

/-- The Friedrichs constant `κ(Ω) = sup { |∫_Ω f²| / ∫_Ω |f|² : f ∈ A²₀(Ω), f ≠ 0 }`. -/
noncomputable def kappaOf (Ω : Set ℂ) : ℝ :=
  sSup {s : ℝ | ∃ f ∈ bergman0 Ω, 0 < ∫ x in Ω, ‖f x‖ ^ 2 ∧
    s = ‖∫ x in Ω, f x ^ 2‖ / ∫ x in Ω, ‖f x‖ ^ 2}

/-- From the checker's conclusion (PosDef, Loewner domination of the Gram enclosure, `Crit` on the
Q enclosure) plus (b) the Gram form is dominated by a matrix of the enclosure and (c) the cell form `Q` is
dominated by a matrix of the Q enclosure (e.g. `MQcells` itself, by `Qint_eq_MQcells`), `κ(Ω) ≤ κ₀`.  The checker's matrices live on `Fin n`, `n = N + N`. -/
theorem kappa_le_of_check
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set ℂ)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂(volume.restrict Ω), x ∈ ⋃ i, T i) (hTfr : ∀ i, volume (frontier (T i)) = 0)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (κ0 : ℝ) (hκ0 : 0 < κ0) (hpas : ∀ i, passive i → ‖w i‖ < κ0)
    (m : ℂ → ℂ) (Lm : NNReal) (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ Ω, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    {J : Type*} [Fintype J] (C : J → Set ℂ) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (a : J → ℂ) (r Rd : J → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < Rd j)
    (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (hDΩ : ∀ j, ball (a j) (Rd j) ⊆ Ω)
    (p : ℕ) {N : ℕ} (ctr : Fin N → ℂ) (deg : Fin N → ℕ) (sc : Fin N → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (idx : J → Fin (p + 1) → Fin N) (hidx_c : ∀ j n, ctr (idx j n) = a j)
    (hidx_d : ∀ j n, deg (idx j n) = n)
    (Rr : Fin N → ℝ) (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ Ω)
    (χ : Fin (N + N) → ℂ → ℂ) (Lχ : Fin (N + N) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ Ω, χ j z = 0) (γ : Fin (N + N) → ℂ)
    (η ε : ℝ) (hη : 0 < η)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / η) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ ε * cT κ0 w passive i)
    {n : ℕ} (hn : n = N + N) (Rup Rm Rrad Qm Qrad : Matrix (Fin n) (Fin n) ℝ)
    (hcheck : Rup.PosDef ∧
      (∀ R : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |R i j - Rm i j| ≤ Rrad i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ (Rup *ᵥ x)) ∧
      (∀ MQ : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |MQ i j - Qm i j| ≤ Qrad i j) → Crit Rup MQ ε))
    (heps : 0 ≤ ε ∧ ε ≤ 1)
    (hGram : ∃ R : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |R i j - Rm i j| ≤ Rrad i j) ∧
      ∀ y : Fin n → ℝ, gramR (volume.restrict Ω) T κ0 w passive
        (fun j => bergRep ctr deg sc Rr χ γ (Fin.cast hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |MQ i j - Qm i j| ≤ Qrad i j) ∧
      ∀ c : Fin N → ℂ, Qint (volume.restrict Ω) C w parent (phiB a sc idx) idx η c
        ≤ (fun k => realify c (Fin.cast hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast hn k)))) :
    kappaOf Ω ≤ κ0 := by
  subst hn
  simp only [Fin.cast_eq_self] at hGram hQenc
  obtain ⟨hpd, hdom, hcr⟩ := hcheck
  obtain ⟨R, hRenc, hRg⟩ := hGram
  obtain ⟨MQ, hMQenc, hMQ⟩ := hQenc
  exact kappa_le_bergman hΩ hΩb T hTm hTd hTc hTfr w passive κ0 hκ0 hpas m Lm hm hm0 hm_aff
    C parent hCm hCd hCpar hCcov a r Rd hr0 hrR hCball hDΩ p ctr deg sc hsc idx hidx_c hidx_d
    Rr hRr hRrΩ χ Lχ hχ hχ0 γ η ε hη heps.1 heps.2 hρ Rup hpd
    (fun y => (hRg y).trans (hdom R hRenc y))
    MQ hMQ (hcr _ hMQenc)

end LbbFull
