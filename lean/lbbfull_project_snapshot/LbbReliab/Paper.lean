import Mathlib
import LbbReliab.Main

/-!
# Paper form: `N` complex representers and the Gram form over `y ∈ ℂ^N`

The paper states (H-Rep) as `ℓ_a(f) = ∫ f k̄_a` with complex `k_a` (`a < N`) and the Gram form
`𝓡(y) = ∫ q*(Σ_a y_a k_a)` for `y ∈ ℂ^N`. The implementation (audit (M3)) uses `2N` real
functionals with their own correctors; `reliability` in `Main.lean` is stated for that general
real form. Here the paper form is derived from it with `K_(0,a) = k_a`, `K_(1,a) = i k_a`.
-/

open MeasureTheory Complex ComplexConjugate Matrix Function

namespace LbbReliab

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- `2N` real representers from `N` complex ones: `K_(0,a) = k_a`, `K_(1,a) = i k_a`. -/
def realReps {N : ℕ} (k : Fin N → α → ℂ) : Fin (N + N) → α → ℂ :=
  fun j => Sum.elim (fun a => k a) (fun a x => Complex.I * k a x) (finSumFinEquiv.symm j)

lemma realReps_inl {N : ℕ} (k : Fin N → α → ℂ) (a : Fin N) :
    realReps k (finSumFinEquiv (Sum.inl a)) = k a := by
  unfold realReps; rw [Equiv.symm_apply_apply]; rfl

lemma realReps_inr {N : ℕ} (k : Fin N → α → ℂ) (a : Fin N) :
    realReps k (finSumFinEquiv (Sum.inr a)) = fun x => Complex.I * k a x := by
  unfold realReps; rw [Equiv.symm_apply_apply]; rfl

/-- The Gram form (gram) of the paper, `𝓡(y) = Σ_i ∫_{T_i} q_i*(Σ_a y_a k_a)`, `y ∈ ℂ^N`. -/
def gramC (μ : Measure α) {ι : Type*} [Fintype ι] (T : ι → Set α) (κ0 : ℝ) (w : ι → ℂ)
    (passive : ι → Prop) [DecidablePred passive] {N : ℕ} (k : Fin N → α → ℂ) (y : Fin N → ℂ) : ℝ :=
  ∑ i, ∫ x in T i, qTdual κ0 w passive i (∑ a, y a * k a x) ∂μ

lemma memLp_realReps {μ : Measure α} {N : ℕ} {k : Fin N → α → ℂ} (hk : ∀ a, MemLp (k a) 2 μ) :
    ∀ j, MemLp (realReps k j) 2 μ := by
  intro j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl a => rw [realReps_inl]; exact hk a
  | inr a => rw [realReps_inr]; exact (hk a).const_mul Complex.I

lemma rep_realReps {μ : Measure α} {N : ℕ} {k : Fin N → α → ℂ} {lf : Fin N → ℂ} {f : α → ℂ}
    (hRepC : ∀ a, lf a = ∫ x, f x * conj (k a x) ∂μ) (j : Fin (N + N)) :
    realify lf j = (∫ x, f x * conj (realReps k j x) ∂μ).re := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl a => rw [realify_inl, realReps_inl, hRepC a]
  | inr a =>
    rw [realify_inr, realReps_inr, hRepC a]
    have e : ∀ x, f x * conj (Complex.I * k a x) = -Complex.I * (f x * conj (k a x)) := by
      intro x; rw [map_mul, Complex.conj_I]; ring
    simp_rw [e]
    rw [integral_const_mul]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring

lemma gramR_realReps {μ : Measure α} {ι : Type*} [Fintype ι] (T : ι → Set α) (κ0 : ℝ)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive] {N : ℕ} (k : Fin N → α → ℂ)
    (y : Fin (N + N) → ℝ) :
    gramR μ T κ0 w passive (realReps k) y = gramC μ T κ0 w passive k (complexify y) := by
  unfold gramR gramC
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext x
  congr 1
  rw [sum_fin_add]
  simp only [realReps_inl, realReps_inr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [complexify]
  rw [Complex.mk_eq_add_mul_I]
  ring

lemma hUp_of_hUpC {μ : Measure α} {ι : Type*} [Fintype ι] {T : ι → Set α} {κ0 : ℝ}
    {w : ι → ℂ} {passive : ι → Prop} [DecidablePred passive] {N : ℕ} {k : Fin N → α → ℂ}
    {Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ}
    (hUpC : ∀ y : Fin N → ℂ, gramC μ T κ0 w passive k y ≤ realify y ⬝ᵥ (Rup *ᵥ realify y)) :
    ∀ y, gramR μ T κ0 w passive (realReps k) y ≤ y ⬝ᵥ (Rup *ᵥ y) := by
  intro y
  rw [gramR_realReps]
  have := hUpC (complexify y)
  rwa [realify_complexify] at this

/-- **Reliability theorem, paper form** (Theorem `thm:rel`, complex representers `k_a`,
Gram form over `ℂ^N`). -/
theorem reliability_paper
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set (α → ℂ))
    (hS2 : ∀ f ∈ S, MemLp f 2 μ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set α)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (κ0 : ℝ) (hκ0 : 0 < κ0) (hpas : ∀ i, passive i → ‖w i‖ < κ0)
    (hMI : ∀ f ∈ S, ∫ x, f x ^ 2 ∂μ = ∑ i, w i * ∫ x in T i, f x ^ 2 ∂μ)
    {J : Type*} [Fintype J] (C : J → Set α) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    {N : ℕ} (l : (α → ℂ) → Fin N → ℂ) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (hφ : ∀ j n, MemLp (φ j n) 2 (μ.restrict (C j)))
    (D : J → Set α) (hDm : ∀ j, MeasurableSet (D j)) (θ : J → ℝ) (p : ℕ)
    (hTay : ∀ f ∈ S, ∀ j, ∫ x in C j, ‖f x - tpoly φ idx j (l f) x‖ ^ 2 ∂μ
        ≤ θ j ^ (2 * p + 4) * ∫ x in D j, ‖f x‖ ^ 2 ∂μ)
    (η ε : ℝ) (hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho D (fun j => ‖w (parent j)‖ * (1 + 1 / η) * θ j ^ (2 * p + 4)) x
          ≤ ε * cT κ0 w passive i)
    (k : Fin N → α → ℂ) (hk : ∀ a, MemLp (k a) 2 μ)
    (hRepC : ∀ f ∈ S, ∀ a, l f a = ∫ x, f x * conj (k a x) ∂μ)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUpC : ∀ y : Fin N → ℂ, gramC μ T κ0 w passive k y ≤ realify y ⬝ᵥ (Rup *ᵥ realify y))
    (hSrot : ∀ f ∈ S, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ S)
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint μ C w parent φ idx η c ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    ∀ f ∈ S, ‖∫ x, f x ^ 2 ∂μ‖ ≤ κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ :=
  reliability μ S hS2 T hTm hTd hTc w passive κ0 hκ0 hpas hMI C parent hCm hCd hCpar hCcov l φ idx hφ D hDm θ p hTay η ε hη hε0 hε1 hρ (realReps k) (memLp_realReps hk) (fun f hf => rep_realReps (hRepC f hf)) Rup hRup (hUp_of_hUpC hUpC) hSrot MQ hQ hcrit

/-- Paper form, supremum version: `κ ≤ κ₀`. -/
theorem kappa_le_paper
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set (α → ℂ))
    (hS2 : ∀ f ∈ S, MemLp f 2 μ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set α)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (κ0 : ℝ) (hκ0 : 0 < κ0) (hpas : ∀ i, passive i → ‖w i‖ < κ0)
    (hMI : ∀ f ∈ S, ∫ x, f x ^ 2 ∂μ = ∑ i, w i * ∫ x in T i, f x ^ 2 ∂μ)
    {J : Type*} [Fintype J] (C : J → Set α) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    {N : ℕ} (l : (α → ℂ) → Fin N → ℂ) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (hφ : ∀ j n, MemLp (φ j n) 2 (μ.restrict (C j)))
    (D : J → Set α) (hDm : ∀ j, MeasurableSet (D j)) (θ : J → ℝ) (p : ℕ)
    (hTay : ∀ f ∈ S, ∀ j, ∫ x in C j, ‖f x - tpoly φ idx j (l f) x‖ ^ 2 ∂μ
        ≤ θ j ^ (2 * p + 4) * ∫ x in D j, ‖f x‖ ^ 2 ∂μ)
    (η ε : ℝ) (hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho D (fun j => ‖w (parent j)‖ * (1 + 1 / η) * θ j ^ (2 * p + 4)) x
          ≤ ε * cT κ0 w passive i)
    (k : Fin N → α → ℂ) (hk : ∀ a, MemLp (k a) 2 μ)
    (hRepC : ∀ f ∈ S, ∀ a, l f a = ∫ x, f x * conj (k a x) ∂μ)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUpC : ∀ y : Fin N → ℂ, gramC μ T κ0 w passive k y ≤ realify y ⬝ᵥ (Rup *ᵥ realify y))
    (hSrot : ∀ f ∈ S, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ S)
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint μ C w parent φ idx η c ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    sSup {r : ℝ | ∃ f ∈ S, 0 < ∫ x, ‖f x‖ ^ 2 ∂μ ∧
        r = ‖∫ x, f x ^ 2 ∂μ‖ / ∫ x, ‖f x‖ ^ 2 ∂μ} ≤ κ0 :=
  kappa_le μ S hS2 T hTm hTd hTc w passive κ0 hκ0 hpas hMI C parent hCm hCd hCpar hCcov l φ idx hφ D hDm θ p hTay η ε hη hε0 hε1 hρ (realReps k) (memLp_realReps hk) (fun f hf => rep_realReps (hRepC f hf)) Rup hRup (hUp_of_hUpC hUpC) hSrot MQ hQ hcrit

end

end LbbReliab
