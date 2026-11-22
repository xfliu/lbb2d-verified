import Mathlib
import LbbReliab.Abstract
import LbbReliab.Cells

/-!
# Reliability theorem of the matrix-weight certificate (Theorem `thm:rel` of the paper)

Measure-theoretic layer. `μ` is any measure (e.g. Lebesgue measure restricted to a bounded
measurable `Ω ⊆ ℂ`), `S` a set of functions (the mean-zero Bergman space), of which only the
properties listed as hypotheses are used.
-/

open MeasureTheory Complex ComplexConjugate Function Matrix

namespace LbbReliab

noncomputable section

section Forms

variable {ι : Type*} (κ0 : ℝ) (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]

/-- `q_i(z)`: `κ₀|z|² - Re(w_i z²)` on passive, `κ₀|z|²` on active triangles. -/
def qT (i : ι) (z : ℂ) : ℝ :=
  if passive i then κ0 * ‖z‖ ^ 2 - (w i * z ^ 2).re else κ0 * ‖z‖ ^ 2

/-- `q_i*(x)`: `(κ₀|x|² + Re(w_i x²))/(κ₀² - |w_i|²)` on passive, `|x|²/κ₀` on active triangles. -/
def qTdual (i : ι) (x : ℂ) : ℝ :=
  if passive i then (κ0 * ‖x‖ ^ 2 + (w i * x ^ 2).re) / (κ0 ^ 2 - ‖w i‖ ^ 2) else ‖x‖ ^ 2 / κ0

/-- `c_i = κ₀ - |w_i|` (passive), `κ₀` (active). -/
def cT (i : ι) : ℝ := if passive i then κ0 - ‖w i‖ else κ0

/-- Effective weight in the form: `w_i` on passive, `0` on active triangles. -/
def wq (i : ι) : ℂ := if passive i then w i else 0

lemma qT_eq (i : ι) (z : ℂ) : qT κ0 w passive i z = qform κ0 (wq w passive i) z := by
  unfold qT wq qform
  split_ifs <;> simp

lemma qTdual_eq (hκ : κ0 ≠ 0) (i : ι) (x : ℂ) :
    qTdual κ0 w passive i x = qdual κ0 (wq w passive i) x := by
  unfold qTdual wq
  split_ifs
  · rfl
  · rw [qdual_zero hκ]

lemma cT_eq (i : ι) : cT κ0 w passive i = κ0 - ‖wq w passive i‖ := by
  unfold cT wq
  split_ifs <;> simp

lemma wq_lt (hκ : 0 < κ0) (hpas : ∀ i, passive i → ‖w i‖ < κ0) (i : ι) :
    ‖wq w passive i‖ < κ0 := by
  unfold wq
  split_ifs with h
  · exact hpas i h
  · simpa using hκ

end Forms

variable {α : Type*} [MeasurableSpace α]

/-- `‖f‖_q² = Σ_i ∫_{T_i} q_i(f)`. -/
def qnorm (μ : Measure α) {ι : Type*} [Fintype ι] (T : ι → Set α) (κ0 : ℝ) (w : ι → ℂ)
    (passive : ι → Prop) [DecidablePred passive] (f : α → ℂ) : ℝ :=
  ∑ i, ∫ x in T i, qT κ0 w passive i (f x) ∂μ

/-- Gram form `𝓡(y) = Σ_i ∫_{T_i} q_i*(Σ_a y_a K_a)` for real coefficients `y ∈ ℝ^m`. -/
def gramR (μ : Measure α) {ι : Type*} [Fintype ι] (T : ι → Set α) (κ0 : ℝ) (w : ι → ℂ)
    (passive : ι → Prop) [DecidablePred passive] {m : ℕ} (K : Fin m → α → ℂ) (y : Fin m → ℝ) : ℝ :=
  ∑ i, ∫ x in T i, qTdual κ0 w passive i (∑ a, (y a : ℂ) * K a x) ∂μ

/-- Step (6): the identity (goal) of the paper. -/
lemma identity_goal {μ : Measure α} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {T : ι → Set α} (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i) (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (κ0 : ℝ) {C : J → Set α} (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    {f : α → ℂ} (hf : MemLp f 2 μ)
    (hMI : ∫ x, f x ^ 2 ∂μ = ∑ i, w i * ∫ x in T i, f x ^ 2 ∂μ) :
    (∫ x, f x ^ 2 ∂μ).re - κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ
      = ∑ j, (w (parent j) * ∫ x in C j, f x ^ 2 ∂μ).re - qnorm μ T κ0 w passive f := by
  rw [cells_regroup parent passive hCm hCd hCpar hCcov w (int_sq hf), hMI, Complex.re_sum,
    integral_eq_sum_parts hTm hTd hTc (int_normsq hf), Finset.mul_sum]
  unfold qnorm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq : ∫ x in T i, qT κ0 w passive i (f x) ∂μ
      = κ0 * ∫ x in T i, ‖f x‖ ^ 2 ∂μ - (wq w passive i * ∫ x in T i, f x ^ 2 ∂μ).re := by
    simp_rw [qT_eq]
    exact integral_qform κ0 _ (hf.restrict _)
  rw [hq]
  unfold wq
  split_ifs
  · ring
  · simp only [zero_mul, Complex.zero_re]
    ring

/-- Reliability, real-part form: under the hypotheses of the certificate,
`Re ∫ f² ≤ κ₀ ∫ |f|²` for every `f ∈ S`. -/
theorem re_reliability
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
    (K : Fin (N + N) → α → ℂ) (hK : ∀ a, MemLp (K a) 2 μ)
    (hRep : ∀ f ∈ S, ∀ a, realify (l f) a = (∫ x, f x * conj (K a x) ∂μ).re)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUp : ∀ y, gramR μ T κ0 w passive K y ≤ y ⬝ᵥ (Rup *ᵥ y))
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint μ C w parent φ idx η c ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    ∀ f ∈ S, (∫ x, f x ^ 2 ∂μ).re ≤ κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hwq := wq_lt κ0 w passive hκ0 hpas
  have hqn_eq : ∀ f, qnorm μ T κ0 w passive f
      = ∑ i, ∫ x in T i, qform κ0 (wq w passive i) (f x) ∂μ := by
    intro f; unfold qnorm; simp_rw [qT_eq]
  have hqn : ∀ f ∈ S, 0 ≤ qnorm μ T κ0 w passive f := by
    intro f _
    rw [hqn_eq]
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => qform_nonneg (hwq i).le _
  refine abstract_reliability' S (fun f => (∫ x, f x ^ 2 ∂μ).re) (fun f => ∫ x, ‖f x‖ ^ 2 ∂μ)
    (qnorm μ T κ0 w passive) (fun f => ∑ j, (w (parent j) * ∫ x in C j, f x ^ 2 ∂μ).re)
    (fun f => ∑ j, ‖w (parent j)‖ * (1 + 1 / η) * ∫ x in C j, ‖f x - tpoly φ idx j (l f) x‖ ^ 2 ∂μ)
    (fun f => Qint μ C w parent φ idx η (l f))
    (fun f => realify (l f)) Rup MQ κ0 ε hε1
    (isUnit_iff_ne_zero.mpr hRup.det_pos.ne') ?_ hqn ?_ ?_ ?_ ?_ hcrit
  · -- (6) identity
    intro f hf
    exact identity_goal hTm hTd hTc w passive κ0 parent hCm hCd hCpar hCcov (hS2 f hf) (hMI f hf)
  · -- (2) + (H-Rep) + (H-Up)
    intro f hf y
    have hk : MemLp (fun x => ∑ a, (y a : ℂ) * K a x) 2 μ := memLp_lincomb _ _ _ hK
    have hdot : y ⬝ᵥ realify (l f) = (∫ x, f x * conj (∑ a, (y a : ℂ) * K a x) ∂μ).re := by
      unfold dotProduct
      simp_rw [hRep f hf]
      have e : ∀ x, f x * conj (∑ a, (y a : ℂ) * K a x) = ∑ a, (y a : ℂ) * (f x * conj (K a x)) := by
        intro x
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
      simp_rw [e]
      rw [integral_finsetSum _ (fun a _ => (int_mul (hS2 f hf) (memLp_conj (hK a))).const_mul _),
        Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, Complex.re_ofReal_mul]
    have hd := integrated_duality hTm hTd hTc hwq (hS2 f hf) hk
    rw [← hdot, ← hqn_eq] at hd
    have hg : ∑ i, ∫ x in T i, qdual κ0 (wq w passive i) (∑ a, (y a : ℂ) * K a x) ∂μ
        = gramR μ T κ0 w passive K y := by
      unfold gramR; simp_rw [qTdual_eq κ0 w passive hκ0.ne']
    rw [hg] at hd
    calc (y ⬝ᵥ realify (l f)) ^ 2 ≤ qnorm μ T κ0 w passive f * gramR μ T κ0 w passive K y := hd
      _ ≤ qnorm μ T κ0 w passive f * (y ⬝ᵥ (Rup *ᵥ y)) :=
          mul_le_mul_of_nonneg_left (hUp y) (hqn f hf)
      _ = (y ⬝ᵥ (Rup *ᵥ y)) * qnorm μ T κ0 w passive f := mul_comm _ _
  · -- (4) on every cell, summed
    intro f hf
    unfold Qint
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact young_integral (ν := μ.restrict (C j)) (w (parent j)) hη ((hS2 f hf).restrict _)
      (memLp_lincomb _ _ _ (hφ j))
  · -- Q(ℓ) ≤ ℓ̂ᵀ MQ ℓ̂
    intro f _
    exact hQ (l f)
  · -- (5) remainder
    intro f hf
    calc ∑ j, ‖w (parent j)‖ * (1 + 1 / η) * ∫ x in C j, ‖f x - tpoly φ idx j (l f) x‖ ^ 2 ∂μ
        ≤ ∑ j, (‖w (parent j)‖ * (1 + 1 / η) * θ j ^ (2 * p + 4)) * ∫ x in D j, ‖f x‖ ^ 2 ∂μ := by
          apply Finset.sum_le_sum
          intro j _
          have h0 : 0 ≤ ‖w (parent j)‖ * (1 + 1 / η) := by positivity
          calc _ ≤ ‖w (parent j)‖ * (1 + 1 / η) * (θ j ^ (2 * p + 4) * ∫ x in D j, ‖f x‖ ^ 2 ∂μ) :=
                mul_le_mul_of_nonneg_left (hTay f hf j) h0
            _ = _ := by ring
      _ ≤ ε * ∑ i, ∫ x in T i, qform κ0 (wq w passive i) (f x) ∂μ :=
          remainder_bound hTm hTd hTc D hDm _ κ0 ε hε0 (wq w passive) (cT κ0 w passive)
            (fun i z => by rw [cT_eq]; exact qform_ge κ0 _ z) hρ (hS2 f hf)
      _ = ε * qnorm μ T κ0 w passive f := by rw [hqn_eq]

/-- Step (7), phase rotation. -/
lemma abs_le_of_re_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set (α → ℂ))
    (hSrot : ∀ f ∈ S, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ S) (κ0 : ℝ)
    (hre : ∀ f ∈ S, (∫ x, f x ^ 2 ∂μ).re ≤ κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ) :
    ∀ f ∈ S, ‖∫ x, f x ^ 2 ∂μ‖ ≤ κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  intro f hf
  set z := ∫ x, f x ^ 2 ∂μ with hz
  set u : ℂ := Complex.exp (((-(z.arg / 2) : ℝ) : ℂ) * Complex.I) with hu_def
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 := hre _ (hSrot f hf u hu)
  have e1 : ∫ x, (u * f x) ^ 2 ∂μ = u ^ 2 * z := by
    simp_rw [mul_pow]
    rw [integral_const_mul]
  have e2 : ∫ x, ‖u * f x‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    simp_rw [norm_mul, hu, one_mul]
  have e3 : u ^ 2 * z = (‖z‖ : ℂ) := by
    have hz' := Complex.norm_mul_exp_arg_mul_I z
    calc u ^ 2 * z = u ^ 2 * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by rw [hz']
      _ = (‖z‖ : ℂ) * Complex.exp ((2 : ℕ) * (((-(z.arg / 2) : ℝ) : ℂ) * Complex.I)
            + (z.arg : ℂ) * Complex.I) := by
          rw [Complex.exp_add, Complex.exp_nat_mul]; ring
      _ = (‖z‖ : ℂ) := by
          have h0 : (2 : ℕ) * (((-(z.arg / 2) : ℝ) : ℂ) * Complex.I) + (z.arg : ℂ) * Complex.I = 0 := by
            push_cast; ring
          rw [h0, Complex.exp_zero, mul_one]
  rw [e1, e2, e3, Complex.ofReal_re] at h1
  exact h1

/-- **Reliability theorem** (paper, Theorem `thm:rel`): under (H-MI), (H-Tay), (H-Rep), (H-Up),
`ρ ≤ ε c`, (H-Q) and (crit), `|∫ f²| ≤ κ₀ ∫ |f|²` for every `f ∈ S`. -/
theorem reliability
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
    (K : Fin (N + N) → α → ℂ) (hK : ∀ a, MemLp (K a) 2 μ)
    (hRep : ∀ f ∈ S, ∀ a, realify (l f) a = (∫ x, f x * conj (K a x) ∂μ).re)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUp : ∀ y, gramR μ T κ0 w passive K y ≤ y ⬝ᵥ (Rup *ᵥ y))
    (hSrot : ∀ f ∈ S, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ S)
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint μ C w parent φ idx η c ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    ∀ f ∈ S, ‖∫ x, f x ^ 2 ∂μ‖ ≤ κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ :=
  abs_le_of_re_le μ S hSrot κ0
    (re_reliability μ S hS2 T hTm hTd hTc w passive κ0 hκ0 hpas hMI C parent hCm hCd hCpar hCcov l φ idx hφ D hDm θ p hTay η ε hη hε0 hε1 hρ K hK hRep Rup hRup hUp MQ hQ hcrit)

/-- Supremum form: `κ := sup { |∫ f²| / ∫ |f|² : f ∈ S, ∫ |f|² > 0 } ≤ κ₀`. -/
theorem kappa_le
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
    (K : Fin (N + N) → α → ℂ) (hK : ∀ a, MemLp (K a) 2 μ)
    (hRep : ∀ f ∈ S, ∀ a, realify (l f) a = (∫ x, f x * conj (K a x) ∂μ).re)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUp : ∀ y, gramR μ T κ0 w passive K y ≤ y ⬝ᵥ (Rup *ᵥ y))
    (hSrot : ∀ f ∈ S, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ S)
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint μ C w parent φ idx η c ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    sSup {r : ℝ | ∃ f ∈ S, 0 < ∫ x, ‖f x‖ ^ 2 ∂μ ∧
        r = ‖∫ x, f x ^ 2 ∂μ‖ / ∫ x, ‖f x‖ ^ 2 ∂μ} ≤ κ0 := by
  apply Real.sSup_le _ hκ0.le
  rintro r ⟨f, hf, hpos, rfl⟩
  rw [div_le_iff₀ hpos]
  exact reliability μ S hS2 T hTm hTd hTc w passive κ0 hκ0 hpas hMI C parent hCm hCd hCpar hCcov l φ idx hφ D hDm θ p hTay η ε hη hε0 hε1 hρ K hK hRep Rup hRup hUp hSrot MQ hQ hcrit f hf

/-- Reliability with `MQ` the matrix computed from the cell integrals (`MQcells`):
the hypothesis (H-Q) is then a theorem (`Qint_eq_MQcells`). -/
theorem reliability_cells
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
    (K : Fin (N + N) → α → ℂ) (hK : ∀ a, MemLp (K a) 2 μ)
    (hRep : ∀ f ∈ S, ∀ a, realify (l f) a = (∫ x, f x * conj (K a x) ∂μ).re)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUp : ∀ y, gramR μ T κ0 w passive K y ≤ y ⬝ᵥ (Rup *ᵥ y))
    (hSrot : ∀ f ∈ S, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ S)
    (hcrit : Crit Rup (MQcells μ C w parent φ idx η) ε) :
    ∀ f ∈ S, ‖∫ x, f x ^ 2 ∂μ‖ ≤ κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ :=
  reliability μ S hS2 T hTm hTd hTc w passive κ0 hκ0 hpas hMI C parent hCm hCd hCpar hCcov l φ idx hφ D hDm θ p hTay η ε hη hε0 hε1 hρ K hK hRep Rup hRup hUp hSrot (MQcells μ C w parent φ idx η)
    (fun c => le_of_eq (Qint_eq_MQcells C w parent φ idx η hφ c)) hcrit

end

end LbbReliab
