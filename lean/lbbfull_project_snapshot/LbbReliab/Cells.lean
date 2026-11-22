import Mathlib
import LbbReliab.L2
import LbbReliab.Realify

/-!
# Cells: Young inequality (4), remainder assembly (5), and `Q(ℓ) = ℓ̂ᵀ MQ ℓ̂`
-/

open MeasureTheory Complex ComplexConjugate Function Matrix

namespace LbbReliab

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Taylor part on cell `j`: `t_j(c) = Σ_n c_{idx j n} φ_{j,n}`. -/
def tpoly {J : Type*} {N : ℕ} {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (j : J) (c : Fin N → ℂ) (x : α) : ℂ :=
  ∑ n, c (idx j n) * φ j n x

/-- Step (4) integrated over one cell (measure `ν = μ|_C`). -/
lemma young_integral {ν : Measure α} (w : ℂ) {η : ℝ} (hη : 0 < η) {f t : α → ℂ}
    (hf : MemLp f 2 ν) (ht : MemLp t 2 ν) :
    (w * ∫ x, f x ^ 2 ∂ν).re ≤ (w * ∫ x, t x ^ 2 ∂ν).re + η * ‖w‖ * ∫ x, ‖t x‖ ^ 2 ∂ν
      + ‖w‖ * (1 + 1 / η) * ∫ x, ‖f x - t x‖ ^ 2 ∂ν := by
  have hft : MemLp (fun x => f x - t x) 2 ν := hf.sub ht
  have i1 : Integrable (fun x => (w * f x ^ 2).re) ν := int_re ((int_sq hf).const_mul w)
  have i2 : Integrable (fun x => (w * t x ^ 2).re) ν := int_re ((int_sq ht).const_mul w)
  have i3 := int_normsq ht
  have i4 := int_normsq hft
  have i5 : Integrable (fun x => η * ‖t x‖ ^ 2 + (1 + 1 / η) * ‖f x - t x‖ ^ 2) ν :=
    (i3.const_mul η).add (i4.const_mul _)
  have key : ∫ x, (w * f x ^ 2).re ∂ν ≤
      ∫ x, ((w * t x ^ 2).re + ‖w‖ * (η * ‖t x‖ ^ 2 + (1 + 1 / η) * ‖f x - t x‖ ^ 2)) ∂ν :=
    integral_mono i1 (i2.add (i5.const_mul _)) (fun x => young_cell w (f x) (t x) hη)
  rw [integral_add i2 (i5.const_mul _), integral_const_mul,
    integral_add (i3.const_mul η) (i4.const_mul _), integral_const_mul, integral_const_mul] at key
  rw [← integral_const_mul, ← integral_re_c ((int_sq hf).const_mul w), ← integral_const_mul,
    ← integral_re_c ((int_sq ht).const_mul w)]
  calc _ ≤ _ := key
    _ = _ := by ring

/-- Regrouping the active triangles into their cells. -/
lemma cells_regroup {μ : Measure α} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {T : ι → Set α} {C : J → Set α} (parent : J → ι) (passive : ι → Prop) [DecidablePred passive]
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (w : ι → ℂ) {g : α → ℂ} (hg : Integrable g μ) :
    ∑ j, (w (parent j) * ∫ x in C j, g x ∂μ).re
      = ∑ i, if passive i then 0 else (w i * ∫ x in T i, g x ∂μ).re := by
  rw [← Finset.sum_fiberwise Finset.univ parent]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hp
  · apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_filter] at hj
    have : passive (parent j) := by rw [hj.2]; exact hp
    exact absurd this (hCpar j)
  · rw [hCcov i hp, integral_biUnion_finset _ (fun j _ => hCm j) (hCd.set_pairwise _)
      (fun j _ => hg.integrableOn), Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    rw [hj.2]

/-- The remainder weight `ρ(x) = Σ_{j : x ∈ D_j} a_j`. -/
def rho {J : Type*} [Fintype J] (D : J → Set α) (a : J → ℝ) (x : α) : ℝ :=
  ∑ j, (D j).indicator (fun _ => a j) x

lemma integral_rho {μ : Measure α} {J : Type*} [Fintype J] (D : J → Set α)
    (hDm : ∀ j, MeasurableSet (D j)) (a : J → ℝ) {f : α → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => rho D a x * ‖f x‖ ^ 2) μ ∧
    ∫ x, rho D a x * ‖f x‖ ^ 2 ∂μ = ∑ j, a j * ∫ x in D j, ‖f x‖ ^ 2 ∂μ := by
  have e : ∀ x, rho D a x * ‖f x‖ ^ 2 = ∑ j, (D j).indicator (fun x => a j * ‖f x‖ ^ 2) x := by
    intro x
    simp only [rho, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : x ∈ D j <;> simp [hx]
  have hi : ∀ j, Integrable ((D j).indicator (fun x => a j * ‖f x‖ ^ 2)) μ :=
    fun j => ((int_normsq hf).const_mul (a j)).indicator (hDm j)
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator (hDm j), integral_const_mul]

/-- Step (5): `Σ_j a_j ‖f‖²_{D_j} = ∫ ρ|f|² ≤ ε ‖f‖_q²` when `ρ ≤ ε c` on each `T_i`
and `c_i |z|² ≤ q_i(z)`. -/
lemma remainder_bound {μ : Measure α} {ι J : Type*} [Fintype ι] [Fintype J]
    {T : ι → Set α} (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i) (D : J → Set α) (hDm : ∀ j, MeasurableSet (D j)) (a : J → ℝ)
    (κ0 ε : ℝ) (hε : 0 ≤ ε) (v : ι → ℂ) (cc : ι → ℝ)
    (hcc : ∀ i z, cc i * ‖z‖ ^ 2 ≤ qform κ0 (v i) z)
    (hρ : ∀ i, ∀ x ∈ T i, rho D a x ≤ ε * cc i)
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∑ j, a j * ∫ x in D j, ‖f x‖ ^ 2 ∂μ ≤ ε * ∑ i, ∫ x in T i, qform κ0 (v i) (f x) ∂μ := by
  obtain ⟨hint, heq⟩ := integral_rho D hDm a hf
  rw [← heq, integral_eq_sum_parts hTm hTd hTc hint, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hfi : MemLp f 2 (μ.restrict (T i)) := hf.restrict _
  rw [← integral_const_mul]
  apply setIntegral_mono_on hint.integrableOn ((int_qform κ0 (v i) hfi).const_mul ε) (hTm i)
  intro x hx
  have h1 := hρ i x hx
  have h2 := hcc i (f x)
  have h3 : 0 ≤ ‖f x‖ ^ 2 := sq_nonneg _
  calc rho D a x * ‖f x‖ ^ 2 ≤ ε * cc i * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h3
    _ = ε * (cc i * ‖f x‖ ^ 2) := by ring
    _ ≤ ε * qform κ0 (v i) (f x) := mul_le_mul_of_nonneg_left h2 hε

/-! ### The matrix of `Q` from the cell integrals -/

lemma integral_double_sum {ν : Measure α} {d : ℕ} (coef : Fin d → Fin d → ℂ)
    (G : Fin d → Fin d → α → ℂ) (hG : ∀ n n', Integrable (G n n') ν) :
    ∫ x, ∑ n, ∑ n', coef n n' * G n n' x ∂ν = ∑ n, ∑ n', coef n n' * ∫ x, G n n' x ∂ν := by
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun n' _ => (hG n n').const_mul _))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun n' _ => (hG n n').const_mul _)]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [integral_const_mul]

lemma integral_tsq {ν : Measure α} {d : ℕ} (a : Fin d → ℂ) (φ : Fin d → α → ℂ)
    (hφ : ∀ n, MemLp (φ n) 2 ν) :
    ∫ x, (∑ n, a n * φ n x) ^ 2 ∂ν = ∑ n, ∑ n', a n * a n' * ∫ x, φ n x * φ n' x ∂ν := by
  have e : ∀ x, (∑ n, a n * φ n x) ^ 2 = ∑ n, ∑ n', a n * a n' * (φ n x * φ n' x) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => by ring
  simp_rw [e]
  exact integral_double_sum _ (fun n n' x => φ n x * φ n' x) (fun n n' => int_mul (hφ n) (hφ n'))

lemma integral_tnormsq {ν : Measure α} {d : ℕ} (a : Fin d → ℂ) (φ : Fin d → α → ℂ)
    (hφ : ∀ n, MemLp (φ n) 2 ν) :
    ∫ x, ‖∑ n, a n * φ n x‖ ^ 2 ∂ν
      = (∑ n, ∑ n', conj (a n) * a n' * ∫ x, conj (φ n x) * φ n' x ∂ν).re := by
  have e : ∀ x, ‖∑ n, a n * φ n x‖ ^ 2
      = (∑ n, ∑ n', conj (a n) * a n' * (conj (φ n x) * φ n' x)).re := by
    intro x
    have h2 : ∑ n, ∑ n', conj (a n) * a n' * (conj (φ n x) * φ n' x)
        = conj (∑ n, a n * φ n x) * (∑ n, a n * φ n x) := by
      rw [map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => by rw [map_mul]; ring
    rw [h2, nsq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [e]
  have hG : ∀ n n', Integrable (fun x => conj (φ n x) * φ n' x) ν :=
    fun n n' => int_mul (memLp_conj (hφ n)) (hφ n')
  rw [integral_re_c (integrable_finsetSum _ fun n _ =>
      integrable_finsetSum _ fun n' _ => (hG n n').const_mul _)]
  rw [integral_double_sum _ (fun n n' x => conj (φ n x) * φ n' x) hG]

/-- `Q(c) = Σ_cells [Re(w ∫_C t²) + η|w| ∫_C |t|²]`, `t = t_j(c)`. -/
def Qint (μ : Measure α) {ι J : Type*} [Fintype J] {N : ℕ} (C : J → Set α) (w : ι → ℂ)
    (parent : J → ι) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (η : ℝ) (c : Fin N → ℂ) : ℝ :=
  ∑ j, ((w (parent j) * ∫ x in C j, tpoly φ idx j c x ^ 2 ∂μ).re
        + η * ‖w (parent j)‖ * ∫ x in C j, ‖tpoly φ idx j c x‖ ^ 2 ∂μ)

/-- Complex symmetric part `S_ab = Σ_cells w_T ∫_T φ_m φ_n` (assembled into global indices). -/
def Scell (μ : Measure α) {ι J : Type*} [Fintype J] {N : ℕ} (C : J → Set α) (w : ι → ℂ)
    (parent : J → ι) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j, ∑ n, ∑ n', single' (idx j n) (idx j n') (w (parent j) * ∫ x in C j, φ j n x * φ j n' x ∂μ)

/-- Hermitian part `H_ab = Σ_cells η |w_T| ∫_T φ̄_m φ_n`. -/
def Hcell (μ : Measure α) {ι J : Type*} [Fintype J] {N : ℕ} (C : J → Set α) (w : ι → ℂ)
    (parent : J → ι) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j, ∑ n, ∑ n', single' (idx j n) (idx j n')
    (((η * ‖w (parent j)‖ : ℝ) : ℂ) * ∫ x in C j, conj (φ j n x) * φ j n' x ∂μ)

/-- The real `2N × 2N` matrix `MQ` defined from the cell integrals. -/
def MQcells (μ : Measure α) {ι J : Type*} [Fintype J] {N : ℕ} (C : J → Set α) (w : ι → ℂ)
    (parent : J → ι) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (η : ℝ) : Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  MQofSH (Scell μ C w parent φ idx) (Hcell μ C w parent φ idx η)

theorem Qint_eq_QSH {μ : Measure α} {ι J : Type*} [Fintype J] {N : ℕ} (C : J → Set α)
    (w : ι → ℂ) (parent : J → ι) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (η : ℝ)
    (hφ : ∀ j n, MemLp (φ j n) 2 (μ.restrict (C j))) (c : Fin N → ℂ) :
    Qint μ C w parent φ idx η c
      = QSH (Scell μ C w parent φ idx) (Hcell μ C w parent φ idx η) c := by
  rw [QSH_bil]
  unfold Scell Hcell
  simp only [bil_sum, bil_single, Matrix.of_apply]
  rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  unfold Qint tpoly
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := integral_tsq (ν := μ.restrict (C j)) (fun n => c (idx j n)) (φ j) (hφ j)
  have h2 := integral_tnormsq (ν := μ.restrict (C j)) (fun n => c (idx j n)) (φ j) (hφ j)
  rw [h1, h2]
  congr 1
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ => ?_
    ring
  · rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ => ?_
    ring

/-- `Q(ℓ) = ℓ̂ᵀ MQ ℓ̂` for the matrix defined from the cell integrals. -/
theorem Qint_eq_MQcells {μ : Measure α} {ι J : Type*} [Fintype J] {N : ℕ} (C : J → Set α)
    (w : ι → ℂ) (parent : J → ι) {d : J → ℕ} (φ : (j : J) → Fin (d j) → α → ℂ)
    (idx : (j : J) → Fin (d j) → Fin N) (η : ℝ)
    (hφ : ∀ j n, MemLp (φ j n) 2 (μ.restrict (C j))) (c : Fin N → ℂ) :
    Qint μ C w parent φ idx η c
      = realify c ⬝ᵥ (MQcells μ C w parent φ idx η *ᵥ realify c) := by
  rw [Qint_eq_QSH C w parent φ idx η hφ c, MQcells, QSH_eq]

end

end LbbReliab
