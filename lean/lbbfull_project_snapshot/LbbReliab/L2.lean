import Mathlib
import LbbReliab.Pointwise

/-!
# L² helpers and the integrated duality (2)
-/

open MeasureTheory Complex ComplexConjugate Function

namespace LbbReliab

noncomputable section

variable {α : Type*} [MeasurableSpace α]

lemma int_mul {ν : Measure α} {u v : α → ℂ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    Integrable (fun x => u x * v x) ν := hu.integrable_mul hv

lemma memLp_conj {ν : Measure α} {u : α → ℂ} (hu : MemLp u 2 ν) :
    MemLp (fun x => conj (u x)) 2 ν := hu.star

lemma int_sq {ν : Measure α} {u : α → ℂ} (hu : MemLp u 2 ν) :
    Integrable (fun x => u x ^ 2) ν := by
  simpa [pow_two] using int_mul hu hu

lemma int_normsq {ν : Measure α} {u : α → ℂ} (hu : MemLp u 2 ν) :
    Integrable (fun x => ‖u x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu

lemma int_re {ν : Measure α} {g : α → ℂ} (hg : Integrable g ν) :
    Integrable (fun x => (g x).re) ν := hg.re

lemma integral_re_c {ν : Measure α} {g : α → ℂ} (hg : Integrable g ν) :
    ∫ x, (g x).re ∂ν = (∫ x, g x ∂ν).re := by
  have := integral_re hg
  simpa using this

lemma int_qform (κ0 : ℝ) (w : ℂ) {ν : Measure α} {u : α → ℂ} (hu : MemLp u 2 ν) :
    Integrable (fun x => qform κ0 w (u x)) ν := by
  unfold qform
  exact ((int_normsq hu).const_mul κ0).sub (int_re ((int_sq hu).const_mul w))

lemma int_qdual (κ0 : ℝ) (w : ℂ) {ν : Measure α} {u : α → ℂ} (hu : MemLp u 2 ν) :
    Integrable (fun x => qdual κ0 w (u x)) ν := by
  unfold qdual
  exact (((int_normsq hu).const_mul κ0).add (int_re ((int_sq hu).const_mul w))).div_const _

lemma integral_qform (κ0 : ℝ) (w : ℂ) {ν : Measure α} {u : α → ℂ} (hu : MemLp u 2 ν) :
    ∫ x, qform κ0 w (u x) ∂ν = κ0 * ∫ x, ‖u x‖ ^ 2 ∂ν - (w * ∫ x, u x ^ 2 ∂ν).re := by
  unfold qform
  rw [integral_sub ((int_normsq hu).const_mul κ0) (int_re ((int_sq hu).const_mul w)),
    integral_const_mul, integral_re_c ((int_sq hu).const_mul w), integral_const_mul]

lemma memLp_lincomb {ν : Measure α} {ι : Type*} (s : Finset ι) (a : ι → ℂ) (φ : ι → α → ℂ)
    (hφ : ∀ n, MemLp (φ n) 2 ν) : MemLp (fun x => ∑ n ∈ s, a n * φ n x) 2 ν :=
  memLp_finsetSum s (fun n _ => (hφ n).const_mul (a n))

/-- Splitting an integral over an a.e. partition into finitely many measurable sets. -/
lemma integral_eq_sum_parts {μ : Measure α} {ι : Type*} [Fintype ι] {T : ι → Set α}
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : α → E} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∑ i, ∫ x in T i, g x ∂μ := by
  rw [← integral_iUnion_fintype hTm hTd (fun i => hg.integrableOn),
    Measure.restrict_eq_self_of_ae_mem hTc]

/-- Integrated duality (2): `(Re ∫ f k̄)² ≤ (Σ_i ∫_{T_i} q_i(f)) (Σ_i ∫_{T_i} q_i*(k))`. -/
theorem integrated_duality {μ : Measure α} {ι : Type*} [Fintype ι] {T : ι → Set α}
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i) {κ0 : ℝ} {v : ι → ℂ} (hv : ∀ i, ‖v i‖ < κ0)
    {f k : α → ℂ} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    ((∫ x, f x * conj (k x) ∂μ).re) ^ 2 ≤
      (∑ i, ∫ x in T i, qform κ0 (v i) (f x) ∂μ) * (∑ i, ∫ x in T i, qdual κ0 (v i) (k x) ∂μ) := by
  apply sq_le_of_quadratic
  intro t
  have hfk : Integrable (fun x => f x * conj (k x)) μ := int_mul hf (memLp_conj hk)
  rw [← integral_re_c hfk, integral_eq_sum_parts hTm hTd hTc (int_re hfk), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hfi : MemLp f 2 (μ.restrict (T i)) := hf.restrict _
  have hki : MemLp k 2 (μ.restrict (T i)) := hk.restrict _
  have i1 : Integrable (fun x => (f x * conj (k x)).re) (μ.restrict (T i)) := int_re hfk.restrict
  have i2 := int_qform κ0 (v i) hfi
  have i3 := int_qdual κ0 (v i) hki
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) i3]
  apply integral_mono (i1.const_mul _) ((i2.const_mul _).add i3)
  intro x
  have := fenchel_young (hv i) ((t : ℂ) * f x) (k x)
  rw [qform_smul, re_smul_conj] at this
  simp only [Pi.add_apply]
  linarith

end

end LbbReliab
