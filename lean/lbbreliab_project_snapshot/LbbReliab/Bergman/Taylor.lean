import Mathlib
import LbbReliab.Bergman.Disk

/-!
# The Taylor lemma (paper, Lemma `lem:taylor`)

`‖f - t_p‖²_{L²(C)} ≤ (r/R)^{2p+4} ‖f‖²_{L²(B(a,R))}` for `f` holomorphic on `B(a,R)`,
`C ⊆ closedBall a r`, `r < R`.
-/

open MeasureTheory Metric Complex ComplexConjugate Real Filter Topology

namespace LbbReliab

noncomputable section

/-- `n`-th Taylor coefficient of `f` at `a`. -/
def tcoef (f : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ := iteratedDeriv n f a / (n.factorial : ℂ)

/-- Taylor partial sum with `N` terms (degree `N - 1`). -/
def tpolyT (f : ℂ → ℂ) (a : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, tcoef f a n * (z - a) ^ n

lemma continuous_tpolyT (f : ℂ → ℂ) (a : ℂ) (N : ℕ) : Continuous (tpolyT f a N) := by
  unfold tpolyT; fun_prop

lemma taylor_hasSum {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball a R)) {z : ℂ}
    (hz : z ∈ ball a R) : HasSum (fun n => tcoef f a n * (z - a) ^ n) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  convert h using 1
  funext n
  simp only [tcoef, smul_eq_mul]
  ring

lemma taylor_tendsto {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball a R)) {z : ℂ}
    (hz : z ∈ ball a R) : Tendsto (fun N => tpolyT f a N z) atTop (𝓝 (f z)) :=
  (taylor_hasSum hf hz).tendsto_sum_nat

lemma taylor_summable_norm {f : ℂ → ℂ} {a : ℂ} {R ρ' : ℝ} (hf : DifferentiableOn ℂ f (ball a R))
    (h0 : 0 ≤ ρ') (h1 : ρ' < R) : Summable (fun n => ‖tcoef f a n‖ * ρ' ^ n) := by
  have hz : a + (ρ' : ℂ) ∈ ball a R := by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h0]
    exact h1
  have hs := summable_norm_iff.mpr (taylor_hasSum hf hz).summable
  refine hs.congr fun n => ?_
  rw [add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]

lemma tpolyT_bound {f : ℂ → ℂ} {a : ℂ} {R ρ' : ℝ} (hf : DifferentiableOn ℂ f (ball a R))
    (h0 : 0 ≤ ρ') (h1 : ρ' < R) {z : ℂ} (hz : z ∈ closedBall a ρ') (N : ℕ) :
    ‖tpolyT f a N z‖ ≤ ∑' n, ‖tcoef f a n‖ * ρ' ^ n := by
  calc ‖tpolyT f a N z‖ ≤ ∑ n ∈ Finset.range N, ‖tcoef f a n * (z - a) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ‖tcoef f a n‖ * ρ' ^ n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [mem_closedBall, Complex.dist_eq] at hz
        exact hz
    _ ≤ _ := (taylor_summable_norm hf h0 h1).sum_le_tsum _ (fun n _ => by positivity)

lemma tendsto_setIntegral_normsq_ball {a : ℂ} {ρ0 K : ℝ} {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hg : ∀ N, Continuous (g N)) (hK : ∀ N, ∀ z ∈ ball a ρ0, ‖g N z‖ ≤ K)
    (hlim : ∀ z ∈ ball a ρ0, Tendsto (fun N => g N z) atTop (𝓝 (G z))) :
    Tendsto (fun N => ∫ z in ball a ρ0, ‖g N z‖ ^ 2) atTop (𝓝 (∫ z in ball a ρ0, ‖G z‖ ^ 2)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => K ^ 2)
  · intro N; exact ((hg N).norm.pow 2).aestronglyMeasurable
  · exact integrableOn_const measure_ball_lt_top.ne
  · intro N
    rw [ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun z hz => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK N z hz) 2
  · rw [ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun z hz => ?_
    exact ((continuous_norm.tendsto _).comp (hlim z hz)).pow 2

lemma moment_ratio {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : 0 < ρ) {p n : ℕ} (hn : p + 1 ≤ n) :
    π * r ^ (2 * n + 2) / (n + 1) ≤ (r / ρ) ^ (2 * p + 4) * (π * ρ ^ (2 * n + 2) / (n + 1)) := by
  have hq0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have hq1 : r / ρ ≤ 1 := (div_le_one hρ).mpr hrρ
  have hpow : (r / ρ) ^ (2 * n + 2) ≤ (r / ρ) ^ (2 * p + 4) :=
    pow_le_pow_of_le_one hq0 hq1 (by omega)
  have he : π * r ^ (2 * n + 2) / (n + 1) = (r / ρ) ^ (2 * n + 2) * (π * ρ ^ (2 * n + 2) / (n + 1)) := by
    rw [div_pow]; field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Main estimate at a fixed intermediate radius `ρ`. -/
lemma taylor_step {f : ℂ → ℂ} {a : ℂ} {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : 0 < ρ)
    (hρR : ρ < R) (hf : DifferentiableOn ℂ f (ball a R)) (p : ℕ) :
    ∫ z in ball a r, ‖f z - tpolyT f a (p + 1) z‖ ^ 2
      ≤ (r / ρ) ^ (2 * p + 4) * ∫ z in ball a ρ, ‖f z‖ ^ 2 := by
  set ρ' := (ρ + R) / 2 with hρ'
  have h0 : 0 ≤ ρ' := by rw [hρ']; linarith
  have h1 : ρ' < R := by rw [hρ']; linarith
  set Bd := ∑' n, ‖tcoef f a n‖ * ρ' ^ n
  have hbd : ∀ N, ∀ z ∈ ball a ρ, ‖tpolyT f a N z‖ ≤ Bd := fun N z hz =>
    tpolyT_bound hf h0 h1 (ball_subset_closedBall (ball_subset_ball (by rw [hρ']; linarith) hz)) N
  have hlimL := tendsto_setIntegral_normsq_ball (a := a) (ρ0 := r) (K := Bd + Bd)
    (g := fun N z => tpolyT f a N z - tpolyT f a (p + 1) z) (G := fun z => f z - tpolyT f a (p + 1) z)
    (fun N => (continuous_tpolyT f a N).sub (continuous_tpolyT f a (p + 1)))
    (fun N z hz => (norm_sub_le _ _).trans (add_le_add (hbd N z (ball_subset_ball hrρ hz))
      (hbd (p + 1) z (ball_subset_ball hrρ hz))))
    (fun z hz => (taylor_tendsto hf (ball_subset_ball (by linarith) hz)).sub tendsto_const_nhds)
  have hlimR := tendsto_setIntegral_normsq_ball (a := a) (ρ0 := ρ) (K := Bd)
    (g := fun N z => tpolyT f a N z) (G := f) (fun N => continuous_tpolyT f a N) hbd
    (fun z hz => taylor_tendsto hf (ball_subset_ball hρR.le hz))
  refine le_of_tendsto_of_tendsto hlimL (hlimR.const_mul _) ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  refine ⟨p + 1, fun N hN => ?_⟩
  have hsub : ∀ z, tpolyT f a N z - tpolyT f a (p + 1) z
      = ∑ n ∈ Finset.Ico (p + 1) N, tcoef f a n * (z - a) ^ n := by
    intro z; unfold tpolyT; rw [Finset.sum_Ico_eq_sub _ hN]
  simp only [hsub]
  rw [ball_poly_normsq a r hr]
  simp only [tpolyT]
  rw [ball_poly_normsq a ρ hρ.le, Finset.mul_sum]
  calc ∑ n ∈ Finset.Ico (p + 1) N, ‖tcoef f a n‖ ^ 2 * (π * r ^ (2 * n + 2) / (n + 1))
      ≤ ∑ n ∈ Finset.Ico (p + 1) N, (r / ρ) ^ (2 * p + 4) * (‖tcoef f a n‖ ^ 2 * (π * ρ ^ (2 * n + 2) / (n + 1))) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (Finset.mem_Ico.mp hn).1
        have := moment_ratio hr hrρ hρ hn'
        calc ‖tcoef f a n‖ ^ 2 * (π * r ^ (2 * n + 2) / (n + 1))
            ≤ ‖tcoef f a n‖ ^ 2 * ((r / ρ) ^ (2 * p + 4) * (π * ρ ^ (2 * n + 2) / (n + 1))) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    _ ≤ ∑ n ∈ Finset.range N, (r / ρ) ^ (2 * p + 4) * (‖tcoef f a n‖ ^ 2 * (π * ρ ^ (2 * n + 2) / (n + 1))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; exact hn.2
        · intro n _ _; positivity

lemma closedBall_ae_eq_ball (a : ℂ) (r : ℝ) : closedBall a r =ᵐ[volume] ball a r := by
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume a r
  · rw [Set.sdiff_eq_empty.2 ball_subset_closedBall]; exact measure_empty

/-- **Taylor lemma** (paper, Lemma `lem:taylor`, squared form): for `f` holomorphic on `B(a,R)`
with `|f|²` integrable there, `C ⊆ closedBall a r`, `0 ≤ r < R`, and `t_p` the Taylor polynomial
of degree `p` at `a`:  `∫_C |f - t_p|² ≤ (r/R)^{2p+4} ∫_{B(a,R)} |f|²`. -/
theorem taylor_L2 {f : ℂ → ℂ} {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball a R)) (hf2 : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball a R))
    {C : Set ℂ} (hC : C ⊆ closedBall a r) (p : ℕ) :
    ∫ z in C, ‖f z - tpolyT f a (p + 1) z‖ ^ 2 ≤ (r / R) ^ (2 * p + 4) * ∫ z in ball a R, ‖f z‖ ^ 2 := by
  have hR : 0 < R := by linarith
  set A := ∫ z in ball a r, ‖f z - tpolyT f a (p + 1) z‖ ^ 2
  set IR := ∫ z in ball a R, ‖f z‖ ^ 2
  have hcont : ContinuousOn (fun z => ‖f z - tpolyT f a (p + 1) z‖ ^ 2) (closedBall a r) :=
    (((hf.continuousOn.mono (closedBall_subset_ball hrR)).sub
      (continuous_tpolyT f a (p + 1)).continuousOn).norm).pow 2
  have hC1 : ∫ z in C, ‖f z - tpolyT f a (p + 1) z‖ ^ 2 ≤ A := by
    calc ∫ z in C, ‖f z - tpolyT f a (p + 1) z‖ ^ 2
        ≤ ∫ z in closedBall a r, ‖f z - tpolyT f a (p + 1) z‖ ^ 2 :=
          setIntegral_mono_set (hcont.integrableOn_compact (isCompact_closedBall a r))
            (Filter.Eventually.of_forall fun z => sq_nonneg _) (Filter.Eventually.of_forall hC)
      _ = A := setIntegral_congr_set (closedBall_ae_eq_ball a r)
  have hstep : ∀ ρ ∈ Set.Ioo r R, A ≤ (r / ρ) ^ (2 * p + 4) * IR := by
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_le_of_lt hr hρ.1
    calc A ≤ (r / ρ) ^ (2 * p + 4) * ∫ z in ball a ρ, ‖f z‖ ^ 2 :=
          taylor_step hr hρ.1.le hρ0 hρ.2 hf p
      _ ≤ (r / ρ) ^ (2 * p + 4) * IR := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact setIntegral_mono_set hf2 (Filter.Eventually.of_forall fun z => sq_nonneg _)
            (Filter.Eventually.of_forall (ball_subset_ball hρ.2.le))
  have hlim : Tendsto (fun ρ => (r / ρ) ^ (2 * p + 4) * IR) (𝓝[<] R) (𝓝 ((r / R) ^ (2 * p + 4) * IR)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (((continuousAt_const.div continuousAt_id hR.ne').pow _).mul continuousAt_const).tendsto
  have hev : ∀ᶠ ρ in 𝓝[<] R, A ≤ (r / ρ) ^ (2 * p + 4) * IR :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hrR) (fun ρ hρ => hstep ρ hρ)
  exact hC1.trans (ge_of_tendsto hlim hev)

end

end LbbReliab
