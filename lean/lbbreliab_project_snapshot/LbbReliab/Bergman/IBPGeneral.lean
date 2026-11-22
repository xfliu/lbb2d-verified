import Mathlib
import LbbReliab.Bergman.IBP

/-!
# Lemma (L), general Lipschitz case

`Ω` open and bounded, `F` holomorphic on `Ω` and integrable on `Ω`, `u` Lipschitz on `ℂ` with
`u = 0` outside `Ω`  ⇒  `∫_Ω F ∂̄u = 0`.  Proof: cut-off `η_k = min(1, max(0, k·dist(·,Ωᶜ) - 1))`,
apply `ibp_compact` to `η_k u`, and let `k → ∞` (dominated convergence, `|u| ≤ L dist(·,Ωᶜ)`).
-/

open MeasureTheory Metric Complex Filter Topology Set

namespace LbbReliab

noncomputable section

/-- Real cut-off. -/
def cutR (Ω : Set ℂ) (k : ℕ) (z : ℂ) : ℝ := min 1 (max 0 (k * infDist z Ωᶜ - 1))

/-- Complex-valued cut-off `η_k`. -/
def cutoff (Ω : Set ℂ) (k : ℕ) (z : ℂ) : ℂ := (cutR Ω k z : ℂ)

lemma abs_clamp_sub (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

lemma cutoff_lipschitz (Ω : Set ℂ) (k : ℕ) : LipschitzWith (k : NNReal) (cutoff Ω k) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, cutoff, cutoff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    NNReal.coe_natCast]
  refine (abs_clamp_sub _ _).trans ?_
  have h1 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := z) (y := w)
  have h2 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := w) (y := z)
  rw [dist_comm w z] at h2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_left h2 hk]

lemma cutR_nonneg (Ω : Set ℂ) (k : ℕ) (z : ℂ) : 0 ≤ cutR Ω k z :=
  le_min zero_le_one (le_max_left _ _)

lemma norm_cutoff_le (Ω : Set ℂ) (k : ℕ) (z : ℂ) : ‖cutoff Ω k z‖ ≤ 1 := by
  rw [cutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutR_nonneg Ω k z)]
  exact min_le_left _ _

lemma cutR_eq_zero {Ω : Set ℂ} {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (h : infDist z Ωᶜ ≤ 1 / k) :
    cutR Ω k z = 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (k : ℝ) * infDist z Ωᶜ - 1 ≤ 0 := by
    rw [le_div_iff₀ hk'] at h; linarith
  unfold cutR
  rw [max_eq_left this, min_eq_right zero_le_one]

lemma cutR_eq_one {Ω : Set ℂ} {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (h : 2 / (k : ℝ) < infDist z Ωᶜ) :
    cutR Ω k z = 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : 1 ≤ (k : ℝ) * infDist z Ωᶜ - 1 := by
    rw [div_lt_iff₀ hk'] at h; linarith
  unfold cutR
  rw [max_eq_right (by linarith), min_eq_left this]

lemma dbar_eq_zero_of_eventually {u : ℂ → ℂ} {z c : ℂ} (h : u =ᶠ[𝓝 z] fun _ => c) :
    dbar u z = 0 := by
  unfold dbar
  rw [h.fderiv_eq]
  simp

lemma dbar_cutoff_eq_zero {Ω : Set ℂ} {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (h : 2 / (k : ℝ) < infDist z Ωᶜ) : dbar (cutoff Ω k) z = 0 := by
  have hU : IsOpen {w : ℂ | 2 / (k : ℝ) < infDist w Ωᶜ} :=
    isOpen_lt continuous_const (continuous_infDist_pt _)
  apply dbar_eq_zero_of_eventually (c := 1)
  filter_upwards [hU.mem_nhds h] with w hw
  simp [cutoff, cutR_eq_one hk hw]

lemma dbar_mul {c u : ℂ → ℂ} {z : ℂ} (hc : DifferentiableAt ℝ c z) (hu : DifferentiableAt ℝ u z) :
    dbar (c * u) z = c z * dbar u z + u z * dbar c z := by
  unfold dbar
  rw [(hc.hasFDerivAt.mul hu.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma norm_le_infDist {u : ℂ → ℂ} {L : NNReal} (hu : LipschitzWith L u) {s : Set ℂ}
    (hs : s.Nonempty) (h0 : ∀ w ∈ s, u w = 0) (z : ℂ) : ‖u z‖ ≤ L * infDist z s := by
  by_contra hcon
  rw [not_le] at hcon
  set d := infDist z s
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  set ε := (‖u z‖ - L * d) / (L + 1) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨w, hw, hdw⟩ := (infDist_lt_iff hs).1 (show d < d + ε by linarith)
  have h1 := hu.dist_le_mul z w
  rw [dist_eq_norm, h0 w hw, sub_zero] at h1
  have h2 : ‖u z‖ ≤ L * (d + ε) := h1.trans (mul_le_mul_of_nonneg_left hdw.le hL)
  have h3 : ε * (L + 1) = ‖u z‖ - L * d := by rw [hεdef]; field_simp
  nlinarith

/-- **Lemma (L)**: `∫_Ω F ∂̄u = 0`. -/
theorem ibp_lipschitz {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) (hF1 : IntegrableOn F Ω)
    {u : ℂ → ℂ} {L : NNReal} (hu : LipschitzWith L u) (hu0 : ∀ z ∉ Ω, u z = 0) :
    ∫ z in Ω, F z * dbar u z = 0 := by
  have hne : (Ωᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hΩb)
  have hcl : IsClosed Ωᶜ := hΩ.isClosed_compl
  have hdpos : ∀ z ∈ Ω, 0 < infDist z Ωᶜ :=
    fun z hz => (hcl.notMem_iff_infDist_pos hne).1 (fun h => h hz)
  have hu0' : ∀ w ∈ Ωᶜ, u w = 0 := fun w hw => hu0 w hw
  have hub : ∀ z, ‖u z‖ ≤ L * infDist z Ωᶜ := norm_le_infDist hu hne hu0'
  obtain ⟨M0, hM0⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hu.continuous.continuousOn
  set Mu : NNReal := Real.toNNReal M0
  have hMu : ∀ z, ‖u z‖ ≤ Mu := by
    intro z
    rw [Real.coe_toNNReal']
    by_cases hz : z ∈ Ω
    · exact (hM0 z (subset_closure hz)).trans (le_max_left _ _)
    · rw [hu0 z hz, norm_zero]; exact le_max_right _ _
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  set μΩ := (volume : Measure ℂ).restrict Ω
  -- Lipschitz bound of the products
  have hlipk : ∀ k : ℕ, LipschitzWith (L + Mu * k) (cutoff Ω k * u) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have h1 := hu.dist_le_mul z w
    have h2 := (cutoff_lipschitz Ω k).dist_le_mul z w
    simp only [NNReal.coe_natCast] at h2
    rw [dist_eq_norm] at h1 h2 ⊢
    simp only [Pi.mul_apply]
    have e : cutoff Ω k z * u z - cutoff Ω k w * u w
        = cutoff Ω k z * (u z - u w) + u w * (cutoff Ω k z - cutoff Ω k w) := by ring
    rw [e]
    calc ‖cutoff Ω k z * (u z - u w) + u w * (cutoff Ω k z - cutoff Ω k w)‖
        ≤ ‖cutoff Ω k z‖ * ‖u z - u w‖ + ‖u w‖ * ‖cutoff Ω k z - cutoff Ω k w‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * (L * dist z w) + Mu * (k * dist z w) :=
          add_le_add (mul_le_mul (norm_cutoff_le Ω k z) h1 (norm_nonneg _) zero_le_one)
            (mul_le_mul (hMu w) h2 (norm_nonneg _) Mu.coe_nonneg)
      _ = ((L + Mu * k : NNReal) : ℝ) * dist z w := by push_cast; ring
  -- step k: A_k + B_k = 0
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (∫ z in Ω, (cutoff Ω k z * dbar u z) * F z) + ∫ z in Ω, (u z * dbar (cutoff Ω k) z) * F z = 0 := by
    intro k hk
    set Kk := {z : ℂ | 1 / (k : ℝ) ≤ infDist z Ωᶜ}
    have hKcl : IsClosed Kk := isClosed_le continuous_const (continuous_infDist_pt _)
    have hk' : (0 : ℝ) < 1 / k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hKΩ : Kk ⊆ Ω := by
      intro z hz
      by_contra hzΩ
      have : infDist z Ωᶜ = 0 := infDist_zero_of_mem hzΩ
      have hz' : 1 / (k : ℝ) ≤ infDist z Ωᶜ := hz
      linarith
    have hKc : IsCompact Kk := isCompact_of_isClosed_isBounded hKcl (hΩb.subset hKΩ)
    have hsupp : ∀ z ∉ Kk, (cutoff Ω k * u) z = 0 := by
      intro z hz
      have hz' : infDist z Ωᶜ ≤ 1 / k := le_of_lt (not_le.mp hz)
      simp [cutoff, cutR_eq_zero hk hz']
    have h0 := ibp_compact hΩ hF (hlipk k) hKc hKΩ hsupp
    have hout : ∀ z ∉ Ω, F z * dbar (cutoff Ω k * u) z = 0 := by
      intro z hz
      have hzK : z ∉ Kk := fun h => hz (hKΩ h)
      have hev : (cutoff Ω k * u) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hKcl.isOpen_compl.mem_nhds hzK] with w hw
        exact hsupp w hw
      rw [dbar_eq_zero_of_eventually hev, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout] at h0
    have hae : ∀ᵐ z ∂μΩ, F z * dbar (cutoff Ω k * u) z
        = (cutoff Ω k z * dbar u z) * F z + (u z * dbar (cutoff Ω k) z) * F z := by
      have h1 := (cutoff_lipschitz Ω k).ae_differentiableAt (μ := volume)
      have h2 := hu.ae_differentiableAt (μ := volume)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with z hz1 hz2
      rw [dbar_mul hz1 hz2]
      ring
    have iA : Integrable (fun z => (cutoff Ω k z * dbar u z) * F z) μΩ := by
      refine Integrable.bdd_mul (c := 1 * L) hF1 ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact ((cutoff_lipschitz Ω k).continuous.measurable.mul (measurable_dbar u)).aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_mul (norm_cutoff_le Ω k z) (norm_dbar_le hu z) (norm_nonneg _) zero_le_one
    have iB : Integrable (fun z => (u z * dbar (cutoff Ω k) z) * F z) μΩ := by
      refine Integrable.bdd_mul (c := Mu * k) hF1 ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (hu.continuous.measurable.mul (measurable_dbar _)).aestronglyMeasurable
      · rw [norm_mul]
        have := norm_dbar_le (cutoff_lipschitz Ω k) z
        simp only [NNReal.coe_natCast] at this
        exact mul_le_mul (hMu z) this (norm_nonneg _) Mu.coe_nonneg
    rw [integral_congr_ae hae, integral_add iA iB] at h0
    exact h0
  -- the error term is uniformly bounded by `2 L |F|`
  have hBbound : ∀ k : ℕ, 1 ≤ k → ∀ z, ‖u z * dbar (cutoff Ω k) z‖ ≤ 2 * L := by
    intro k hk z
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    by_cases hz : 2 / (k : ℝ) < infDist z Ωᶜ
    · rw [dbar_cutoff_eq_zero hk hz, mul_zero, norm_zero]; positivity
    · rw [not_lt] at hz
      rw [norm_mul]
      have h1 : ‖u z‖ ≤ L * (2 / k) := (hub z).trans (mul_le_mul_of_nonneg_left hz hL0)
      have h2 := norm_dbar_le (cutoff_lipschitz Ω k) z
      simp only [NNReal.coe_natCast] at h2
      calc ‖u z‖ * ‖dbar (cutoff Ω k) z‖ ≤ (L * (2 / k)) * k :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 2 * L := by field_simp
  -- eventually the cut-off is `1` and its derivative `0` at a point of `Ω`
  have hevz : ∀ z ∈ Ω, ∀ᶠ n : ℕ in atTop, 2 / ((n + 1 : ℕ) : ℝ) < infDist z Ωᶜ := by
    intro z hz
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / infDist z Ωᶜ)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hd := hdpos z hz
    have hn' : (2 / infDist z Ωᶜ) < ((n + 1 : ℕ) : ℝ) := by
      calc 2 / infDist z Ωᶜ < N := hN
        _ ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 1)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at hn'
    linarith
  have limA : Tendsto (fun n : ℕ => ∫ z in Ω, (cutoff Ω (n + 1) z * dbar u z) * F z) atTop
      (𝓝 (∫ z in Ω, dbar u z * F z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => L * ‖F z‖) ?_ (hF1.norm.const_mul _) ?_ ?_
    · intro n
      exact (((cutoff_lipschitz Ω (n + 1)).continuous.measurable.mul (measurable_dbar u)).aestronglyMeasurable).mul
        hF1.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun z => ?_
      rw [norm_mul, norm_mul]
      have := mul_le_mul (norm_cutoff_le Ω (n + 1) z) (norm_dbar_le hu z) (norm_nonneg _) zero_le_one
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    · rw [ae_restrict_iff' hΩ.measurableSet]
      refine Filter.Eventually.of_forall fun z hz => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [hevz z hz] with n hn
      rw [cutoff, cutR_eq_one (by omega) hn]
      simp
  have limB : Tendsto (fun n : ℕ => ∫ z in Ω, (u z * dbar (cutoff Ω (n + 1)) z) * F z) atTop (𝓝 0) := by
    have h0 : (0 : ℂ) = ∫ z in Ω, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z => 2 * L * ‖F z‖) ?_
      (hF1.norm.const_mul _) ?_ ?_
    · intro n
      exact ((hu.continuous.measurable.mul (measurable_dbar _)).aestronglyMeasurable).mul
        hF1.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun z => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hBbound (n + 1) (by omega) z) (norm_nonneg _)
    · rw [ae_restrict_iff' hΩ.measurableSet]
      refine Filter.Eventually.of_forall fun z hz => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [hevz z hz] with n hn
      rw [dbar_cutoff_eq_zero (by omega) hn]
      simp
  have hsum : ∀ n : ℕ, ∫ z in Ω, (cutoff Ω (n + 1) z * dbar u z) * F z
      = -∫ z in Ω, (u z * dbar (cutoff Ω (n + 1)) z) * F z :=
    fun n => eq_neg_of_add_eq_zero_left (hstep (n + 1) (by omega))
  have limA' : Tendsto (fun n : ℕ => ∫ z in Ω, (cutoff Ω (n + 1) z * dbar u z) * F z) atTop (𝓝 0) := by
    simp_rw [hsum]
    simpa using limB.neg
  have := tendsto_nhds_unique limA limA'
  rw [← this]
  congr 1
  funext z
  ring

end

end LbbReliab
