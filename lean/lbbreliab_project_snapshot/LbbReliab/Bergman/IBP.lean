import Mathlib

/-!
# Integration by parts against holomorphic functions, lemma (L)

`∂̄u := (Du·1 + i·Du·i)/2` with `Du = fderiv ℝ u` (a.e. the Wirtinger derivative of a Lipschitz `u`).
(i) `ibp_compact`: `u` Lipschitz with compact support `K ⊆ Ω`, `F` holomorphic on `Ω` ⇒ `∫ F ∂̄u = 0`.
-/

open MeasureTheory Metric Complex Filter Topology Set

namespace LbbReliab

noncomputable section

/-- `∂̄u = (∂ₓu + i ∂ᵧu)/2` (real Fréchet derivative; `0` where `u` is not differentiable). -/
def dbar (u : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ u z 1 + I * fderiv ℝ u z I) / 2

/-- `∂u = (∂ₓu - i ∂ᵧu)/2`. -/
def dz (u : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ u z 1 - I * fderiv ℝ u z I) / 2

lemma measurable_dbar (u : ℂ → ℂ) : Measurable (dbar u) := by
  unfold dbar
  exact ((measurable_fderiv_apply_const ℝ u 1).add
    (measurable_const.mul (measurable_fderiv_apply_const ℝ u I))).div_const 2

lemma measurable_dz (u : ℂ → ℂ) : Measurable (dz u) := by
  unfold dz
  exact ((measurable_fderiv_apply_const ℝ u 1).sub
    (measurable_const.mul (measurable_fderiv_apply_const ℝ u I))).div_const 2

lemma norm_fderiv_apply_le {u : ℂ → ℂ} {L : NNReal} (hu : LipschitzWith L u) (z v : ℂ) :
    ‖fderiv ℝ u z v‖ ≤ L * ‖v‖ := by
  have h := norm_fderiv_le_of_lipschitz ℝ hu (x₀ := z)
  calc ‖fderiv ℝ u z v‖ ≤ ‖fderiv ℝ u z‖ * ‖v‖ := (fderiv ℝ u z).le_opNorm v
    _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)

lemma norm_dbar_le {u : ℂ → ℂ} {L : NNReal} (hu : LipschitzWith L u) (z : ℂ) : ‖dbar u z‖ ≤ L := by
  unfold dbar
  have h1 := norm_fderiv_apply_le hu z 1
  have h2 := norm_fderiv_apply_le hu z I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  rw [norm_div, Complex.norm_ofNat]
  have h3 : ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z 1‖ + ‖fderiv ℝ u z I‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  linarith

lemma norm_dz_le {u : ℂ → ℂ} {L : NNReal} (hu : LipschitzWith L u) (z : ℂ) : ‖dz u z‖ ≤ L := by
  unfold dz
  have h1 := norm_fderiv_apply_le hu z 1
  have h2 := norm_fderiv_apply_le hu z I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  rw [norm_div, Complex.norm_ofNat]
  have h3 : ‖fderiv ℝ u z 1 - I * fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z 1‖ + ‖fderiv ℝ u z I‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  linarith

/-- For a holomorphic function `∂̄F = 0`. -/
lemma dbar_of_differentiableAt {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F z) : dbar F z = 0 := by
  unfold dbar
  rw [h.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have hI : fderiv ℂ F z I = I * fderiv ℂ F z 1 := by
    rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  rw [hI, ← mul_assoc, Complex.I_mul_I]
  ring

lemma integrable_of_contOn_cpt {g : ℂ → ℂ} {s : Set ℂ} (hs : IsCompact s) (hg : ContinuousOn g s)
    (h0 : ∀ z ∉ s, g z = 0) : Integrable g := by
  have h1 : IntegrableOn g s := hg.integrableOn_compact hs
  rw [← integrableOn_univ]
  exact h1.of_forall_sdiff_eq_zero MeasurableSet.univ (fun z hz => h0 z hz.2)

lemma integral_mul_shift (F u : ℂ → ℂ) (v : ℂ) :
    ∫ z, F z * u (z + v) = ∫ z, F (z - v) * u z := by
  have h := integral_add_right_eq_self (μ := (volume : Measure ℂ)) (fun z => F (z - v) * u z) v
  simp only [add_sub_cancel_right] at h
  exact h

lemma integral_comb {A B C : ℂ → ℂ} (hA : Integrable A) (hB : Integrable B) (hC : Integrable C) :
    ∫ z, (A z - B z + I * (C z - B z)) = ((∫ z, A z) - ∫ z, B z) + I * ((∫ z, C z) - ∫ z, B z) := by
  have h := integral_add (hA.sub hB) ((hC.sub hB).const_mul I)
  simp only [Pi.sub_apply] at h
  rw [h, integral_sub hA hB, integral_const_mul, integral_sub hC hB]

/-- Difference quotient along a real line. -/
lemma dq_line {u : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ u z) (w : ℂ) :
    Tendsto (fun t : ℝ => (u (z + t * w) - u z) / t) (𝓝[≠] 0) (𝓝 (fderiv ℝ u z w)) := by
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * w) w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).const_add z
    simpa using h
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [hasDerivAt_iff_tendsto_slope] at hc
  refine hc.congr (fun t => ?_)
  simp only [slope_def_module, Function.comp_def, sub_zero, Complex.ofReal_zero, zero_mul, add_zero]
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Forward quotient for `∂̄`. -/
def Dq (u : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  ((u (z + t) - u z) + I * (u (z + t * I) - u z)) / (2 * t)

/-- Backward quotient for `∂̄`. -/
def Dqm (u : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  ((u (z - t) - u z) + I * (u (z - t * I) - u z)) / (2 * t)

lemma Dq_tendsto {u : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ u z) :
    Tendsto (Dq u z) (𝓝[≠] 0) (𝓝 (dbar u z)) := by
  have h := ((dq_line hd 1).add ((dq_line hd I).const_mul I)).div_const 2
  refine h.congr (fun t => ?_)
  simp only [Dq, mul_one]
  ring

lemma Dqm_tendsto {u : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ u z) :
    Tendsto (Dqm u z) (𝓝[≠] 0) (𝓝 (-dbar u z)) := by
  have h := ((dq_line hd (-1)).add ((dq_line hd (-I)).const_mul I)).div_const 2
  have e : (fderiv ℝ u z (-1) + I * fderiv ℝ u z (-I)) / 2 = -dbar u z := by
    simp only [map_neg, dbar]; ring
  rw [e] at h
  refine h.congr (fun t => ?_)
  simp only [Dqm, mul_neg, mul_one, ← sub_eq_add_neg]
  ring

lemma norm_Dq_le {u : ℂ → ℂ} {L : NNReal} (hu : LipschitzWith L u) (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    ‖Dq u z t‖ ≤ L := by
  unfold Dq
  have h1 : ‖u (z + t) - u z‖ ≤ L * |t| := by
    have := hu.dist_le_mul (z + t) z
    rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at this
  have h2 : ‖u (z + t * I) - u z‖ ≤ L * |t| := by
    have := hu.dist_le_mul (z + t * I) z
    rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at this
  have ht' : 0 < |t| := abs_pos.mpr ht
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (by positivity)]
  calc ‖u (z + t) - u z + I * (u (z + t * I) - u z)‖
      ≤ ‖u (z + t) - u z‖ + ‖u (z + t * I) - u z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ L * |t| + L * |t| := add_le_add h1 h2
    _ = L * (2 * |t|) := by ring

/-- **(L), compact support case.** -/
theorem ibp_compact {Ω : Set ℂ} (hΩ : IsOpen Ω) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω)
    {u : ℂ → ℂ} {L : NNReal} (hu : LipschitzWith L u) {K : Set ℂ} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hsupp : ∀ z ∉ K, u z = 0) : ∫ z, F z * dbar u z = 0 := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  set K' := cthickening (δ / 2) K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  have hK'Ω : K' ⊆ Ω := (cthickening_subset_thickening' hδ (by linarith) K).trans hδΩ
  have hKK' : K ⊆ K' := self_subset_cthickening K
  have hFc : ContinuousOn F K' := hF.continuousOn.mono hK'Ω
  obtain ⟨MF, hMF⟩ := hK'.exists_bound_of_continuousOn hFc
  have hdF : DifferentiableOn ℂ (deriv F) Ω := hF.deriv hΩ
  obtain ⟨MD, hMD⟩ := hK'.exists_bound_of_continuousOn (hdF.continuousOn.mono hK'Ω)
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  have huc := hu.continuous
  -- points near `K`
  have hnear : ∀ z w : ℂ, w ∈ K → dist z w ≤ δ / 2 → z ∈ K' :=
    fun z w hw hd => mem_cthickening_of_dist_le z w (δ / 2) K hw hd
  -- the eventual set of `t`
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ |t| < δ / 2 := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < δ / 2 := by
      apply nhdsWithin_le_nhds
      have := Metric.ball_mem_nhds (0 : ℝ) (by linarith : (0 : ℝ) < δ / 2)
      filter_upwards [this] with t ht
      rwa [mem_ball, Real.dist_eq, sub_zero] at ht
    filter_upwards [h1, h2] with t h1 h2 using ⟨h1, h2⟩
  -- shifts of size `|t|` stay close
  have hshift : ∀ (t : ℝ) (v : ℂ), ‖v‖ = |t| → |t| < δ / 2 → ∀ z, z + v ∈ K → z ∈ K' := by
    intro t v hv ht z hz
    apply hnear z (z + v) hz
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hv]; exact ht.le
  have hshift' : ∀ (t : ℝ) (v : ℂ), ‖v‖ = |t| → |t| < δ / 2 → ∀ z ∈ K, z - v ∈ K' := by
    intro t v hv ht z hz
    apply hnear (z - v) z hz
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hv]; exact ht.le
  have hnt : ∀ t : ℝ, ‖(t : ℂ)‖ = |t| := fun t => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hntI : ∀ t : ℝ, ‖(t : ℂ) * I‖ = |t| := fun t => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- integrability of the three kinds of terms
  have intA : ∀ (t : ℝ) (v : ℂ), ‖v‖ = |t| → |t| < δ / 2 → Integrable (fun z => F z * u (z + v)) := by
    intro t v hv ht
    refine integrable_of_contOn_cpt hK' (hFc.mul (huc.comp (continuous_id.add continuous_const)).continuousOn) ?_
    intro z hz
    have : u (z + v) = 0 := hsupp _ (fun h => hz (hshift t v hv ht z h))
    simp [this]
  have intB : Integrable (fun z => F z * u z) := by
    refine integrable_of_contOn_cpt hK' (hFc.mul huc.continuousOn) ?_
    intro z hz
    have : u z = 0 := hsupp _ (fun h => hz (hKK' h))
    simp [this]
  have intC : ∀ (t : ℝ) (v : ℂ), ‖v‖ = |t| → |t| < δ / 2 → Integrable (fun z => F (z - v) * u z) := by
    intro t v hv ht
    refine integrable_of_contOn_cpt hK ((hFc.comp (continuousOn_id.sub continuousOn_const)
      (fun z hz => hshift' t v hv ht z hz)).mul huc.continuousOn) ?_
    intro z hz
    simp [hsupp z hz]
  -- the two integrals agree
  have heq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∫ z, F z * Dq u z t = ∫ z, u z * Dqm F z t := by
    filter_upwards [hev] with t ht
    obtain ⟨ht0, htδ⟩ := ht
    have eL : (fun z => F z * Dq u z t) = fun z => (1 / (2 * (t : ℂ))) *
        ((F z * u (z + t) - F z * u z) + I * (F z * u (z + t * I) - F z * u z)) := by
      funext z; simp only [Dq]; ring
    have eR : (fun z => u z * Dqm F z t) = fun z => (1 / (2 * (t : ℂ))) *
        ((F (z - t) * u z - F z * u z) + I * (F (z - t * I) * u z - F z * u z)) := by
      funext z; simp only [Dqm]; ring
    have iA1 := intA t (t : ℂ) (hnt t) htδ
    have iA2 := intA t ((t : ℂ) * I) (hntI t) htδ
    have iC1 := intC t (t : ℂ) (hnt t) htδ
    have iC2 := intC t ((t : ℂ) * I) (hntI t) htδ
    rw [eL, eR, integral_const_mul, integral_const_mul, integral_comb iA1 intB iA2,
      integral_comb iC1 intB iC2, integral_mul_shift F u (t : ℂ), integral_mul_shift F u ((t : ℂ) * I)]
  -- limit 1
  have lim1 : Tendsto (fun t : ℝ => ∫ z, F z * Dq u z t) (𝓝[≠] 0) (𝓝 (∫ z, F z * dbar u z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K'.indicator (fun _ => MF * L)) ?_ ?_ ?_ ?_
    · filter_upwards [hev] with t ht
      have e : (fun z => F z * Dq u z t) = fun z => (1 / (2 * (t : ℂ))) *
          ((F z * u (z + t) - F z * u z) + I * (F z * u (z + t * I) - F z * u z)) := by
        funext z; simp only [Dq]; ring
      rw [e]
      exact ((((intA t _ (hnt t) ht.2).sub intB).add
        (((intA t _ (hntI t) ht.2).sub intB).const_mul I)).const_mul _).aestronglyMeasurable
    · filter_upwards [hev] with t ht
      refine Filter.Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K'
      · rw [indicator_of_mem hz, norm_mul]
        exact mul_le_mul (hMF z hz) (norm_Dq_le hu z ht.1) (norm_nonneg _)
          ((norm_nonneg _).trans (hMF z hz))
      · have h1 : u z = 0 := hsupp _ (fun h => hz (hKK' h))
        have h2 : u (z + t) = 0 := hsupp _ (fun h => hz (hshift t _ (hnt t) ht.2 z h))
        have h3 : u (z + t * I) = 0 := hsupp _ (fun h => hz (hshift t _ (hntI t) ht.2 z h))
        rw [indicator_of_notMem hz]
        simp [Dq, h1, h2, h3]
    · exact (integrableOn_const hK'.measure_lt_top.ne).integrable_indicator hK'.isClosed.measurableSet
    · filter_upwards [hu.ae_differentiableAt (μ := volume)] with z hz
      exact (Dq_tendsto hz).const_mul (F z)
  -- limit 2
  have lim2 : Tendsto (fun t : ℝ => ∫ z, u z * Dqm F z t) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : (0 : ℂ) = ∫ z : ℂ, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => Mu * MD)) ?_ ?_ ?_ ?_
    · filter_upwards [hev] with t ht
      have e : (fun z => u z * Dqm F z t) = fun z => (1 / (2 * (t : ℂ))) *
          ((F (z - t) * u z - F z * u z) + I * (F (z - t * I) * u z - F z * u z)) := by
        funext z; simp only [Dqm]; ring
      rw [e]
      exact ((((intC t _ (hnt t) ht.2).sub intB).add
        (((intC t _ (hntI t) ht.2).sub intB).const_mul I)).const_mul _).aestronglyMeasurable
    · filter_upwards [hev] with t ht
      refine Filter.Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, norm_mul]
        refine mul_le_mul (hMu z hz) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hMu z hz))
        -- mean value bound on the ball `B(z, δ/2) ⊆ K'`
        have hball : ball z (δ / 2) ⊆ K' := fun w hw => hnear w z hz (mem_ball.mp hw).le
        have hdiff : ∀ w ∈ ball z (δ / 2), DifferentiableAt ℂ F w :=
          fun w hw => hF.differentiableAt (hΩ.mem_nhds (hK'Ω (hball hw)))
        have hbd : ∀ w ∈ ball z (δ / 2), ‖deriv F w‖ ≤ MD := fun w hw => hMD w (hball hw)
        have mv : ∀ v : ℂ, ‖v‖ = |t| → ‖F (z - v) - F z‖ ≤ MD * |t| := by
          intro v hv
          have hm : z - v ∈ ball z (δ / 2) := by
            rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv]; exact ht.2
          have := (convex_ball z (δ / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hbd
            (mem_ball_self (by linarith)) hm
          rwa [sub_sub_cancel_left, norm_neg, hv] at this
        have ht' : 0 < |t| := abs_pos.mpr ht.1
        unfold Dqm
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          div_le_iff₀ (by positivity)]
        calc ‖F (z - t) - F z + I * (F (z - t * I) - F z)‖
            ≤ ‖F (z - t) - F z‖ + ‖F (z - t * I) - F z‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ MD * |t| + MD * |t| := add_le_add (mv _ (hnt t)) (mv _ (hntI t))
          _ = MD * (2 * |t|) := by ring
      · rw [indicator_of_notMem hz]
        simp [hsupp z hz]
    · exact (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet
    · refine Filter.Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · have hd : DifferentiableAt ℂ F z := hF.differentiableAt (hΩ.mem_nhds (hKΩ hz))
        have := (Dqm_tendsto (hd.restrictScalars ℝ)).const_mul (u z)
        rwa [dbar_of_differentiableAt hd, neg_zero, mul_zero] at this
      · simp only [hsupp z hz, zero_mul]
        exact tendsto_const_nhds
  exact tendsto_nhds_unique (lim1.congr' heq) lim2

end

end LbbReliab
