import Mathlib
import LbbReliab.Main
import LbbReliab.Bergman.DiskRep
import LbbReliab.Bergman.IBPGeneral

/-!
# Discharging (H-MI), (H-Tay), (H-Rep) for the mean-zero Bergman space of a bounded open set
-/

open MeasureTheory Metric Complex ComplexConjugate Filter Topology Set Matrix Function

namespace LbbReliab

noncomputable section

/-- The mean-zero Bergman space `A²₀(Ω)` (functions on `ℂ`, only their values on `Ω` matter). -/
def bergman0 (Ω : Set ℂ) : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f Ω ∧ MemLp f 2 (volume.restrict Ω) ∧ ∫ z in Ω, f z = 0}

lemma bergman0_rot (Ω : Set ℂ) :
    ∀ f ∈ bergman0 Ω, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ bergman0 Ω := by
  rintro f ⟨h1, h2, h3⟩ u _
  refine ⟨(differentiableOn_const u).mul h1, h2.const_mul u, ?_⟩
  rw [integral_const_mul, h3, mul_zero]

lemma finite_restrict {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne

/-! ### (H-MI) -/

lemma dbar_affine_of_eventually {m : ℂ → ℂ} {z α β γ : ℂ}
    (h : m =ᶠ[𝓝 z] fun y => α * y + β * conj y + γ) : dbar m z = β := by
  set Lm : ℂ →L[ℝ] ℂ := α • ContinuousLinearMap.id ℝ ℂ + β • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hL : ∀ y, Lm y = α * y + β * conj y := by
    intro y; simp [Lm]
  have hd : HasFDerivAt (fun y => α * y + β * conj y + γ) Lm z := by
    have h1 := (Lm.hasFDerivAt (x := z)).add_const γ
    have e : (fun y => Lm y + γ) = fun y => α * y + β * conj y + γ := by
      funext y; rw [hL]
    rwa [e] at h1
  unfold dbar
  rw [h.fderiv_eq, hd.fderiv, hL, hL]
  simp only [map_one, mul_one, Complex.conj_I]
  rw [div_eq_iff two_ne_zero]
  linear_combination (α - β) * Complex.I_mul_I

/-- **(H-MI) from (L)**: for a Lipschitz multiplier `m`, zero outside `Ω`, affine
`m = α_i z + β_i z̄ + γ_i` on each `T_i` with `w_i = 1 - β_i`, and `|∂T_i| = 0`. -/
theorem mult_identity {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι] {T : ι → Set ℂ} (hTm : ∀ i, MeasurableSet (T i))
    (hTd : Pairwise (Disjoint on T)) (hTc : ∀ᵐ x ∂(volume.restrict Ω), x ∈ ⋃ i, T i)
    (w : ι → ℂ) {m : ℂ → ℂ} {Lm : NNReal} (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ Ω, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    (hTfr : ∀ i, volume (frontier (T i)) = 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hf2 : MemLp f 2 (volume.restrict Ω)) :
    ∫ x, f x ^ 2 ∂(volume.restrict Ω) = ∑ i, w i * ∫ x in T i, f x ^ 2 ∂(volume.restrict Ω) := by
  haveI := finite_restrict hΩb
  set μ := (volume : Measure ℂ).restrict Ω
  have hL : ∫ z, f z ^ 2 * dbar m z ∂μ = 0 :=
    ibp_lipschitz hΩ hΩb (F := fun z => f z ^ 2) (hf.pow 2) (int_sq hf2) hm hm0
  have hsq := int_sq hf2
  have iD : Integrable (fun z => f z ^ 2 * dbar m z) μ := by
    have := Integrable.bdd_mul (c := (Lm : ℝ)) hsq (measurable_dbar m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => norm_dbar_le hm z)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only; ring
  have i1 : Integrable (fun z => f z ^ 2 * (1 - dbar m z)) μ := by
    refine (hsq.sub iD).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  have step1 : ∫ x, f x ^ 2 ∂μ = ∫ x, f x ^ 2 * (1 - dbar m x) ∂μ := by
    have e : (fun z => f z ^ 2 * (1 - dbar m z)) = fun z => f z ^ 2 - f z ^ 2 * dbar m z := by
      funext z; ring
    rw [e, integral_sub hsq iD, hL, sub_zero]
  rw [step1, integral_eq_sum_parts hTm hTd hTc i1]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨α, β, γ, hmT, hw⟩ := hm_aff i
  have hae : ∀ᵐ x ∂μ, x ∈ T i → f x ^ 2 * (1 - dbar m x) = w i * f x ^ 2 := by
    have h0 : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ frontier (T i) :=
      (measure_eq_zero_iff_ae_notMem).1 (hTfr i)
    filter_upwards [ae_restrict_of_ae h0] with x hx hxT
    have hint : x ∈ interior (T i) := by
      by_contra h
      exact hx ⟨subset_closure hxT, h⟩
    have hev : m =ᶠ[𝓝 x] fun y => α * y + β * conj y + γ := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy
      exact hmT y hy
    rw [dbar_affine_of_eventually hev, hw]
    ring
  rw [setIntegral_congr_ae (hTm i) hae, integral_const_mul]

/-! ### (H-Tay) -/

/-- Global Taylor functionals `ℓ_b(f) = sc_b · c_{deg b}(f; ctr b)`. -/
def lB {N : ℕ} (ctr : Fin N → ℂ) (deg : Fin N → ℕ) (sc : Fin N → ℂ) (f : ℂ → ℂ) (b : Fin N) : ℂ :=
  sc b * tcoef f (ctr b) (deg b)

/-- Scaled monomial basis on cell `j`: `φ_{j,n}(z) = (z - a_j)^n / sc_{idx j n}`. -/
def phiB {J : Type*} {N p : ℕ} (a : J → ℂ) (sc : Fin N → ℂ) (idx : J → Fin (p + 1) → Fin N)
    (j : J) (n : Fin (p + 1)) (z : ℂ) : ℂ :=
  (z - a j) ^ (n : ℕ) / sc (idx j n)

lemma tpoly_phiB {J : Type*} {N p : ℕ} (ctr : Fin N → ℂ) (deg : Fin N → ℕ) (sc : Fin N → ℂ)
    (hsc : ∀ b, sc b ≠ 0) (a : J → ℂ) (idx : J → Fin (p + 1) → Fin N)
    (hc : ∀ j n, ctr (idx j n) = a j) (hd : ∀ j n, deg (idx j n) = n) (f : ℂ → ℂ) (j : J) (x : ℂ) :
    tpoly (phiB a sc idx) idx j (lB ctr deg sc f) x = tpolyT f (a j) (p + 1) x := by
  unfold tpoly tpolyT lB phiB
  rw [← Fin.sum_univ_eq_sum_range (fun n => tcoef f (a j) n * (x - a j) ^ n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hc, hd]
  field_simp [hsc (idx j n)]

lemma taylor_inst {Ω : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hf2 : MemLp f 2 (volume.restrict Ω)) {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {C : Set ℂ} (hC : C ⊆ closedBall a r) (hCm : MeasurableSet C) (hD : ball a R ⊆ Ω) (p : ℕ) :
    ∫ x in C, ‖f x - tpolyT f a (p + 1) x‖ ^ 2 ∂(volume.restrict Ω)
      ≤ (r / R) ^ (2 * p + 4) * ∫ x in ball a R, ‖f x‖ ^ 2 ∂(volume.restrict Ω) := by
  have hCΩ : C ⊆ Ω := hC.trans ((closedBall_subset_ball hrR).trans hD)
  rw [Measure.restrict_restrict hCm, Set.inter_eq_left.2 hCΩ,
    Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.2 hD]
  have h2 : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball a R) :=
    IntegrableOn.mono_set (int_normsq hf2) hD
  exact taylor_L2 hr hrR (hf.mono hD) h2 hC p

/-! ### (H-Rep) -/

/-- Normalised disk representer `D = 𝒩⁻¹ ψ(|z-c|)(z-c)^n` on `B(c,R)`, `0` outside. -/
def diskRep (c : ℂ) (R : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (ball c R).indicator (fun z => diskMono c R n z / (repNorm R n : ℂ)) z

lemma repNorm_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < repNorm R n := by
  unfold repNorm; positivity

lemma rep_disk_inst {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hcl : closedBall c R ⊆ Ω) (n : ℕ) :
    ∫ x, f x * conj (diskRep c R n x) ∂(volume.restrict Ω) = tcoef f c n := by
  obtain ⟨δ, hδ, hth⟩ := (isCompact_closedBall c R).exists_thickening_subset_open hΩ hcl
  rw [thickening_closedBall hδ hR.le] at hth
  have hb : ball c R ⊆ Ω := ball_subset_closedBall.trans hcl
  have e : (fun x => f x * conj (diskRep c R n x))
      = (ball c R).indicator (fun x => f x * conj (diskMono c R n x) / (repNorm R n : ℂ)) := by
    funext x
    unfold diskRep
    by_cases hx : x ∈ ball c R
    · rw [indicator_of_mem hx, indicator_of_mem hx, map_div₀, Complex.conj_ofReal]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  rw [e, integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    Set.inter_eq_left.2 hb, integral_div, disk_rep hR (by linarith : R < δ + R) (hf.mono hth) n]
  have hN : (repNorm R n : ℂ) ≠ 0 := by exact_mod_cast (repNorm_pos hR n).ne'
  field_simp

lemma conj_dz (χ : ℂ → ℂ) (z : ℂ) : conj (dz χ z) = dbar (fun w => conj (χ w)) z := by
  have h := (Complex.conjCLE).comp_fderiv (f := χ) (x := z)
  simp only [Function.comp_def, Complex.conjCLE_apply] at h
  unfold dz dbar
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
  ring

/-- Coefficient `c_s` (`1` for real parts, `i` for imaginary parts). -/
def cS {N : ℕ} (j : Fin (N + N)) : ℂ := Sum.elim (fun _ => 1) (fun _ => I) (finSumFinEquiv.symm j)

/-- Base index `a` of the real index `j = s N + a`. -/
def cB {N : ℕ} (j : Fin (N + N)) : Fin N := Sum.elim id id (finSumFinEquiv.symm j)

/-- The explicit representers (paper (rep), audit (M3)):
`K_j = c_s · conj(sc_a) · D_a - ∂χ_j - γ_j`. -/
def bergRep {N : ℕ} (ctr : Fin N → ℂ) (deg : Fin N → ℕ) (sc : Fin N → ℂ) (Rr : Fin N → ℝ)
    (χ : Fin (N + N) → ℂ → ℂ) (γ : Fin (N + N) → ℂ) (j : Fin (N + N)) (z : ℂ) : ℂ :=
  cS j * conj (sc (cB j)) * diskRep (ctr (cB j)) (Rr (cB j)) (deg (cB j)) z - dz (χ j) z - γ j

lemma memLp_diskRep {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω) (c : ℂ) (R : ℝ) (n : ℕ) :
    MemLp (diskRep c R n) 2 (volume.restrict Ω) := by
  haveI := finite_restrict hΩb
  have hcont : Continuous (fun z => diskMono c R n z / (repNorm R n : ℂ)) := by
    unfold diskMono; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound ((hcont.measurable.indicator measurableSet_ball).aestronglyMeasurable)
    (max M 0) (Filter.Eventually.of_forall fun z => ?_)
  unfold diskRep
  by_cases hz : z ∈ ball c R
  · rw [indicator_of_mem hz]; exact (hM z (ball_subset_closedBall hz)).trans (le_max_left _ _)
  · rw [indicator_of_notMem hz, norm_zero]; exact le_max_right _ _

lemma memLp_bergRep {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω) {N : ℕ} (ctr : Fin N → ℂ)
    (deg : Fin N → ℕ) (sc : Fin N → ℂ) (Rr : Fin N → ℝ) (χ : Fin (N + N) → ℂ → ℂ)
    {Lχ : Fin (N + N) → NNReal} (hχ : ∀ j, LipschitzWith (Lχ j) (χ j)) (γ : Fin (N + N) → ℂ)
    (j : Fin (N + N)) : MemLp (bergRep ctr deg sc Rr χ γ j) 2 (volume.restrict Ω) := by
  haveI := finite_restrict hΩb
  have h1 := (memLp_diskRep hΩb (ctr (cB j)) (Rr (cB j)) (deg (cB j))).const_mul
    (cS j * conj (sc (cB j)))
  have h2 : MemLp (dz (χ j)) 2 (volume.restrict Ω) :=
    MemLp.of_bound (measurable_dz _).aestronglyMeasurable (Lχ j)
      (Filter.Eventually.of_forall fun z => norm_dz_le (hχ j) z)
  exact (h1.sub h2).sub (memLp_const (γ j))

lemma integral_lin3 {μ : Measure ℂ} {A B C : ℂ → ℂ} (hA : Integrable A μ) (hB : Integrable B μ)
    (hC : Integrable C μ) (k : ℂ) :
    ∫ x, (k * A x - B x - C x) ∂μ = k * (∫ x, A x ∂μ) - (∫ x, B x ∂μ) - ∫ x, C x ∂μ := by
  have h1 := integral_sub ((hA.const_mul k).sub hB) hC
  simp only [Pi.sub_apply] at h1
  rw [h1, integral_sub (hA.const_mul k) hB, integral_const_mul]

lemma cS_inl {N : ℕ} (b : Fin N) : cS (finSumFinEquiv (Sum.inl b) : Fin (N + N)) = 1 := by
  unfold cS; rw [Equiv.symm_apply_apply]; rfl
lemma cS_inr {N : ℕ} (b : Fin N) : cS (finSumFinEquiv (Sum.inr b) : Fin (N + N)) = I := by
  unfold cS; rw [Equiv.symm_apply_apply]; rfl
lemma cB_inl {N : ℕ} (b : Fin N) : cB (finSumFinEquiv (Sum.inl b) : Fin (N + N)) = b := by
  unfold cB; rw [Equiv.symm_apply_apply]; rfl
lemma cB_inr {N : ℕ} (b : Fin N) : cB (finSumFinEquiv (Sum.inr b) : Fin (N + N)) = b := by
  unfold cB; rw [Equiv.symm_apply_apply]; rfl

/-- **(H-Rep) from (L) and the disk identity.** -/
theorem rep_inst {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {N : ℕ}
    (ctr : Fin N → ℂ) (deg : Fin N → ℕ) (sc : Fin N → ℂ) (Rr : Fin N → ℝ)
    (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ Ω)
    (χ : Fin (N + N) → ℂ → ℂ) {Lχ : Fin (N + N) → NNReal} (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ Ω, χ j z = 0) (γ : Fin (N + N) → ℂ)
    {f : ℂ → ℂ} (hf : f ∈ bergman0 Ω) (j : Fin (N + N)) :
    realify (lB ctr deg sc f) j
      = (∫ x, f x * conj (bergRep ctr deg sc Rr χ γ j x) ∂(volume.restrict Ω)).re := by
  haveI := finite_restrict hΩb
  obtain ⟨hfd, hf2, hf0⟩ := hf
  set μ := (volume : Measure ℂ).restrict Ω
  set b := cB j
  have hχc : LipschitzWith (1 * Lχ j) (fun w => conj (χ j w)) :=
    Complex.isometry_conj.lipschitz.comp (hχ j)
  have e : ∀ x, f x * conj (bergRep ctr deg sc Rr χ γ j x)
      = (conj (cS j) * sc b) * (f x * conj (diskRep (ctr b) (Rr b) (deg b) x))
        - f x * dbar (fun w => conj (χ j w)) x - conj (γ j) * f x := by
    intro x
    unfold bergRep
    rw [map_sub, map_sub, map_mul, map_mul, Complex.conj_conj, conj_dz]
    ring
  simp_rw [e]
  have iA : Integrable (fun x => f x * conj (diskRep (ctr b) (Rr b) (deg b) x)) μ :=
    int_mul hf2 (memLp_conj (memLp_diskRep hΩb _ _ _))
  have iB : Integrable (fun x => f x * dbar (fun w => conj (χ j w)) x) μ :=
    int_mul hf2 (MemLp.of_bound (measurable_dbar _).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun z => norm_dbar_le hχc z))
  have hf1 : Integrable f μ := hf2.integrable one_le_two
  have iC : Integrable (fun x => conj (γ j) * f x) μ := hf1.const_mul _
  rw [integral_lin3 iA iB iC, rep_disk_inst hΩ hfd (hRr b) (hRrΩ b),
    ibp_lipschitz hΩ hΩb hfd hf1 hχc (fun z hz => by simp [hχ0 j z hz]),
    integral_const_mul, hf0, mul_zero, sub_zero, sub_zero]
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl a =>
    simp only [b, realify_inl, cS_inl, cB_inl, lB, map_one, one_mul]
  | inr a =>
    simp only [b, realify_inr, cS_inr, cB_inr, lB, Complex.conj_I]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.mul_im]
    ring

/-! ### The assembled theorem -/

lemma memLp_phiB {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω) {J : Type*} {N p : ℕ} (a : J → ℂ)
    (sc : Fin N → ℂ) (idx : J → Fin (p + 1) → Fin N) {C : J → Set ℂ} (hCm : ∀ j, MeasurableSet (C j))
    {r : J → ℝ} (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (j : J) (n : Fin (p + 1)) :
    MemLp (phiB a sc idx j n) 2 ((volume.restrict Ω).restrict (C j)) := by
  haveI := finite_restrict hΩb
  have hcont : Continuous (phiB a sc idx j n) := by unfold phiB; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall (a j) (r j)).exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
  rw [ae_restrict_iff' (hCm j)]
  exact Filter.Eventually.of_forall fun z hz => hM z (hCball j hz)

/-- **Reliability theorem for the mean-zero Bergman space** of a bounded open `Ω ⊆ ℂ`:
the analytic hypotheses (H-MI), (H-Tay), (H-Rep) of `reliability` are discharged; what remains
are data-checkable geometric facts, the multiplier data, and the numerical certificate
((H-Up), `ρ ≤ εc`, (H-Q), (crit)). -/
theorem reliability_bergman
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
    (η ε : ℝ) (hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / η) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ ε * cT κ0 w passive i)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUp : ∀ y, gramR (volume.restrict Ω) T κ0 w passive (bergRep ctr deg sc Rr χ γ) y
        ≤ y ⬝ᵥ (Rup *ᵥ y))
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint (volume.restrict Ω) C w parent (phiB a sc idx) idx η c
        ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    ∀ f ∈ bergman0 Ω, ‖∫ x in Ω, f x ^ 2‖ ≤ κ0 * ∫ x in Ω, ‖f x‖ ^ 2 :=
  reliability (volume.restrict Ω) (bergman0 Ω) (fun f hf => hf.2.1) T hTm hTd hTc w passive κ0 hκ0 hpas
    (fun f hf => mult_identity hΩ hΩb hTm hTd hTc w hm hm0 hm_aff hTfr hf.1 hf.2.1)
    C parent hCm hCd hCpar hCcov (lB ctr deg sc) (phiB a sc idx) idx
    (memLp_phiB hΩb a sc idx hCm hCball) (fun j => ball (a j) (Rd j)) (fun j => measurableSet_ball)
    (fun j => r j / Rd j) p
    (fun f hf j => by
      have h := taylor_inst hf.1 hf.2.1 (hr0 j) (hrR j) (hCball j) (hCm j) (hDΩ j) p
      simp only [tpoly_phiB ctr deg sc hsc a idx hidx_c hidx_d f j]
      exact h)
    η ε hη hε0 hε1 hρ (bergRep ctr deg sc Rr χ γ) (memLp_bergRep hΩb ctr deg sc Rr χ hχ γ)
    (fun f hf j => rep_inst hΩ hΩb ctr deg sc Rr hRr hRrΩ χ hχ hχ0 γ hf j)
    Rup hRup hUp (bergman0_rot Ω) MQ hQ hcrit

/-- Supremum form: `κ(Ω) := sup { |∫_Ω f²| / ∫_Ω |f|² : f ∈ A²₀(Ω), f ≠ 0 } ≤ κ₀`. -/
theorem kappa_le_bergman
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
    (η ε : ℝ) (hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / η) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ ε * cT κ0 w passive i)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUp : ∀ y, gramR (volume.restrict Ω) T κ0 w passive (bergRep ctr deg sc Rr χ γ) y
        ≤ y ⬝ᵥ (Rup *ᵥ y))
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint (volume.restrict Ω) C w parent (phiB a sc idx) idx η c
        ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    sSup {s : ℝ | ∃ f ∈ bergman0 Ω, 0 < ∫ x in Ω, ‖f x‖ ^ 2 ∧
        s = ‖∫ x in Ω, f x ^ 2‖ / ∫ x in Ω, ‖f x‖ ^ 2} ≤ κ0 := by
  apply Real.sSup_le _ hκ0.le
  rintro s ⟨f, hf, hpos, rfl⟩
  rw [div_le_iff₀ hpos]
  exact (reliability (volume.restrict Ω) (bergman0 Ω) (fun f hf => hf.2.1) T hTm hTd hTc w passive κ0 hκ0 hpas
    (fun f hf => mult_identity hΩ hΩb hTm hTd hTc w hm hm0 hm_aff hTfr hf.1 hf.2.1)
    C parent hCm hCd hCpar hCcov (lB ctr deg sc) (phiB a sc idx) idx
    (memLp_phiB hΩb a sc idx hCm hCball) (fun j => ball (a j) (Rd j)) (fun j => measurableSet_ball)
    (fun j => r j / Rd j) p
    (fun f hf j => by
      have h := taylor_inst hf.1 hf.2.1 (hr0 j) (hrR j) (hCball j) (hCm j) (hDΩ j) p
      simp only [tpoly_phiB ctr deg sc hsc a idx hidx_c hidx_d f j]
      exact h)
    η ε hη hε0 hε1 hρ (bergRep ctr deg sc Rr χ γ) (memLp_bergRep hΩb ctr deg sc Rr χ hχ γ)
    (fun f hf j => rep_inst hΩ hΩb ctr deg sc Rr hRr hRrΩ χ hχ hχ0 γ hf j)
    Rup hRup hUp (bergman0_rot Ω) MQ hQ hcrit) f hf

end

end LbbReliab
