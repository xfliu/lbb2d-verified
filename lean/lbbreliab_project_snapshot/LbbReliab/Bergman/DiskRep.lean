import Mathlib
import LbbReliab.Bergman.Taylor

/-!
# The disk representer identity

`∫_{B(a,R')} f(z) · conj(ψ(|z-a|) (z-a)^n) dA = c_n(f) · π R'^{2n+2}/((n+1)(n+2))`,
`ψ(ϱ) = 1 - ϱ²/R'²`, for `f` holomorphic on a larger disk `B(a,R₀)`, `R' < R₀`.
-/

open MeasureTheory Metric Complex ComplexConjugate Real Filter Topology

namespace LbbReliab

noncomputable section

/-- The normalisation `𝒩_n = π R'^{2n+2}/((n+1)(n+2))`. -/
def repNorm (R' : ℝ) (n : ℕ) : ℝ := π * R' ^ (2 * n + 2) / ((n + 1) * (n + 2))

/-- The disk representer profile `ψ(|z-a|)(z-a)^n` on `B(a,R')` (not normalised, not cut off). -/
def diskMono (a : ℂ) (R' : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (((1 - ‖z - a‖ ^ 2 / R' ^ 2 : ℝ)) : ℂ) * (z - a) ^ n

theorem disk_rep {f : ℂ → ℂ} {a : ℂ} {R' R0 : ℝ} (hR' : 0 < R') (hR0 : R' < R0)
    (hf : DifferentiableOn ℂ f (ball a R0)) (n : ℕ) :
    ∫ z in ball a R', f z * conj (diskMono a R' n z) = tcoef f a n * (repNorm R' n : ℂ) := by
  unfold diskMono
  rw [setIntegral_ball_translate]
  simp only [add_sub_cancel_right]
  set ρ' := (R' + R0) / 2 with hρ'
  have h0 : 0 ≤ ρ' := by rw [hρ']; linarith
  have h1 : ρ' < R0 := by rw [hρ']; linarith
  set Bd := ∑' k, ‖tcoef f a k‖ * ρ' ^ k
  set g : ℕ → ℂ → ℂ := fun N z =>
    tpolyT f a N (z + a) * conj ((((1 - ‖z‖ ^ 2 / R' ^ 2 : ℝ)) : ℂ) * z ^ n) with hg
  have hψ : ∀ z ∈ ball (0 : ℂ) R', ‖conj ((((1 - ‖z‖ ^ 2 / R' ^ 2 : ℝ)) : ℂ) * z ^ n)‖ ≤ R' ^ n := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [Complex.norm_conj, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hz2 : ‖z‖ ^ 2 / R' ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) hz.le 2
    have hz3 : 0 ≤ ‖z‖ ^ 2 / R' ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith)]
    calc (1 - ‖z‖ ^ 2 / R' ^ 2) * ‖z‖ ^ n ≤ 1 * R' ^ n :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (by positivity) zero_le_one
      _ = R' ^ n := one_mul _
  have hlim : Tendsto (fun N => ∫ z in ball (0 : ℂ) R', g N z) atTop
      (𝓝 (∫ z in ball (0 : ℂ) R', f (z + a) * conj ((((1 - ‖z‖ ^ 2 / R' ^ 2 : ℝ)) : ℂ) * z ^ n))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Bd * R' ^ n)
    · intro N
      exact (Continuous.aestronglyMeasurable (by rw [hg]; simp only; unfold tpolyT; fun_prop))
    · exact integrableOn_const measure_ball_lt_top.ne
    · intro N
      rw [ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall fun z hz => ?_
      simp only [hg]
      rw [norm_mul]
      have hza : z + a ∈ closedBall a ρ' := by
        rw [mem_closedBall, Complex.dist_eq, add_sub_cancel_right]
        rw [mem_ball_zero_iff] at hz
        rw [hρ']; linarith
      exact mul_le_mul (tpolyT_bound hf h0 h1 hza N) (hψ z hz) (norm_nonneg _)
        ((norm_nonneg _).trans (tpolyT_bound hf h0 h1 hza N))
    · rw [ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall fun z hz => ?_
      have hza : z + a ∈ ball a R0 := by
        rw [mem_ball, Complex.dist_eq, add_sub_cancel_right]
        rw [mem_ball_zero_iff] at hz
        linarith
      exact (taylor_tendsto hf hza).mul tendsto_const_nhds
  have hval : ∀ N, n < N → ∫ z in ball (0 : ℂ) R', g N z = tcoef f a n * (repNorm R' n : ℂ) := by
    intro N hN
    have e : ∀ z : ℂ, g N z = ∑ k ∈ Finset.range N,
        tcoef f a k * ((((1 - ‖z‖ ^ 2 / R' ^ 2 : ℝ)) : ℂ) * z ^ k * conj z ^ n) := by
      intro z
      simp only [hg, tpolyT, add_sub_cancel_right, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal, map_pow]
      ring
    simp_rw [e]
    have hint : ∀ k : ℕ, IntegrableOn
        (fun z : ℂ => (((1 - ‖z‖ ^ 2 / R' ^ 2 : ℝ)) : ℂ) * z ^ k * conj z ^ n) (ball (0 : ℂ) R') :=
      fun k => integrableOn_ball_of_continuous (by fun_prop) 0 R'
    rw [integral_finsetSum _ (fun k _ => Integrable.const_mul (hint k) _)]
    simp_rw [integral_const_mul]
    have hpair := fun k => ball_mono_pair R' (fun y => 1 - y ^ 2 / R' ^ 2) k n
    simp_rw [hpair]
    rw [Finset.sum_eq_single n]
    · simp only [ite_true]
      congr 1
      congr 1
      rw [repNorm, ← ball_moment_psi R' hR' n]
      congr 1
      funext z
      ring
    · intro k _ hk; simp [hk]
    · intro hn; exact absurd (Finset.mem_range.mpr hN) hn
  have hconst : Tendsto (fun N => ∫ z in ball (0 : ℂ) R', g N z) atTop
      (𝓝 (tcoef f a n * (repNorm R' n : ℂ))) := by
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨n + 1, fun N hN => (hval N (by omega)).symm⟩
  exact tendsto_nhds_unique hlim hconst

end

end LbbReliab
