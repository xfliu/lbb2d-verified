import Mathlib

/-!
# Monomials on disks: translation, rotation invariance, orthogonality, radial moments
-/

open MeasureTheory Metric Complex ComplexConjugate Real

namespace LbbReliab

noncomputable section

lemma setIntegral_ball_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℂ) (ρ : ℝ) (F : ℂ → E) :
    ∫ z in ball a ρ, F z = ∫ z in ball (0 : ℂ) ρ, F (z + a) := by
  have h := (measurePreserving_add_right (volume : Measure ℂ) a).setIntegral_preimage_emb
    (measurableEmbedding_addRight a) F (ball a ρ)
  rw [preimage_add_right_ball, sub_self] at h
  exact h.symm

lemma setIntegral_ball_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ θ : ℝ) (g : ℂ → E) :
    ∫ z in ball (0 : ℂ) ρ, g (exp (θ * I) * z) = ∫ z in ball (0 : ℂ) ρ, g z := by
  set e := rotation (Circle.exp θ)
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have h := hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding g (ball 0 ρ)
  have hpre : (e : ℂ → ℂ) ⁻¹' ball 0 ρ = ball 0 ρ := by
    ext z
    simp only [Set.mem_preimage, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  rw [hpre] at h
  simpa [e, rotation_apply, Circle.coe_exp] using h

/-- Orthogonality of `z^k` and `z^n` (`k ≠ n`) against any radial weight on a centred disk. -/
lemma ball_orth (ρ : ℝ) (h : ℝ → ℂ) {k n : ℕ} (hkn : k ≠ n) :
    ∫ z in ball (0 : ℂ) ρ, h ‖z‖ * z ^ k * conj z ^ n = 0 := by
  have hd : ((k : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkn)
  set θ : ℝ := π / ((k : ℝ) - n) with hθ
  have hθk : ((k : ℝ) - n) * θ = π := by rw [hθ]; field_simp
  have hp : exp (θ * I) ^ k * conj (exp (θ * I)) ^ n = -1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    have e1 : (k : ℂ) * (θ * I) + (n : ℂ) * (θ * -I) = ((((k : ℝ) - n) * θ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e1, hθk, Complex.exp_pi_mul_I]
  have hrot := setIntegral_ball_rot ρ θ (fun z => h ‖z‖ * z ^ k * conj z ^ n)
  have he : ∀ z : ℂ, h ‖exp (θ * I) * z‖ * (exp (θ * I) * z) ^ k * conj (exp (θ * I) * z) ^ n
      = -(h ‖z‖ * z ^ k * conj z ^ n) := by
    intro z
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, map_mul, mul_pow, mul_pow]
    linear_combination (h ‖z‖ * z ^ k * conj z ^ n) * hp
  simp only [he, integral_neg] at hrot
  have h2 : (2 : ℂ) * (∫ z in ball (0 : ℂ) ρ, h ‖z‖ * z ^ k * conj z ^ n) = 0 := by
    linear_combination -hrot
  simpa using h2

/-- Radial integration on a centred disk: `∫_{B(0,ρ)} h(|z|) = 2π ∫_0^ρ y h(y) dy`. -/
lemma ball_radial (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ℝ → ℝ) :
    ∫ z in ball (0 : ℂ) ρ, h ‖z‖ = 2 * π * ∫ y in (0 : ℝ)..ρ, y * h y := by
  rw [← integral_indicator measurableSet_ball]
  have e : (ball (0 : ℂ) ρ).indicator (fun z => h ‖z‖) = fun z => (Set.Iio ρ).indicator h ‖z‖ := by
    funext z
    simp only [Set.indicator, mem_ball_zero_iff, Set.mem_Iio]
  rw [e, integral_fun_norm_addHaar volume ((Set.Iio ρ).indicator h), Complex.finrank_real_complex]
  have hv : (volume : Measure ℂ).real (ball 0 1) = π := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  have e2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) • (Set.Iio ρ).indicator h y
      = ∫ y in Set.Ioi (0 : ℝ), (Set.Iio ρ).indicator (fun y => y * h y) y := by
    congr 1
    funext y
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs <;> simp
  rw [hv, e2, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

lemma intervalIntegral_pow_succ (ρ : ℝ) (m : ℕ) :
    ∫ y in (0 : ℝ)..ρ, y * y ^ m = ρ ^ (m + 2) / (m + 2) := by
  have e : (fun y : ℝ => y * y ^ m) = fun y => y ^ (m + 1) := by funext y; ring
  rw [e, integral_pow]
  simp only [ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero]
  push_cast
  ring_nf
  done

/-- `∫_{B(0,ρ)} |z|^{2n} = π ρ^{2n+2}/(n+1)`. -/
lemma ball_moment (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∫ z in ball (0 : ℂ) ρ, ‖z‖ ^ (2 * n) = π * ρ ^ (2 * n + 2) / (n + 1) := by
  rw [ball_radial ρ hρ (fun y => y ^ (2 * n)), intervalIntegral_pow_succ]
  push_cast
  field_simp

/-- `∫_{B(0,R)} |z|^{2n} (1 - |z|²/R²) = π R^{2n+2}/((n+1)(n+2))`. -/
lemma ball_moment_psi (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∫ z in ball (0 : ℂ) R, ‖z‖ ^ (2 * n) * (1 - ‖z‖ ^ 2 / R ^ 2)
      = π * R ^ (2 * n + 2) / ((n + 1) * (n + 2)) := by
  rw [ball_radial R hR.le (fun y => y ^ (2 * n) * (1 - y ^ 2 / R ^ 2))]
  have e : (fun y : ℝ => y * (y ^ (2 * n) * (1 - y ^ 2 / R ^ 2)))
      = fun y => y * y ^ (2 * n) - (1 / R ^ 2) * (y * y ^ (2 * n + 2)) := by
    funext y; ring
  rw [e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral_pow_succ, intervalIntegral_pow_succ]
  push_cast
  field_simp
  ring

lemma ofReal_normsq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = conj w * w := by
  rw [Complex.conj_mul']; push_cast; ring

lemma mono_conj_self (z : ℂ) (n : ℕ) : z ^ n * conj z ^ n = ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
  rw [← mul_pow, mul_comm, ← ofReal_normsq, pow_mul]; push_cast; ring

lemma integrableOn_ball_of_continuous {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : Continuous g) (a : ℂ) (ρ : ℝ) : IntegrableOn g (ball a ρ) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall a ρ)).mono_set ball_subset_closedBall

/-- `∫_{B(0,ρ)} h(|z|) z^k z̄^n = δ_{kn} ∫_{B(0,ρ)} h(|z|) |z|^{2n}` (real radial weight). -/
lemma ball_mono_pair (ρ : ℝ) (h : ℝ → ℝ) (k n : ℕ) :
    ∫ z in ball (0 : ℂ) ρ, (h ‖z‖ : ℂ) * z ^ k * conj z ^ n
      = if k = n then ((∫ z in ball (0 : ℂ) ρ, h ‖z‖ * ‖z‖ ^ (2 * n) : ℝ) : ℂ) else 0 := by
  split_ifs with hkn
  · subst hkn
    rw [← integral_complex_ofReal]
    congr 1
    funext z
    rw [mul_assoc, mono_conj_self]
    push_cast; ring
  · exact ball_orth ρ (fun y => (h y : ℂ)) hkn

/-- Finite orthogonal expansion: `∫_{B(a,ρ)} |Σ b_n (z-a)^n|² = Σ |b_n|² π ρ^{2n+2}/(n+1)`. -/
lemma ball_poly_normsq (a : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (s : Finset ℕ) (b : ℕ → ℂ) :
    ∫ z in ball a ρ, ‖∑ n ∈ s, b n * (z - a) ^ n‖ ^ 2
      = ∑ n ∈ s, ‖b n‖ ^ 2 * (π * ρ ^ (2 * n + 2) / (n + 1)) := by
  rw [setIntegral_ball_translate]
  simp only [add_sub_cancel_right]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e : ∀ z : ℂ, (((‖∑ n ∈ s, b n * z ^ n‖ ^ 2 : ℝ)) : ℂ)
      = ∑ k ∈ s, ∑ n ∈ s, conj (b k) * b n * ((1 : ℂ) * z ^ n * conj z ^ k) := by
    intro z
    rw [ofReal_normsq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow]; push_cast; ring
  simp_rw [e]
  have hint : ∀ k n : ℕ, IntegrableOn (fun z : ℂ => conj (b k) * b n * ((1 : ℂ) * z ^ n * conj z ^ k))
      (ball (0 : ℂ) ρ) := fun k n => integrableOn_ball_of_continuous (by fun_prop) 0 ρ
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun n _ => hint k n))]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ (fun n _ => hint k n)]
  simp_rw [integral_const_mul]
  have hpair := fun n => ball_mono_pair ρ (fun _ => (1 : ℝ)) n k
  simp only [Complex.ofReal_one] at hpair
  simp_rw [hpair]
  rw [Finset.sum_eq_single k]
  · simp only [if_true, one_mul]
    rw [ball_moment ρ hρ k, ← ofReal_normsq]
    push_cast; ring
  · intro n _ hnk; simp [hnk]
  · intro hk'; exact absurd hk hk'

end

end LbbReliab
