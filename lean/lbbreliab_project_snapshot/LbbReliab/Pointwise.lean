import Mathlib

/-!
# Pointwise inequalities: steps (1) and (4)

`qform κ₀ w z = κ₀|z|² - Re(w z²)` and its dual
`qdual κ₀ w x = (κ₀|x|² + Re(w x²)) / (κ₀² - |w|²)`.
With `w = w_T` this is the passive form, with `w = 0` the active form
(`qdual κ₀ 0 x = |x|²/κ₀`).
-/

open Complex ComplexConjugate

namespace LbbReliab

noncomputable section

/-- The quadratic form `q(z) = κ₀|z|² - Re(w z²)`. -/
def qform (κ0 : ℝ) (w z : ℂ) : ℝ := κ0 * ‖z‖ ^ 2 - (w * z ^ 2).re

/-- The dual form `q*(x) = (κ₀|x|² + Re(w x²)) / (κ₀² - |w|²)`. -/
def qdual (κ0 : ℝ) (w x : ℂ) : ℝ := (κ0 * ‖x‖ ^ 2 + (w * x ^ 2).re) / (κ0 ^ 2 - ‖w‖ ^ 2)

lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma qform_zero (κ0 : ℝ) (z : ℂ) : qform κ0 0 z = κ0 * ‖z‖ ^ 2 := by simp [qform]

lemma qdual_zero {κ0 : ℝ} (hκ : κ0 ≠ 0) (x : ℂ) : qdual κ0 0 x = ‖x‖ ^ 2 / κ0 := by
  simp only [qdual, zero_mul, zero_re, add_zero, norm_zero]
  field_simp
  ring

lemma re_mul_sq_le (w y : ℂ) : (w * y ^ 2).re ≤ ‖w‖ * ‖y‖ ^ 2 := by
  calc (w * y ^ 2).re ≤ ‖w * y ^ 2‖ := Complex.re_le_norm _
    _ = ‖w‖ * ‖y‖ ^ 2 := by rw [norm_mul, norm_pow]

lemma neg_le_re_mul_sq (w y : ℂ) : -(‖w‖ * ‖y‖ ^ 2) ≤ (w * y ^ 2).re := by
  have h := Complex.abs_re_le_norm (w * y ^ 2)
  rw [norm_mul, norm_pow] at h
  exact (abs_le.mp h).1

/-- Positivity (1b): `q(z) ≥ (κ₀ - |w|) |z|²`. -/
lemma qform_ge (κ0 : ℝ) (w z : ℂ) : (κ0 - ‖w‖) * ‖z‖ ^ 2 ≤ qform κ0 w z := by
  unfold qform
  nlinarith [re_mul_sq_le w z]

lemma qform_nonneg {κ0 : ℝ} {w : ℂ} (h : ‖w‖ ≤ κ0) (z : ℂ) : 0 ≤ qform κ0 w z :=
  le_trans (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)) (qform_ge κ0 w z)

lemma den_pos {κ0 : ℝ} {w : ℂ} (h : ‖w‖ < κ0) : 0 < κ0 ^ 2 - ‖w‖ ^ 2 := by
  nlinarith [norm_nonneg w]

lemma qdual_nonneg {κ0 : ℝ} {w : ℂ} (h : ‖w‖ < κ0) (x : ℂ) : 0 ≤ qdual κ0 w x := by
  unfold qdual
  apply div_nonneg _ (den_pos h).le
  nlinarith [neg_le_re_mul_sq w x, mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg ‖x‖)]

/-- The algebraic identity behind the duality:
`q(z) + q*(x) - 2 Re(z x̄) = q*(κ₀ z - conj(w z) - x)`. -/
lemma fy_identity (κ0 : ℝ) (w z x : ℂ) (hD : κ0 ^ 2 - ‖w‖ ^ 2 ≠ 0) :
    qform κ0 w z + qdual κ0 w x - 2 * (z * conj x).re
      = qdual κ0 w ((κ0 : ℂ) * z - conj (w * z) - x) := by
  unfold qform qdual
  have key : (κ0 * ‖z‖ ^ 2 - (w * z ^ 2).re) * (κ0 ^ 2 - ‖w‖ ^ 2)
        + (κ0 * ‖x‖ ^ 2 + (w * x ^ 2).re) - 2 * (z * conj x).re * (κ0 ^ 2 - ‖w‖ ^ 2)
      = κ0 * ‖(κ0 : ℂ) * z - conj (w * z) - x‖ ^ 2
        + (w * ((κ0 : ℂ) * z - conj (w * z) - x) ^ 2).re := by
    simp only [nsq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, pow_two]
    ring
  rw [← key]
  field_simp

/-- Pointwise Fenchel–Young inequality (1): `2 Re(z x̄) ≤ q(z) + q*(x)`. -/
lemma fenchel_young {κ0 : ℝ} {w : ℂ} (h : ‖w‖ < κ0) (z x : ℂ) :
    2 * (z * conj x).re ≤ qform κ0 w z + qdual κ0 w x := by
  have := fy_identity κ0 w z x (den_pos h).ne'
  have := qdual_nonneg h ((κ0 : ℂ) * z - conj (w * z) - x)
  linarith

lemma qform_smul (κ0 : ℝ) (w z : ℂ) (t : ℝ) : qform κ0 w ((t : ℂ) * z) = t ^ 2 * qform κ0 w z := by
  simp only [qform, nsq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_two]
  ring

lemma re_smul_conj (z x : ℂ) (t : ℝ) : ((t : ℂ) * z * conj x).re = t * (z * conj x).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- From `2 t X ≤ t² A + B` for all real `t` follows `X² ≤ A B` (discriminant). -/
lemma sq_le_of_quadratic {X A B : ℝ} (h : ∀ t : ℝ, 2 * t * X ≤ t ^ 2 * A + B) : X ^ 2 ≤ A * B := by
  have hd := discrim_le_zero (a := A) (b := -2 * X) (c := B) (fun t => by nlinarith [h t])
  unfold discrim at hd
  nlinarith

/-- 2×2 duality (1): `(Re(z x̄))² ≤ q(z) q*(x)`. -/
lemma pointwise_duality {κ0 : ℝ} {w : ℂ} (h : ‖w‖ < κ0) (z x : ℂ) :
    ((z * conj x).re) ^ 2 ≤ qform κ0 w z * qdual κ0 w x := by
  apply sq_le_of_quadratic
  intro t
  have := fenchel_young h ((t : ℂ) * z) x
  rw [qform_smul, re_smul_conj] at this
  linarith

/-- Cell inequality (4), pointwise: with `t` any complex number (the Taylor value) and `η > 0`,
`Re(w z²) ≤ Re(w t²) + |w| (η |t|² + (1 + 1/η) |z - t|²)`. -/
lemma young_cell (w z t : ℂ) {η : ℝ} (hη : 0 < η) :
    (w * z ^ 2).re ≤ (w * t ^ 2).re + ‖w‖ * (η * ‖t‖ ^ 2 + (1 + 1 / η) * ‖z - t‖ ^ 2) := by
  set r := z - t with hr
  have hz : z = t + r := by rw [hr]; ring
  have h1 : (w * z ^ 2).re = (w * t ^ 2).re + (w * (2 * t * r + r ^ 2)).re := by
    rw [← Complex.add_re, hz]; ring_nf
  have h2 : (w * (2 * t * r + r ^ 2)).re ≤ ‖w‖ * (2 * ‖t‖ * ‖r‖ + ‖r‖ ^ 2) := by
    calc (w * (2 * t * r + r ^ 2)).re ≤ ‖w * (2 * t * r + r ^ 2)‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖2 * t * r + r ^ 2‖ := norm_mul _ _
      _ ≤ ‖w‖ * (2 * ‖t‖ * ‖r‖ + ‖r‖ ^ 2) := by
          gcongr
          calc ‖2 * t * r + r ^ 2‖ ≤ ‖2 * t * r‖ + ‖r ^ 2‖ := norm_add_le _ _
            _ = 2 * ‖t‖ * ‖r‖ + ‖r‖ ^ 2 := by
                rw [norm_mul, norm_mul, norm_pow]; norm_num
  have h3 : 2 * ‖t‖ * ‖r‖ + ‖r‖ ^ 2 ≤ η * ‖t‖ ^ 2 + (1 + 1 / η) * ‖r‖ ^ 2 := by
    have h0 : 0 ≤ (η * ‖t‖ - ‖r‖) ^ 2 / η := by positivity
    have e : (η * ‖t‖ - ‖r‖) ^ 2 / η = η * ‖t‖ ^ 2 - 2 * ‖t‖ * ‖r‖ + ‖r‖ ^ 2 / η := by
      field_simp; ring
    have e2 : (1 + 1 / η) * ‖r‖ ^ 2 = ‖r‖ ^ 2 + ‖r‖ ^ 2 / η := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg w)
  linarith

end

end LbbReliab
