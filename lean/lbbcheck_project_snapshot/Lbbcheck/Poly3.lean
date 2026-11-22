import Mathlib
import Poly3Exec

/-!
# Level C: exact polynomial trial pairs in 3D

A polynomial in `x₀, x₁, x₂` with rational coefficients is stored as a list of terms
`(a, b, c, q)` ↦ `q x₀^a x₁^b x₂^c`.  `toMv` gives its meaning in `MvPolynomial (Fin 3) ℚ`,
`ev` its value as a real function.  Proved here (kernel-checked, generic):
* `pderiv_toMv`: partial derivatives of `toMv p` are `toMv (dP i p)`;
* `toMv_norm`, `toMv_mulP`: normalisation and products;
* `integral_ev`: `∫_{box} ev p = boxI p` (exact integration over a box, via Fubini and `integral_pow`).
-/

open MeasureTheory MvPolynomial Finset

namespace Poly3


noncomputable def mono (t : Term) : MvPolynomial (Fin 3) ℚ :=
  C t.2.2.2 * X 0 ^ t.1 * X 1 ^ t.2.1 * X 2 ^ t.2.2.1

noncomputable def toMv : P → MvPolynomial (Fin 3) ℚ
  | [] => 0
  | t :: l => mono t + toMv l

@[simp] lemma toMv_nil : toMv [] = 0 := rfl
@[simp] lemma toMv_cons (t : Term) (l : P) : toMv (t :: l) = mono t + toMv l := rfl

lemma toMv_append (p q : P) : toMv (p ++ q) = toMv p + toMv q := by
  induction p with
  | nil => simp
  | cons t l ih => simp [ih, add_assoc]


lemma toMv_negP (p : P) : toMv (negP p) = -toMv p := by
  induction p with
  | nil => simp [negP]
  | cons t l ih =>
    simp only [negP, List.map_cons, toMv_cons] at ih ⊢
    rw [ih, neg_add]; congr 1; simp [mono, negT]

/-! ## derivatives -/



lemma pderiv_X_pow_self (i : Fin 3) (n : ℕ) :
    pderiv i (X i ^ n : MvPolynomial (Fin 3) ℚ) = (n : MvPolynomial (Fin 3) ℚ) * X i ^ (n - 1) := by
  rw [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul]

lemma pderiv_X_pow_ne {i j : Fin 3} (h : i ≠ j) (n : ℕ) :
    pderiv i (X j ^ n : MvPolynomial (Fin 3) ℚ) = 0 := by
  rw [Derivation.leibniz_pow, pderiv_X_of_ne (Ne.symm h), smul_zero, smul_zero]

lemma pderiv_mono (i : Fin 3) (t : Term) : pderiv i (mono t) = mono (dT i t) := by
  obtain ⟨a, b, c, q⟩ := t
  fin_cases i <;>
  · simp only [mono, dT, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
      pderiv_X_pow_self, pderiv_X_pow_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_pow_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_pow_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_pow_ne (by decide : (1 : Fin 3) ≠ 2), pderiv_X_pow_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_pow_ne (by decide : (2 : Fin 3) ≠ 1), map_mul, map_natCast, Fin.reduceFinMk, Fin.isValue]
    ring

lemma pderiv_toMv (i : Fin 3) (p : P) : pderiv i (toMv p) = toMv (dP i p) := by
  induction p with
  | nil => simp [dP]
  | cons t l ih => simp only [toMv_cons, map_add, ih, pderiv_mono, dP, List.map_cons]

/-! ## normalisation (merge equal monomials, drop zeros) -/




lemma mono_add_of_key {s t : Term} (h : key s = key t) :
    mono s + mono t = mono (s.1, s.2.1, s.2.2.1, s.2.2.2 + t.2.2.2) := by
  obtain ⟨a, b, c, q⟩ := s; obtain ⟨a', b', c', q'⟩ := t
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [mono, map_add]; ring

lemma mono_zero {t : Term} (h : t.2.2.2 = 0) : mono t = 0 := by
  simp [mono, h]

lemma toMv_ins (t : Term) (l : P) : toMv (ins t l) = mono t + toMv l := by
  induction l with
  | nil =>
    simp only [ins]; split_ifs with h
    · simp [mono_zero h]
    · simp
  | cons s l ih =>
    simp only [ins]
    split_ifs with h1 h2
    · have e := mono_add_of_key h1
      rw [mono_zero (t := (s.1, s.2.1, s.2.2.1, s.2.2.2 + t.2.2.2)) h2] at e
      simp only [toMv_cons]; linear_combination -e
    · simp only [toMv_cons]; rw [← mono_add_of_key h1]; ring
    · simp only [toMv_cons, ih]; ring

lemma toMv_norm (p : P) : toMv (norm p) = toMv p := by
  induction p with
  | nil => rfl
  | cons t l ih => simp only [norm, List.foldr_cons] at ih ⊢; rw [toMv_ins, ih, toMv_cons]

lemma toMv_eq_zero_of_norm {p : P} (h : norm p = []) : toMv p = 0 := by
  rw [← toMv_norm, h, toMv_nil]

/-! ## products -/


lemma mono_mulT (s t : Term) : mono (mulT s t) = mono s * mono t := by
  simp only [mono, mulT, map_mul, pow_add]; ring

lemma toMv_map_mulT (s : Term) (q : P) : toMv (q.map (mulT s)) = mono s * toMv q := by
  induction q with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, toMv_cons, ih, mono_mulT]; ring

lemma toMv_mulP (p q : P) : toMv (mulP p q) = toMv p * toMv q := by
  induction p with
  | nil => simp [mulP]
  | cons s l ih =>
    simp only [mulP, List.flatMap_cons, toMv_append, toMv_map_mulT, toMv_cons] at ih ⊢
    rw [ih]; ring

/-! ## real evaluation and exact integration over a box -/

/-- the real polynomial function of `p`. -/
noncomputable def ev (p : P) (x : Fin 3 → ℝ) : ℝ := MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (toMv p)

lemma ev_cons (t : Term) (l : P) (x : Fin 3 → ℝ) :
    ev (t :: l) x = (t.2.2.2 : ℝ) * ∏ i : Fin 3, x i ^ (![t.1, t.2.1, t.2.2.1] i) + ev l x := by
  simp [ev, mono, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, Fin.prod_univ_three]
  ring

lemma ev_nil (x : Fin 3 → ℝ) : ev [] x = 0 := by simp [ev]

lemma ev_mulP (p q : P) (x : Fin 3 → ℝ) : ev (mulP p q) x = ev p x * ev q x := by
  simp [ev, toMv_mulP, eval₂_mul]

lemma ev_append (p q : P) (x : Fin 3 → ℝ) : ev (p ++ q) x = ev p x + ev q x := by
  simp [ev, toMv_append, eval₂_add]

lemma continuous_ev (p : P) : Continuous (ev p) := by
  induction p with
  | nil =>
    have e : ev [] = fun _ => (0 : ℝ) := funext ev_nil
    rw [e]; exact continuous_const
  | cons t l ih =>
    have e : ev (t :: l) = fun x => (t.2.2.2 : ℝ) * ∏ i : Fin 3, x i ^ (![t.1, t.2.1, t.2.2.1] i) + ev l x :=
      funext fun x => ev_cons t l x
    rw [e]; fun_prop



/-- the box as a subset of `Fin 3 → ℝ`. -/
def box (lo hi : Fin 3 → ℚ) : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i => Set.Icc (lo i : ℝ) (hi i)

lemma integral_mono_box (lo hi : Fin 3 → ℚ) (hle : ∀ i, lo i ≤ hi i) (e : Fin 3 → ℕ) :
    ∫ x in box lo hi, ∏ i : Fin 3, x i ^ e i =
      ∏ i : Fin 3, (((hi i : ℝ) ^ (e i + 1) - (lo i : ℝ) ^ (e i + 1)) / (e i + 1)) := by
  rw [box, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => t ^ e i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by exact_mod_cast hle i),
    integral_pow]

lemma integral_ev (lo hi : Fin 3 → ℚ) (hle : ∀ i, lo i ≤ hi i) (p : P) :
    ∫ x in box lo hi, ev p x = (boxI lo hi p : ℝ) := by
  have hK : IsCompact (box lo hi) := isCompact_univ_pi fun i => isCompact_Icc
  induction p with
  | nil => simp [ev_nil, boxI]
  | cons t l ih =>
    have e : (fun x => ev (t :: l) x) =
        fun x => (t.2.2.2 : ℝ) * ∏ i : Fin 3, x i ^ (![t.1, t.2.1, t.2.2.1] i) + ev l x :=
      funext fun x => ev_cons t l x
    have hc1 : Continuous fun x : Fin 3 → ℝ => (t.2.2.2 : ℝ) * ∏ i : Fin 3, x i ^ (![t.1, t.2.1, t.2.2.1] i) := by
      fun_prop
    rw [e, integral_add (hc1.continuousOn.integrableOn_compact hK) ((continuous_ev l).continuousOn.integrableOn_compact hK),
      integral_const_mul, integral_mono_box lo hi hle, ih]
    simp only [boxI, mom, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring

/-! ## product integrals with bounded recursion depth (for kernel evaluation) -/

lemma boxI_append (lo hi : Fin 3 → ℚ) (p q : P) : boxI lo hi (p ++ q) = boxI lo hi p + boxI lo hi q := by
  induction p with
  | nil => simp [boxI]
  | cons t l ih => simp only [List.cons_append, boxI, ih]; ring


lemma boxMul_eq (lo hi : Fin 3 → ℚ) (p q : P) : boxMul lo hi p q = boxI lo hi (mulP p q) := by
  induction p with
  | nil => simp [boxMul, mulP, boxI]
  | cons s l ih =>
    simp only [boxMul, mulP, List.map_cons, List.sum_cons, List.flatMap_cons, boxI_append] at ih ⊢
    rw [ih]

end Poly3
