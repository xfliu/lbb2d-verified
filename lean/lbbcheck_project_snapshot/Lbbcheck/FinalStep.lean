import Mathlib
import Lbbcheck.Crit

/-!
# Soundness of the final matrix decision (M7) of the 2D certificate

Everything here is over `ℝ` and is checked by the Lean kernel (no evaluation).
Notation: `F, V` exact factor / congruence matrices, `Qm, Qr` midpoint / radius of the enclosure of
the matrix of `Q_R`, `Rm, Rr` midpoint / radius of the enclosure of the Gram form `R_up`,
`Rup := F Fᵀ + δ I`.
-/

open Matrix Finset

namespace Lbb

variable {n : ℕ}

lemma dot_mulVec_eq (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, u i * A i j * v j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma dot_self_eq (u : Fin n → ℝ) : u ⬝ᵥ u = ∑ i, u i ^ 2 := by
  simp only [dotProduct, sq]

lemma amgm {x y t : ℝ} (ht : 0 < t) : |x| * |y| ≤ (t * x ^ 2 + y ^ 2 / t) / 2 := by
  have h0 : 0 ≤ (t * |x| - |y|) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (t * |x| - |y|) ^ 2 / t = t * x ^ 2 + y ^ 2 / t - 2 * (|x| * |y|) := by
    rw [← sq_abs x, ← sq_abs y]; field_simp; ring
  linarith

/-- Schur-type bound of a bilinear form by row and column sums. -/
lemma bilin_le (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) {q t : ℝ} (ht : 0 < t)
    (hrow : ∀ i, ∑ j, |A i j| ≤ q) (hcol : ∀ j, ∑ i, |A i j| ≤ q) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ q / 2 * (t * (u ⬝ᵥ u) + (v ⬝ᵥ v) / t) := by
  rw [dot_mulVec_eq, dot_self_eq, dot_self_eq]
  have h1 : |∑ i, ∑ j, u i * A i j * v j| ≤ ∑ i, ∑ j, |A i j| * (|u i| * |v j|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [abs_mul, abs_mul]; ring
  have h2 : ∑ i, ∑ j, |A i j| * (|u i| * |v j|) ≤
      ∑ i, ∑ j, (t / 2 * (|A i j| * u i ^ 2) + 1 / (2 * t) * (|A i j| * v j ^ 2)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (amgm (x := u i) (y := v j) ht) (abs_nonneg (A i j))
    have e : |A i j| * ((t * u i ^ 2 + v j ^ 2 / t) / 2) =
        t / 2 * (|A i j| * u i ^ 2) + 1 / (2 * t) * (|A i j| * v j ^ 2) := by
      field_simp
    linarith
  have h3 : ∑ i, ∑ j, (t / 2 * (|A i j| * u i ^ 2) + 1 / (2 * t) * (|A i j| * v j ^ 2)) =
      t / 2 * ∑ i, (∑ j, |A i j|) * u i ^ 2 + 1 / (2 * t) * ∑ j, (∑ i, |A i j|) * v j ^ 2 := by
    simp only [sum_add_distrib, ← mul_sum, sum_mul]
    rw [sum_comm (f := fun i j => |A i j| * v j ^ 2)]
  have h4 : ∑ i, (∑ j, |A i j|) * u i ^ 2 ≤ q * ∑ i, u i ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have h5 : ∑ j, (∑ i, |A i j|) * v j ^ 2 ≤ q * ∑ j, v j ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  have ht2 : 0 ≤ t / 2 := by positivity
  have ht3 : 0 ≤ 1 / (2 * t) := by positivity
  have e : q / 2 * (t * ∑ i, u i ^ 2 + (∑ i, v i ^ 2) / t) =
      t / 2 * (q * ∑ i, u i ^ 2) + 1 / (2 * t) * (q * ∑ j, v j ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ _ := h1.trans (h2.trans h3.le)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h4 ht2) (mul_le_mul_of_nonneg_left h5 ht3)

/-- Gershgorin quantity: diagonal plus half of the off-diagonal absolute row and column sums. -/
noncomputable def gu (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  A i i + 1 / 2 * ∑ j, (if j = i then 0 else |A i j| + |A j i|)

lemma quad_le_gu (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ (A *ᵥ z) ≤ ∑ i, z i ^ 2 * gu A i := by
  rw [dot_mulVec_eq]
  have hsplit : ∀ i, ∑ j, z i * A i j * z j =
      A i i * z i ^ 2 + ∑ j, (if j = i then 0 else z i * A i j * z j) := by
    intro i
    have : ∀ j, z i * A i j * z j =
        (if j = i then z i * A i j * z j else 0) + (if j = i then 0 else z i * A i j * z j) := by
      intro j; split_ifs <;> simp
    rw [sum_congr rfl (fun j _ => this j), sum_add_distrib, sum_ite_eq' univ i]
    simp only [mem_univ, ite_true]; ring
  have hoff : ∀ i j, (if j = i then (0:ℝ) else z i * A i j * z j) ≤
      (if j = i then 0 else 1 / 2 * (|A i j| * z i ^ 2)) + (if j = i then 0 else 1 / 2 * (|A i j| * z j ^ 2)) := by
    intro i j
    split_ifs
    · simp
    · have h1 := amgm (x := z i) (y := z j) one_pos
      have h2 : z i * A i j * z j ≤ |A i j| * (|z i| * |z j|) := by
        calc z i * A i j * z j ≤ |z i * A i j * z j| := le_abs_self _
          _ = |A i j| * (|z i| * |z j|) := by rw [abs_mul, abs_mul]; ring
      have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (A i j))
      have e : |A i j| * ((1 * z i ^ 2 + z j ^ 2 / 1) / 2) =
          1 / 2 * (|A i j| * z i ^ 2) + 1 / 2 * (|A i j| * z j ^ 2) := by ring
      linarith
  calc ∑ i, ∑ j, z i * A i j * z j
      = ∑ i, (A i i * z i ^ 2 + ∑ j, (if j = i then 0 else z i * A i j * z j)) :=
        sum_congr rfl fun i _ => hsplit i
    _ ≤ ∑ i, (A i i * z i ^ 2 + (∑ j, (if j = i then 0 else 1 / 2 * (|A i j| * z i ^ 2)) +
          ∑ j, (if j = i then 0 else 1 / 2 * (|A i j| * z j ^ 2)))) := by
        refine sum_le_sum fun i _ => add_le_add (le_refl _) ?_
        rw [← sum_add_distrib]; exact sum_le_sum fun j _ => hoff i j
    _ = ∑ i, (A i i * z i ^ 2 + ∑ j, (if j = i then 0 else 1 / 2 * (|A i j| * z i ^ 2))) +
          ∑ i, ∑ j, (if j = i then 0 else 1 / 2 * (|A i j| * z j ^ 2)) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ i, (A i i * z i ^ 2 + ∑ j, (if j = i then 0 else 1 / 2 * (|A i j| * z i ^ 2))) +
          ∑ i, ∑ j, (if j = i then 0 else 1 / 2 * (|A j i| * z i ^ 2)) := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : j = i
        · subst h; simp
        · simp only [h, Ne.symm h, ite_false]
    _ = ∑ i, z i ^ 2 * gu A i := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [gu, mul_add, mul_sum]
        rw [add_assoc, ← sum_add_distrib]
        congr 1
        · ring
        · refine sum_congr rfl fun j _ => ?_
          split_ifs <;> ring

lemma quad_congr (M V : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (V *ᵥ z) ⬝ᵥ (M *ᵥ (V *ᵥ z)) = z ⬝ᵥ ((Vᵀ * M * V) *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]

/-- **Gershgorin after congruence** (last part of (M7)): if `G = VᵀV` and `Y = Vᵀ M V`
satisfy, row by row, `den_i := -gu(-G)_i > 0` and `gu(Y)_i ≤ λ den_i` with `λ ≥ 0`, then
`bᵀ M b ≤ λ |b|²` for every `b` (in particular `V` is invertible). -/
theorem gersh_congr (M V : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hden : ∀ i, 0 < -gu (-(Vᵀ * V)) i) (hnum : ∀ i, gu (Vᵀ * M * V) i ≤ lam * -gu (-(Vᵀ * V)) i) :
    ∀ b, b ⬝ᵥ (M *ᵥ b) ≤ lam * (b ⬝ᵥ b) := by
  have hG : ∀ z, ∑ i, z i ^ 2 * -gu (-(Vᵀ * V)) i ≤ (V *ᵥ z) ⬝ᵥ (V *ᵥ z) := by
    intro z
    have h := quad_le_gu (-(Vᵀ * V)) z
    have e1 : z ⬝ᵥ ((-(Vᵀ * V)) *ᵥ z) = -((V *ᵥ z) ⬝ᵥ (V *ᵥ z)) := by
      have := quad_congr (1 : Matrix (Fin n) (Fin n) ℝ) V z
      rw [one_mulVec, Matrix.mul_one] at this
      rw [neg_mulVec, dotProduct_neg, this]
    have e2 : ∑ i, z i ^ 2 * -gu (-(Vᵀ * V)) i = -∑ i, z i ^ 2 * gu (-(Vᵀ * V)) i := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e2]; linarith
  have hinj : Function.Injective V.mulVec := by
    intro x y hxy
    have hz : V *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h0 := hG (x - y)
    rw [hz, dotProduct_zero] at h0
    have hterm : ∀ i ∈ univ, 0 ≤ (x - y) i ^ 2 * -gu (-(Vᵀ * V)) i :=
      fun i _ => mul_nonneg (sq_nonneg _) (hden i).le
    have hall := (sum_eq_zero_iff_of_nonneg hterm).mp (le_antisymm h0 (sum_nonneg hterm))
    funext i
    have := hall i (mem_univ i)
    rcases mul_eq_zero.mp this with h | h
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      simpa [sub_eq_zero] using this
    · exact absurd h (ne_of_gt (hden i))
  have hunit : IsUnit V := mulVec_injective_iff_isUnit.mp hinj
  intro b
  obtain ⟨z, rfl⟩ : ∃ z, V *ᵥ z = b := (mulVec_surjective_iff_isUnit.mpr hunit) b
  rw [quad_congr]
  calc z ⬝ᵥ ((Vᵀ * M * V) *ᵥ z) ≤ ∑ i, z i ^ 2 * gu (Vᵀ * M * V) i := quad_le_gu _ z
    _ ≤ ∑ i, z i ^ 2 * (lam * -gu (-(Vᵀ * V)) i) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnum i) (sq_nonneg _)
    _ = lam * ∑ i, z i ^ 2 * -gu (-(Vᵀ * V)) i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ lam * ((V *ᵥ z) ⬝ᵥ (V *ᵥ z)) := mul_le_mul_of_nonneg_left (hG z) hlam

/-- `|F b|² ≤ (Σ F_ij²) |b|²` (Cauchy–Schwarz, row by row). -/
lemma norm_mulVec_le (F : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (F *ᵥ b) ⬝ᵥ (F *ᵥ b) ≤ (∑ i, ∑ j, F i j ^ 2) * (b ⬝ᵥ b) := by
  rw [dot_self_eq, dot_self_eq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have := sum_mul_sq_le_sq_mul_sq univ (fun j => F i j) b
  simpa [mulVec, dotProduct] using this

/-- `|xᵀ E x| ≤ δ |x|²` when `Σ E_ij² ≤ δ²`, `δ ≥ 0` (Frobenius bound). -/
lemma quad_frob (E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∑ i, ∑ j, E i j ^ 2 ≤ δ ^ 2) : |x ⬝ᵥ (E *ᵥ x)| ≤ δ * (x ⬝ᵥ x) := by
  rw [dot_mulVec_eq, dot_self_eq]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ) (fun p : Fin n × Fin n => E p.1 p.2)
    (fun p => x p.1 * x p.2)
  rw [sum_product, sum_product, sum_product] at hcs
  have e1 : ∑ i, ∑ j, x i * E i j * x j = ∑ i, ∑ j, E i j * (x i * x j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, (x i * x j) ^ 2 = (∑ i, x i ^ 2) ^ 2 := by
    rw [sq (∑ i, x i ^ 2), sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only at hcs
  rw [e2] at hcs
  rw [e1]
  have hX : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have : (∑ i, ∑ j, E i j * (x i * x j)) ^ 2 ≤ (δ * ∑ i, x i ^ 2) ^ 2 := by
    rw [mul_pow]; exact hcs.trans (mul_le_mul_of_nonneg_right hE (sq_nonneg _))
  exact abs_le_of_sq_le_sq' this (mul_nonneg hδ hX) |> fun h => abs_le.mpr h

/-- **Final step (M7), sufficient form.**  Hypotheses are exactly the inequalities that the
integer checker verifies on the exported data.  Conclusions: `Rup := F Fᵀ + δ I` is positive definite,
it dominates every Gram form in the enclosure `(Rm, Rr)` in the Loewner order, and the criterion
`Crit Rup MQ eps` holds for every matrix `MQ` in the enclosure `(Qm, Qr)` of the matrix of `Q_R`. -/
theorem final_step (F V Qm Qr Rm Rr : Matrix (Fin n) (Fin n) ℝ) (δ lam t qQ qE f2 eps : ℝ)
    (hδ : 0 < δ) (ht : 0 < t) (hlam : 0 ≤ lam) (hqQ : 0 ≤ qQ) (hqE : 0 ≤ qE)
    (hR : ∑ i, ∑ j, (|Rm i j - (F * Fᵀ) i j| + Rr i j) ^ 2 ≤ δ ^ 2)
    (hden : ∀ i, 0 < -gu (-(Vᵀ * V)) i)
    (hnum : ∀ i, gu (Vᵀ * (Fᵀ * Qm * F) * V) i ≤ lam * -gu (-(Vᵀ * V)) i)
    (hQrow : ∀ i, ∑ j, |Qm i j| ≤ qQ) (hQcol : ∀ j, ∑ i, |Qm i j| ≤ qQ)
    (hErow : ∀ i, ∑ j, Qr i j ≤ qE) (hEcol : ∀ j, ∑ i, Qr i j ≤ qE)
    (hf2 : ∑ i, ∑ j, F i j ^ 2 ≤ f2)
    (hA : lam + δ * qQ * f2 / t + 2 * qE * f2 ≤ 1 - eps)
    (hB : qQ * t + δ * qQ + 2 * qE * δ ≤ 1 - eps) :
    (F * Fᵀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
    (∀ R : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |R i j - Rm i j| ≤ Rr i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ ((F * Fᵀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x)) ∧
    (∀ MQ : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |MQ i j - Qm i j| ≤ Qr i j) →
        Crit (F * Fᵀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) MQ eps) := by
  have hquad : ∀ a, a ⬝ᵥ ((F * Fᵀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ a) =
      (Fᵀ *ᵥ a) ⬝ᵥ (Fᵀ *ᵥ a) + δ * (a ⬝ᵥ a) := by
    intro a
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hRupv : ∀ a, (F * Fᵀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ a = F *ᵥ (Fᵀ *ᵥ a) + δ • a := by
    intro a; rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec]
  have hnn : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ u := fun u => by rw [dot_self_eq]; positivity
  refine ⟨?_, ?_, ?_⟩
  · -- positive definite
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
        transpose_transpose, transpose_smul, transpose_one]
    · intro x hx
      rw [star_trivial, hquad]
      have hxx : 0 < x ⬝ᵥ x := by
        rw [dot_self_eq]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        have hi' : 0 < x i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
        exact lt_of_lt_of_le hi' (single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i))
      exact add_pos_of_nonneg_of_pos (hnn _) (mul_pos hδ hxx)
  · -- Loewner bound
    intro R hRenc x
    have hE : ∑ i, ∑ j, (R - F * Fᵀ) i j ^ 2 ≤ δ ^ 2 := by
      refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) hR
      have h1 : |(R - F * Fᵀ) i j| ≤ |Rm i j - (F * Fᵀ) i j| + Rr i j := by
        rw [Matrix.sub_apply]
        calc |R i j - (F * Fᵀ) i j| = |(R i j - Rm i j) + (Rm i j - (F * Fᵀ) i j)| := by ring_nf
          _ ≤ |R i j - Rm i j| + |Rm i j - (F * Fᵀ) i j| := abs_add_le _ _
          _ ≤ _ := by linarith [hRenc i j]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2 := quad_frob (R - F * Fᵀ) x hδ.le hE
    have e : x ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ ((F * Fᵀ) *ᵥ x) + x ⬝ᵥ ((R - F * Fᵀ) *ᵥ x) := by
      rw [sub_mulVec, dotProduct_sub]; ring
    have e2 : x ⬝ᵥ ((F * Fᵀ + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) =
        x ⬝ᵥ ((F * Fᵀ) *ᵥ x) + δ * (x ⬝ᵥ x) := by
      rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [e, e2]; linarith [le_abs_self (x ⬝ᵥ ((R - F * Fᵀ) *ᵥ x))]
  · -- the criterion
    intro MQ hQenc a
    rw [hquad a, hRupv a]
    set b := Fᵀ *ᵥ a
    set w := F *ᵥ b
    have hsplit : ∀ y, y ⬝ᵥ (MQ *ᵥ y) = y ⬝ᵥ (Qm *ᵥ y) + y ⬝ᵥ ((MQ - Qm) *ᵥ y) := by
      intro y; rw [sub_mulVec, dotProduct_sub]; ring
    have hErow' : ∀ i, ∑ j, |(MQ - Qm) i j| ≤ qE := fun i =>
      le_trans (sum_le_sum fun j _ => by rw [Matrix.sub_apply]; exact hQenc i j) (hErow i)
    have hEcol' : ∀ j, ∑ i, |(MQ - Qm) i j| ≤ qE := fun j =>
      le_trans (sum_le_sum fun i _ => by rw [Matrix.sub_apply]; exact hQenc i j) (hEcol j)
    have hE := bilin_le (MQ - Qm) (w + δ • a) (w + δ • a) one_pos hErow' hEcol'
    have hww : w ⬝ᵥ w ≤ f2 * (b ⬝ᵥ b) :=
      (norm_mulVec_le F b).trans (mul_le_mul_of_nonneg_right hf2 (hnn b))
    have hyy : (w + δ • a) ⬝ᵥ (w + δ • a) ≤ 2 * (w ⬝ᵥ w) + 2 * δ ^ 2 * (a ⬝ᵥ a) := by
      have h0 := hnn (w - δ • a)
      simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, dotProduct_comm w a] at h0 ⊢
      nlinarith
    have hM : b ⬝ᵥ ((Fᵀ * Qm * F) *ᵥ b) ≤ lam * (b ⬝ᵥ b) := gersh_congr _ V lam hlam hden hnum b
    have hMw : w ⬝ᵥ (Qm *ᵥ w) = b ⬝ᵥ ((Fᵀ * Qm * F) *ᵥ b) := quad_congr Qm F b
    have ht' : 0 < 1 / t := one_div_pos.mpr ht
    have hc1 := bilin_le Qm a w ht hQrow hQcol
    have hc2 := bilin_le Qm w a ht' hQrow hQcol
    have hc3 := bilin_le Qm a a one_pos hQrow hQcol
    have hexp : (w + δ • a) ⬝ᵥ (Qm *ᵥ (w + δ • a)) = w ⬝ᵥ (Qm *ᵥ w) + δ * (a ⬝ᵥ (Qm *ᵥ w)) +
        δ * (w ⬝ᵥ (Qm *ᵥ a)) + δ ^ 2 * (a ⬝ᵥ (Qm *ᵥ a)) := by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]; ring
    rw [hsplit, hexp, hMw]
    set B2 := b ⬝ᵥ b
    set A2 := a ⬝ᵥ a
    set W2 := w ⬝ᵥ w
    set Y2 := (w + δ • a) ⬝ᵥ (w + δ • a)
    have hB2 := hnn b; have hA2 := hnn a
    have k1 : δ * (a ⬝ᵥ (Qm *ᵥ w)) ≤ δ * (qQ / 2 * (t * A2 + W2 / t)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc1) hδ.le
    have k2 : δ * (w ⬝ᵥ (Qm *ᵥ a)) ≤ δ * (qQ / 2 * (1 / t * W2 + A2 / (1 / t))) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc2) hδ.le
    have k3 : δ ^ 2 * (a ⬝ᵥ (Qm *ᵥ a)) ≤ δ ^ 2 * (qQ / 2 * (1 * A2 + A2 / 1)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc3) (sq_nonneg δ)
    have k4 : (w + δ • a) ⬝ᵥ ((MQ - Qm) *ᵥ (w + δ • a)) ≤ qE / 2 * (1 * Y2 + Y2 / 1) :=
      (le_abs_self _).trans hE
    have k5 : qE * Y2 ≤ qE * (2 * W2 + 2 * δ ^ 2 * A2) := mul_le_mul_of_nonneg_left hyy hqE
    have k6 : δ * qQ / t * W2 ≤ δ * qQ / t * (f2 * B2) :=
      mul_le_mul_of_nonneg_left hww (by positivity)
    have k7 : qE * W2 ≤ qE * (f2 * B2) := mul_le_mul_of_nonneg_left hww hqE
    have k8 := mul_le_mul_of_nonneg_right hA hB2
    have k9 := mul_le_mul_of_nonneg_right hB (mul_nonneg hδ.le hA2)
    have e1 : δ * (qQ / 2 * (t * A2 + W2 / t)) + δ * (qQ / 2 * (1 / t * W2 + A2 / (1 / t))) =
        δ * qQ * t * A2 + δ * qQ / t * W2 := by field_simp; ring
    have e2 : δ ^ 2 * (qQ / 2 * (1 * A2 + A2 / 1)) = δ * qQ * (δ * A2) := by ring
    have e3 : qE / 2 * (1 * Y2 + Y2 / 1) = qE * Y2 := by ring
    have e4 : δ * qQ / t * (f2 * B2) = δ * qQ * f2 / t * B2 := by ring
    linarith [k1, k2, k3, k4, k5, k6, k7, k8, k9, e1, e2, e3, e4, hM]

end Lbb
