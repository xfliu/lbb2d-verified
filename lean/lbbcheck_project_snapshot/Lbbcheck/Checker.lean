import Mathlib
import LbbExec
import Lbbcheck.FinalStep

/-!
# Soundness of the executable checker (proof by reflection)

`check_sound : check c = true → …` is proved here and checked by the kernel.  Only the *evaluation*
of `check c` on concrete data (in `Lbbcheck/CertSqf64.lean`, by `native_decide`) relies on the compiler.
-/

open Matrix Finset LbbExec

namespace LbbCheck

/-! ## Semantics of the integer loops -/

lemma dotAux_eq (f g : ℕ → ℤ) (m : ℕ) : dotAux f g m = ∑ k ∈ range m, f k * g k := by
  induction m with
  | zero => simp [dotAux]
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    simp only [dotAux]
    split_ifs with h
    · simp [h]
    · rfl

lemma sumAux_eq (f : ℕ → ℤ) (m : ℕ) : sumAux f m = ∑ k ∈ range m, f k := by
  induction m with
  | zero => simp [sumAux]
  | succ m ih => rw [sum_range_succ, ← ih]; rfl

lemma sumAux_fin (f : ℕ → ℤ) (n : ℕ) : sumAux f n = ∑ k : Fin n, f k := by
  rw [sumAux_eq, Finset.sum_range]

lemma getElem!_ofFn' {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[(i : ℕ)]! = f i := by
  rw [getElem!_pos (Array.ofFn f) (i : ℕ) (by simp)]
  simp

lemma get_ofFn {n : ℕ} (r : Fin n → Array ℤ) (i : Fin n) (j : ℕ) : LbbExec.get (Array.ofFn r) i j = (r i)[j]! := by
  unfold LbbExec.get; rw [getElem!_ofFn']

lemma allBelow_true {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) (i : ℕ) (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

lemma iabs_eq (x : ℤ) : iabs x = |x| := Int.natCast_natAbs x

/-! ## Integer matrices of the arrays -/

/-- the `n × n` integer matrix stored in an array of rows (entries outside the array read as 0). -/
def toM (n : ℕ) (A : Mat) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => LbbExec.get A i j

lemma toM_apply (n : ℕ) (A : Mat) (i j : Fin n) : toM n A i j = LbbExec.get A i j := rfl

lemma dotRow_eq (a b : Array ℤ) (m : ℕ) (acc : ℤ) :
    dotRow a b m acc = acc + ∑ k ∈ range m, a[k]! * b[k]! := by
  induction m generalizing acc with
  | zero => simp [dotRow]
  | succ m ih =>
    rw [sum_range_succ]
    simp only [dotRow]
    split_ifs with h1 h2
    · rw [ih, h1]; ring
    · rw [ih, h2]; ring
    · rw [ih]; ring

lemma ofFn_get! {α : Type} [Inhabited α] {m : ℕ} (f : Fin m → α) (i : ℕ) (h : i < m) :
    (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  have := getElem!_ofFn' f ⟨i, h⟩
  simpa using this

lemma toM_mulABt (n : ℕ) (A B : Mat) : toM n (mulABt n A B) = toM n A * (toM n B)ᵀ := by
  ext i j
  rw [toM_apply, mulABt, get_ofFn]
  dsimp only [rowABt]
  rw [getElem!_ofFn', dotRow_eq, zero_add, Finset.sum_range, Matrix.mul_apply]
  rfl

lemma task_get_spawn {α : Type} (g : Unit → α) (p : Task.Priority) : (Task.spawn g p).get = g () := rfl

lemma dcopy_eq (A : Mat) : dcopy A = A := by simp [dcopy]

lemma mulABtPar_eq (cp : Bool) (T n : ℕ) (A B : Mat) : mulABtPar cp T n A B = mulABt n A B := by
  unfold mulABtPar mulABt
  simp only [dcopy_eq, ite_self]
  congr 1
  funext i
  have hT : 0 < max T 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC : 0 < n / max T 1 + 1 := Nat.succ_pos _
  have hnT : n < (n / max T 1 + 1) * max T 1 := by
    have h1 := Nat.div_add_mod n (max T 1)
    have h2 := Nat.mod_lt n hT
    rw [add_mul, one_mul, mul_comm]
    omega
  have hiT : (i : ℕ) / (n / max T 1 + 1) < max T 1 := Nat.div_lt_of_lt_mul (lt_trans i.2 hnT)
  rw [ofFn_get! _ _ hiT, task_get_spawn, ofFn_get! _ _ (Nat.mod_lt _ hC)]
  simp only [Nat.div_add_mod', i.2, if_true]

lemma toM_mulABtPar (cp : Bool) (T n : ℕ) (A B : Mat) :
    toM n (mulABtPar cp T n A B) = toM n A * (toM n B)ᵀ := by
  rw [mulABtPar_eq, toM_mulABt]

lemma toM_transp (n : ℕ) (A : Mat) : toM n (transp n A) = (toM n A)ᵀ := by
  ext i j
  rw [toM_apply, transp, get_ofFn, getElem!_ofFn']
  rfl

/-! ## Scaled real matrices `X / 2^s` -/

variable {n : ℕ}

/-- the real matrix `X / 2^s`. -/
noncomputable def sc (X : Matrix (Fin n) (Fin n) ℤ) (s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (X i j : ℝ) / 2 ^ s

lemma sc_apply (X : Matrix (Fin n) (Fin n) ℤ) (s : ℕ) (i j : Fin n) : sc X s i j = (X i j : ℝ) / 2 ^ s := rfl

lemma sc_mul (X Y : Matrix (Fin n) (Fin n) ℤ) (a b : ℕ) : sc X a * sc Y b = sc (X * Y) (a + b) := by
  ext i j
  simp only [sc_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, pow_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

lemma sc_transpose (X : Matrix (Fin n) (Fin n) ℤ) (a : ℕ) : (sc X a)ᵀ = sc Xᵀ a := by
  ext i j; rfl

lemma sc_neg (X : Matrix (Fin n) (Fin n) ℤ) (a : ℕ) : -(sc X a) = sc (-X) a := by
  ext i j; simp [sc_apply, neg_div]

lemma sc_congr {X Y : Matrix (Fin n) (Fin n) ℤ} {a b : ℕ} (h : X = Y) (h' : a = b) : sc X a = sc Y b := by
  rw [h, h']

lemma abs_div_two_pow (x : ℝ) (s : ℕ) : |x / 2 ^ s| = |x| / 2 ^ s := by
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 ^ s by positivity)]

lemma div_two_pow_rescale (x : ℝ) {s S : ℕ} (h : s ≤ S) : x / 2 ^ s = x * 2 ^ (S - s) / 2 ^ S := by
  have e : (2:ℝ) ^ S = 2 ^ (S - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [e]; field_simp

/-- `x / p ≤ y / q` from `x * q ≤ y * p` with `p, q > 0`. -/
lemma div_le_div_of_cross {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : x * q ≤ y * p) : x / p ≤ y / q := by
  rw [div_le_div_iff₀ hp hq]; exact h

/-! ## Gershgorin quantities of scaled matrices -/

/-- integer Gershgorin numerator `2 X_ii + Σ_{j≠i} (|X_ij| + |X_ji|)`. -/
def gI (X : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℤ :=
  2 * X i i + ∑ j, (if j = i then 0 else |X i j| + |X j i|)

lemma gu_sc (X : Matrix (Fin n) (Fin n) ℤ) (s : ℕ) (i : Fin n) :
    Lbb.gu (sc X s) i = (gI X i : ℝ) / (2 * 2 ^ s) := by
  simp only [Lbb.gu, sc_apply, abs_div_two_pow, gI]
  have e : ∀ j : Fin n, (if j = i then (0:ℝ) else |(X i j : ℝ)| / 2 ^ s + |(X j i : ℝ)| / 2 ^ s) =
      (((if j = i then 0 else |X i j| + |X j i| : ℤ)) : ℝ) / 2 ^ s := by
    intro j; split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl fun j _ => e j, ← sum_div]
  push_cast
  field_simp
  try ring

lemma gNum_eq (Y : Mat) (i : Fin n) : gNum Y n i = gI (toM n Y) i := by
  simp only [gNum, offAbs, sumAux_fin, gI, toM_apply, iabs_eq, Fin.val_inj]

lemma gDen_eq (G : Mat) (i : Fin n) : gDen G n i = -gI (-(toM n G)) i := by
  simp only [gDen, offAbs, sumAux_fin, gI, toM_apply, iabs_eq, Matrix.neg_apply, abs_neg, Fin.val_inj]
  ring

/-! ## The real objects defined by a certificate -/

noncomputable def rF (c : Cert) : Matrix (Fin c.n) (Fin c.n) ℝ := sc (toM c.n c.F) c.sF
noncomputable def rV (c : Cert) : Matrix (Fin c.n) (Fin c.n) ℝ := sc (toM c.n c.V) c.sV
noncomputable def rQm (c : Cert) : Matrix (Fin c.n) (Fin c.n) ℝ := sc (toM c.n c.Qm) c.sQ
noncomputable def rQr (c : Cert) : Matrix (Fin c.n) (Fin c.n) ℝ := sc (toM c.n c.Qr) c.sQr
noncomputable def rRm (c : Cert) : Matrix (Fin c.n) (Fin c.n) ℝ := sc (toM c.n c.Rm) c.sR
noncomputable def rRr (c : Cert) : Matrix (Fin c.n) (Fin c.n) ℝ := sc (toM c.n c.Rr) c.sRr
noncomputable def rDelta (c : Cert) : ℝ := (c.dm : ℝ) / 2 ^ c.ds
noncomputable def rEps (c : Cert) : ℝ := (c.epsn : ℝ) / (c.epsd : ℝ)
/-- `R_up := F Fᵀ + δ I`. -/
noncomputable def rRup (c : Cert) : Matrix (Fin c.n) (Fin c.n) ℝ :=
  rF c * (rF c)ᵀ + rDelta c • (1 : Matrix (Fin c.n) (Fin c.n) ℝ)

lemma dy_cast (m : ℤ) (s : ℕ) : ((dy m s : ℚ) : ℝ) = (m : ℝ) / 2 ^ s := by
  simp [dy]

/-! ## Main soundness theorem -/

theorem checkWith_sound (c : Cert) (FF Y G : Mat)
    (hFF : toM c.n FF = toM c.n c.F * (toM c.n c.F)ᵀ)
    (hY : toM c.n Y = (toM c.n c.V)ᵀ * ((toM c.n c.F)ᵀ * toM c.n c.Qm * toM c.n c.F) * toM c.n c.V)
    (hG : toM c.n G = (toM c.n c.V)ᵀ * toM c.n c.V)
    (h : checkWith c FF Y G = true) :
    (rRup c).PosDef ∧
    (∀ R : Matrix (Fin c.n) (Fin c.n) ℝ, (∀ i j, |R i j - rRm c i j| ≤ rRr c i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ (rRup c *ᵥ x)) ∧
    (∀ MQ : Matrix (Fin c.n) (Fin c.n) ℝ, (∀ i j, |MQ i j - rQm c i j| ≤ rQr c i j) →
        Crit (rRup c) MQ (rEps c)) := by
  unfold checkWith at h
  dsimp only at h
  generalize hqQ : max (maxBelow c.n (rowAbs c.Qm c.n)) (maxBelow c.n (colAbs c.Qm c.n)) = qQi at h
  generalize hqE : max (maxBelow c.n (rowSum c.Qr c.n)) (maxBelow c.n (colSum c.Qr c.n)) = qEi at h
  generalize hF2 : sqSum c.F c.n = F2 at h
  generalize hS : max c.sR (max (2 * c.sF) c.sRr) = S at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdm, hlm⟩, hepsd⟩, hqQ0⟩, hqE0⟩, hRi⟩, hGe⟩, hQr⟩, hQc⟩, hEr⟩, hEc⟩, hfin0⟩ := h
  obtain ⟨k, -, hfin⟩ := List.any_eq_true.mp hfin0
  have hsR : c.sR ≤ S := hS ▸ le_max_left _ _
  have hsF : 2 * c.sF ≤ S := hS ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hsRr : c.sRr ≤ S := hS ▸ (le_max_right _ _).trans (le_max_right _ _)
  -- the scalars
  set δ : ℝ := rDelta c with hδdef
  set lam : ℝ := (c.lm : ℝ) / 2 ^ c.ls with hlamdef
  set t : ℝ := 1 / 2 ^ k with htdef
  set qQ : ℝ := (qQi : ℝ) / 2 ^ c.sQ with hqQdef
  set qE : ℝ := (qEi : ℝ) / 2 ^ c.sQr with hqEdef
  set f2 : ℝ := (F2 : ℝ) / 2 ^ (2 * c.sF) with hf2def
  have hδ : 0 < δ := by
    rw [hδdef, rDelta]; exact div_pos (by exact_mod_cast hdm) (by positivity)
  have ht : 0 < t := by positivity
  have hlam : 0 ≤ lam := div_nonneg (by exact_mod_cast hlm) (by positivity)
  have hqQ' : 0 ≤ qQ := div_nonneg (by exact_mod_cast hqQ0) (by positivity)
  have hqE' : 0 ≤ qE := div_nonneg (by exact_mod_cast hqE0) (by positivity)
  -- matrix identities
  have eFF : rF c * (rF c)ᵀ = sc (toM c.n FF) (2 * c.sF) := by
    rw [rF, sc_transpose, sc_mul, hFF]; exact sc_congr rfl (by ring)
  have eG : (rV c)ᵀ * rV c = sc (toM c.n G) (2 * c.sV) := by
    rw [rV, sc_transpose, sc_mul, hG]; exact sc_congr rfl (by ring)
  have eY : (rV c)ᵀ * ((rF c)ᵀ * rQm c * rF c) * rV c =
      sc (toM c.n Y) (c.sQ + 2 * c.sF + 2 * c.sV) := by
    rw [rV, rF, rQm, sc_transpose, sc_transpose, sc_mul, sc_mul, sc_mul, sc_mul, hY]
    exact sc_congr rfl (by ring)
  refine Lbb.final_step (rF c) (rV c) (rQm c) (rQr c) (rRm c) (rRr c) δ lam t qQ qE f2 (rEps c)
    hδ ht hlam hqQ' hqE' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- (hR)  Σ (|Rm - F Fᵀ| + Rr)² ≤ δ²
    rw [eFF]
    have hterm : ∀ i j : Fin c.n, (|rRm c i j - sc (toM c.n FF) (2 * c.sF) i j| + rRr c i j) ^ 2 =
        ((eR c.Rm FF c.Rr (2 ^ (S - c.sR)) (2 ^ (S - 2 * c.sF)) (2 ^ (S - c.sRr)) i j : ℤ) : ℝ) ^ 2
          / (2 ^ S) ^ 2 := by
      intro i j
      rw [← div_pow]
      congr 1
      simp only [rRm, rRr, sc_apply, toM_apply, eR, iabs_eq]
      rw [div_two_pow_rescale _ hsR, div_two_pow_rescale _ hsF, div_two_pow_rescale _ hsRr, ← sub_div,
        abs_div_two_pow, ← add_div]
      push_cast
      ring
    simp only [hterm, ← sum_div]
    have hsum : (sumE c.Rm FF c.Rr (2 ^ (S - c.sR)) (2 ^ (S - 2 * c.sF)) (2 ^ (S - c.sRr)) c.n : ℝ) =
        ∑ i : Fin c.n, ∑ j : Fin c.n,
          ((eR c.Rm FF c.Rr (2 ^ (S - c.sR)) (2 ^ (S - 2 * c.sF)) (2 ^ (S - c.sRr)) i j : ℤ) : ℝ) ^ 2 := by
      simp only [sumE, sumAux_fin]; push_cast; simp only [sq]
    rw [← hsum, hδdef, rDelta, div_pow]
    apply div_le_div_of_cross (by positivity) (by positivity)
    have hc : ((sumE c.Rm FF c.Rr (2 ^ (S - c.sR)) (2 ^ (S - 2 * c.sF)) (2 ^ (S - c.sRr)) c.n *
        2 ^ (2 * c.ds) : ℤ) : ℝ) ≤ ((c.dm * c.dm * 2 ^ (2 * S) : ℤ) : ℝ) := by exact_mod_cast hRi
    push_cast at hc
    rw [← pow_mul, ← pow_mul, mul_comm S 2, mul_comm c.ds 2]
    linarith [hc]
  · -- (hden)
    intro i
    have h1 := allBelow_true hGe i i.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hd : (0:ℤ) < -gI (-(toM c.n G)) i := by rw [← gDen_eq]; exact h1.1
    rw [eG, sc_neg, gu_sc, ← neg_div]
    exact div_pos (by exact_mod_cast hd) (by positivity)
  · -- (hnum)
    intro i
    have h1 := allBelow_true hGe i i.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have h2 := h1.2
    rw [gNum_eq, gDen_eq] at h2
    have hc : ((gI (toM c.n Y) i * 2 ^ (c.ls + 2 * c.sV) : ℤ) : ℝ) ≤
        ((c.lm * -gI (-(toM c.n G)) i * 2 ^ (c.sQ + 2 * c.sF + 2 * c.sV) : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at hc
    rw [eY, eG, sc_neg, gu_sc, gu_sc, hlamdef, ← neg_div, div_mul_div_comm]
    apply div_le_div_of_cross (by positivity) (by positivity)
    rw [pow_add] at hc
    nlinarith [hc]
  · -- (hQrow)
    intro i
    have hb := allBelow_true hQr i i.2
    simp only [decide_eq_true_eq, rowAbs, sumAux_fin, iabs_eq] at hb
    have hc : ((∑ j : Fin c.n, |LbbExec.get c.Qm i j| : ℤ) : ℝ) ≤ (qQi : ℝ) := by exact_mod_cast hb
    push_cast at hc
    simp only [rQm, sc_apply, abs_div_two_pow, toM_apply, ← sum_div, hqQdef]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr hc
  · -- (hQcol)
    intro j
    have hb := allBelow_true hQc j j.2
    simp only [decide_eq_true_eq, colAbs, sumAux_fin, iabs_eq] at hb
    have hc : ((∑ i : Fin c.n, |LbbExec.get c.Qm i j| : ℤ) : ℝ) ≤ (qQi : ℝ) := by exact_mod_cast hb
    push_cast at hc
    simp only [rQm, sc_apply, abs_div_two_pow, toM_apply, ← sum_div, hqQdef]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr hc
  · -- (hErow)
    intro i
    have hb := allBelow_true hEr i i.2
    simp only [decide_eq_true_eq, rowSum, sumAux_fin] at hb
    have hc : ((∑ j : Fin c.n, LbbExec.get c.Qr i j : ℤ) : ℝ) ≤ (qEi : ℝ) := by exact_mod_cast hb
    push_cast at hc
    simp only [rQr, sc_apply, toM_apply, ← sum_div, hqEdef]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr hc
  · -- (hEcol)
    intro j
    have hb := allBelow_true hEc j j.2
    simp only [decide_eq_true_eq, colSum, sumAux_fin] at hb
    have hc : ((∑ i : Fin c.n, LbbExec.get c.Qr i j : ℤ) : ℝ) ≤ (qEi : ℝ) := by exact_mod_cast hb
    push_cast at hc
    simp only [rQr, sc_apply, toM_apply, ← sum_div, hqEdef]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr hc
  · -- (hf2)
    apply le_of_eq
    have e : ((F2 : ℤ) : ℝ) = ∑ i : Fin c.n, ∑ j : Fin c.n, ((LbbExec.get c.F i j : ℤ) : ℝ) ^ 2 := by
      rw [← hF2]; simp only [sqSum, sumAux_fin]; push_cast; simp only [sq]
    simp only [rF, sc_apply, toM_apply, div_pow, ← sum_div, hf2def, e, ← pow_mul, mul_comm c.sF 2]
  · -- (hA)
    unfold finalOk at hfin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
    have hq := (Rat.cast_le (K := ℝ)).mpr hfin.1
    push_cast [dy_cast] at hq
    simp only [hδdef, rDelta, hlamdef, htdef, hqQdef, hqEdef, hf2def, rEps]
    linarith [hq]
  · -- (hB)
    unfold finalOk at hfin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
    have hq := (Rat.cast_le (K := ℝ)).mpr hfin.2
    push_cast [dy_cast] at hq
    simp only [hδdef, rDelta, hlamdef, htdef, hqQdef, hqEdef, hf2def, rEps]
    linarith [hq]

/-- **Reflection theorem**: if the executable checker accepts the data, the final step (M7) holds
for the real matrices defined by the data. -/
theorem check_sound (cp : Bool) (T : ℕ) (c : Cert) (h : check cp T c = true) :
    (rRup c).PosDef ∧
    (∀ R : Matrix (Fin c.n) (Fin c.n) ℝ, (∀ i j, |R i j - rRm c i j| ≤ rRr c i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ (rRup c *ᵥ x)) ∧
    (∀ MQ : Matrix (Fin c.n) (Fin c.n) ℝ, (∀ i j, |MQ i j - rQm c i j| ≤ rQr c i j) →
        Crit (rRup c) MQ (rEps c)) := by
  unfold check at h
  refine checkWith_sound c _ _ _ ?_ ?_ ?_ h
  · rw [toM_mulABtPar]
  · simp only [toM_mulABtPar, toM_transp, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.mul_assoc]
  · simp only [toM_mulABtPar, toM_transp, Matrix.transpose_transpose]

end LbbCheck
