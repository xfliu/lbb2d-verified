import LbbFull.Sqf256Inst
import LbbFull.MeshGeneral
import LbbMeshExec

/-!
# sqf256: mesh cover, conformity and Lipschitz multiplier (decided + general lemmas)

* `pairs256_ok`: `native_decide` (precompiled `LbbMeshExec.allPairs`) — every pair of closed triangles
  admits a two-step separating-line certificate (null intersection + nodal agreement on the face);
* `chkArea`: `∑ |cross_T| ≥ 8·2^48` (total area ≥ 4);
* consequences: `cover256` (closed triangles cover the open square, everywhere), `aff_agree`
  (conformity), `m256_lipschitz`.
-/

open MeasureTheory Metric Complex ComplexConjugate Matrix Function Set LbbExec LbbCheck

namespace LbbFull.Sqf256M

open LbbReliab MeshGen LbbMeshExec

def M256 : Mesh := ⟨tok, oPX, oPY, oTV, 12296⟩

theorem pairs256_ok : allPairs M256 = true := by native_decide

/-- twice the signed area of triangle `i` in integer units (`2^-48`) -/
def crossI (i : ℕ) : ℤ :=
  (X (tv i 1) - X (tv i 0)) * (Y (tv i 2) - Y (tv i 0)) - (Y (tv i 1) - Y (tv i 0)) * (X (tv i 2) - X (tv i 0))

def chkArea : Prop := (8 * 2 ^ 48 : ℤ) ≤ ∑ i : Fin 12296, |crossI i|

theorem chkArea_ok : chkArea := by unfold chkArea; native_decide

lemma M256_vx (i k : ℕ) : M256.vx i k = X (tv i k) := rfl
lemma M256_vy (i k : ℕ) : M256.vy i k = Y (tv i k) := rfl
lemma M256_tvI (i k : ℕ) : (M256.tvI i k).toNat = tv i k := rfl

lemma all3_true (p : ℕ → Bool) : all3 p = true ↔ ∀ k : Fin 3, p k = true := by
  constructor
  · intro h k
    simp only [all3, Bool.and_eq_true] at h
    fin_cases k
    exacts [h.1.1, h.1.2, h.2]
  · intro h
    simp only [all3, Bool.and_eq_true]
    exact ⟨⟨h 0, h 1⟩, h 2⟩

lemma any3_true (p : ℕ → Bool) : any3 p = true → ∃ k : Fin 3, p k = true := by
  intro h
  simp only [any3, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

lemma lin_vert (a b : ℤ) (i : Fin 12296) (k : Fin 3) :
    lin a b (vert i k) = ((a * M256.vx i k + b * M256.vy i k : ℤ) : ℝ) / 2 ^ 24 := by
  rw [M256_vx, M256_vy]
  simp only [lin, vert, pt, mkI]; push_cast; ring

lemma sc_eq (u w : ℤ) : (u : ℝ) / 2 ^ 24 = (w : ℝ) / 2 ^ 24 ↔ u = w := by
  rw [div_left_inj' (by positivity)]; exact_mod_cast Iff.rfl

lemma sc_le (u w : ℤ) : (u : ℝ) / 2 ^ 24 ≤ (w : ℝ) / 2 ^ 24 ↔ u ≤ w := by
  rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

lemma b_or {a b : ℤ} (h : (a != 0 || b != 0) = true) : (a : ℝ) ≠ 0 ∨ (b : ℝ) ≠ 0 := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

lemma all3_dec {P : ℕ → Prop} {_ : DecidablePred P} (h : all3 (fun k => decide (P k)) = true) :
    ∀ k : Fin 3, P k := fun k => of_decide_eq_true ((all3_true _).mp h k)

lemma all3_imp {f : ℕ → ℤ} {c : ℤ} {P : ℕ → Prop} {_ : DecidablePred P}
    (h : all3 (fun k => !(f k == c) || decide (P k)) = true) : ∀ k : Fin 3, f k = c → P k := by
  intro k he
  have h' := (all3_true _).mp h k
  simp only [he, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h'
  exact h'

lemma all3_noface {f g : ℕ → ℤ} {c c2 : ℤ}
    (h : all3 (fun k => !((f k == c) && (g k == c2))) = true) :
    ∀ k : Fin 3, f k = c → g k = c2 → False := by
  intro k he1 he2
  have h' := (all3_true _).mp h k
  simp only [he1, he2, beq_self_eq_true, Bool.and_self, Bool.not_true] at h'
  exact Bool.false_ne_true h'

lemma all3_shared {f g : ℕ → ℤ} {c c2 : ℤ} {s : ℕ → ℕ → Bool}
    (h : all3 (fun k => !((f k == c) && (g k == c2)) || any3 (s k)) = true) :
    ∀ k : Fin 3, f k = c → g k = c2 → ∃ k' : Fin 3, s k k' = true := by
  intro k he1 he2
  have h' := (all3_true _).mp h k
  simp only [he1, he2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at h'
  exact any3_true _ h'

/-- nodal value of the multiplier -/
noncomputable def mval (v : ℕ) : ℂ :=
  ⟨(((Mre v : ℚ) / 2 ^ 44 : ℚ) : ℝ), (((Mim v : ℚ) / 2 ^ 44 : ℚ) : ℝ)⟩

lemma aff_vert (i : Fin 12296) (k : Fin 3) : aff i (vert i k) = mval (tv i k) := by
  have e1 : affRe i (X (tv i k)) (Y (tv i k)) = (Mre (tv i k) : ℚ) / 2 ^ 44 := (chkInterp_ok i k).1
  have e2 : affIm i (X (tv i k)) (Y (tv i k)) = (Mim (tv i k) : ℚ) / 2 ^ 44 := (chkInterp_ok i k).2
  unfold vert
  rw [aff_pt, e1, e2]
  rfl

lemma aff_affC (i : Fin 12296) : AffC (aff i) := fun x y s t h => aff_comb i x y s t h

lemma sepC_sound (i j : Fin 12296) (a b a2 b2 c c2 : ℤ) (h : sepC M256 i j a b a2 b2 c c2 = true) :
    volume (triC i ∩ triC j) = 0 ∧ ∀ x ∈ triC i ∩ triC j, aff i x = aff j x := by
  simp only [sepC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hab := b_or h0
  have H1 := all3_dec h1
  have H2 := all3_dec h2
  have H3 := all3_imp h3
  have H4 := all3_imp h4
  have hP : ∀ p ∈ range (vert i), lin a b p ≤ (c : ℝ) / 2 ^ 24 := by
    rintro _ ⟨k, rfl⟩; rw [lin_vert, sc_le]; exact H1 k
  have hQ : ∀ q ∈ range (vert j), (c : ℝ) / 2 ^ 24 ≤ lin a b q := by
    rintro _ ⟨k, rfl⟩; rw [lin_vert, sc_le]; exact H2 k
  have hP2 : ∀ p ∈ range (vert i), lin a b p = (c : ℝ) / 2 ^ 24 →
      lin a2 b2 p ≤ (c2 : ℝ) / 2 ^ 24 := by
    rintro _ ⟨k, rfl⟩ he
    rw [lin_vert, sc_eq] at he
    rw [lin_vert, sc_le]
    exact H3 k he
  have hQ2 : ∀ q ∈ range (vert j), lin a b q = (c : ℝ) / 2 ^ 24 →
      (c2 : ℝ) / 2 ^ 24 ≤ lin a2 b2 q := by
    rintro _ ⟨k, rfl⟩ he
    rw [lin_vert, sc_eq] at he
    rw [lin_vert, sc_le]
    exact H4 k he
  obtain ⟨hnull, hsub⟩ := pair_cert hab hP hQ hP2 hQ2
  refine ⟨hnull, fun x hx => ?_⟩
  have hx' := hsub hx
  rw [Bool.or_eq_true] at h5
  rcases h5 with h5 | h5
  · -- the face of `j` is empty
    have N := all3_noface h5
    exfalso
    have hempty : {q ∈ range (vert j) | lin a b q = (c : ℝ) / 2 ^ 24 ∧
        lin a2 b2 q = (c2 : ℝ) / 2 ^ 24} = ∅ := by
      ext q
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨k, rfl⟩ e1 e2
      rw [lin_vert, sc_eq] at e1 e2
      exact N k e1 e2
    have := hx'.2
    rw [hempty, convexHull_empty] at this
    exact this
  · have S := all3_shared h5
    refine eq_on_hull (aff_affC i) (aff_affC j) (P := {p ∈ range (vert i) |
      lin a b p = (c : ℝ) / 2 ^ 24 ∧ lin a2 b2 p = (c2 : ℝ) / 2 ^ 24}) ?_ x hx'.1
    rintro _ ⟨⟨k, rfl⟩, e1, e2⟩
    rw [lin_vert, sc_eq] at e1 e2
    obtain ⟨k', hk'⟩ := S k e1 e2
    have htv : tv i k = tv j k' := by
      rw [← M256_tvI, ← M256_tvI, beq_iff_eq.mp hk']
    have hv : vert i k = vert j k' := by unfold vert; rw [htv]
    rw [aff_vert, hv, aff_vert, htv]

lemma tryDir_sound (i j : Fin 12296) (ab : ℤ × ℤ) (h : tryDir M256 i j ab = true) :
    volume (triC i ∩ triC j) = 0 ∧ ∀ x ∈ triC i ∩ triC j, aff i x = aff j x := by
  simp only [tryDir, List.any_eq_true] at h
  obtain ⟨cd, _, h⟩ := h
  exact sepC_sound i j ab.1 ab.2 cd.1 cd.2 _ _ h

lemma pairOk_sound (i j : Fin 12296) (h : pairOk M256 i j = true) :
    volume (triC i ∩ triC j) = 0 ∧ ∀ x ∈ triC i ∩ triC j, aff i x = aff j x := by
  simp only [pairOk, axisOk, edgeOk, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨ab, _, h⟩ | ⟨ab, _, h⟩ <;> exact tryDir_sound i j ab h

/-- **Pairwise certificate**: null intersections and conformity of the affine pieces. -/
theorem pair256 (i j : Fin 12296) (hij : i ≠ j) :
    volume (triC i ∩ triC j) = 0 ∧ ∀ x ∈ triC i ∩ triC j, aff i x = aff j x := by
  have hall := pairs256_ok
  simp only [allPairs, List.all_eq_true, List.mem_range] at hall
  rcases lt_or_gt_of_ne hij with h | h
  · exact pairOk_sound i j (hall j j.isLt i h)
  · obtain ⟨h1, h2⟩ := pairOk_sound j i (hall i i.isLt j h)
    refine ⟨by rwa [inter_comm], fun x hx => (h2 x ⟨hx.2, hx.1⟩).symm⟩

lemma cross3_vert (i : Fin 12296) : cross3 (vert i) = (crossI i : ℝ) / 2 ^ 48 := by
  simp only [cross3, vert, pt, mkI_sub, crossI, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [mkI]
  push_cast; ring

/-- **Cover**: the closed triangles cover the open square (everywhere). -/
theorem cover256 : squareΩ ⊆ ⋃ i, triC i := by
  have h := cover_of_area (ι := Fin 12296) vert ?_ (fun i j hij => (pair256 i j hij).1) ?_
  · exact h
  · intro i k
    have hb := chkBd_ok i k
    have hx : |(X (tv i k) : ℝ)| ≤ 2 ^ 24 := by exact_mod_cast hb.1
    have hy : |(Y (tv i k) : ℝ)| ≤ 2 ^ 24 := by exact_mod_cast hb.2.1
    simp only [vert, pt, mkI, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)]
    exact ⟨(div_le_one (by norm_num)).mpr hx, (div_le_one (by norm_num)).mpr hy⟩
  · have ha : ((8 * 2 ^ 48 : ℤ) : ℝ) ≤ ((∑ i : Fin 12296, |crossI i| : ℤ) : ℝ) := by
      exact_mod_cast chkArea_ok
    simp only [cross3_vert, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 48)]
    rw [← Finset.sum_div, le_div_iff₀ (by norm_num)]
    push_cast at ha
    linarith

lemma hcov256 : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, triC i :=
  ae_restrict_of_forall_mem isOpen_squareΩ.measurableSet (fun x hx => cover256 hx)

lemma m256_eq_aff (i : Fin 12296) (x : ℂ) (hx : x ∈ triC i) : m256 x = aff i x := by
  unfold m256
  rw [dif_pos ⟨i, hx⟩]
  by_cases h : firstIdx x ⟨i, hx⟩ = i
  · rw [h]
  · exact (pair256 _ _ h).2 x ⟨firstIdx_mem x _, hx⟩

/-- Lipschitz constant of the multiplier: `∑_T (|α_T| + |β_T|)` -/
noncomputable def Lm256 : NNReal := ∑ i : Fin 12296, (‖alC i‖₊ + ‖beC i‖₊)

lemma aff_lip (i : Fin 12296) (x y : ℂ) : dist (aff i x) (aff i y) ≤ (Lm256 : ℝ) * dist x y := by
  have e : aff i x - aff i y = alC i * (x - y) + beC i * conj (x - y) := by
    simp only [aff, map_sub]; ring
  have hL : ‖alC i‖ + ‖beC i‖ ≤ (Lm256 : ℝ) := by
    have := Finset.single_le_sum (f := fun i : Fin 12296 => (‖alC i‖₊ + ‖beC i‖₊ : NNReal))
      (fun _ _ => by positivity) (Finset.mem_univ i)
    unfold Lm256
    exact_mod_cast this
  rw [dist_eq_norm, dist_eq_norm, e]
  calc ‖alC i * (x - y) + beC i * conj (x - y)‖
      ≤ ‖alC i‖ * ‖x - y‖ + ‖beC i‖ * ‖x - y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
    _ = (‖alC i‖ + ‖beC i‖) * ‖x - y‖ := by ring
    _ ≤ (Lm256 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- **The multiplier is Lipschitz.** -/
theorem m256_lipschitz : LipschitzWith Lm256 m256 := by
  classical
  let K : Option (Fin 12296) → Set ℂ := fun o => match o with
    | none => squareΩᶜ
    | some i => triC i
  refine lipschitzWith_of_closed_cover K ?_ ?_ m256 Lm256 ?_
  · intro o; cases o with
    | none => exact isOpen_squareΩ.isClosed_compl
    | some i => exact triC_closed i
  · intro x
    by_cases hx : x ∈ squareΩ
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (cover256 hx)
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  · intro o; cases o with
    | none =>
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [hm0 x hx, hm0 y hy, dist_self]
      positivity
    | some i =>
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [m256_eq_aff i x hx, m256_eq_aff i y hy]
      exact aff_lip i x y

end LbbFull.Sqf256M

namespace LbbFull

open LbbReliab Sqf256M

/-- **sqf256, all mesh facts discharged.**  Remaining hypotheses: the oracle objects `sc` (scalings),
`χ, Lχ, γ` (correctors and constants) with their structural properties, and the two enclosures
(b) `hGram`, (c) `hQenc`. -/
theorem square_sqf256_kappa_le_full
    (sc : Fin 286 → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ squareΩ, χ j z = 0) (γ : Fin (286 + 286) → ℂ)
    (hGram : ∃ R : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |R i j - rRm sqf256 i j| ≤ rRr sqf256 i j) ∧
      ∀ y : Fin sqf256.n → ℝ, gramR (volume.restrict squareΩ) Tm (3979/6250 : ℝ) wM pasM
        (fun j => bergRep ctrB degB sc RrB χ γ (Fin.cast sqf256_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf256 i j| ≤ rQr sqf256 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) Cm wM parentN (phiB aM sc idxM) idxM (1/128 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf256_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf256_hn k)))) :
    kappaOf squareΩ ≤ 3979/6250 :=
  square_sqf256_kappa_le_mesh hcov256 Lm256 m256_lipschitz sc hsc χ Lχ hχ hχ0 γ hGram hQenc

end LbbFull
