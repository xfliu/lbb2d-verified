import Mathlib
import LbbFull.Square
import LbbFull.Sqf256Mesh

/-!
# Discharging the data/geometry hypotheses (a) for `sqf_n256.npz`

Triangles `T i := conv(V_i) \ ⋃_{k<i} conv(V_k)` (disjoint by construction), multiplier `m256`
(affine piece of the first triangle containing `z`), cells `C j := T (parent j)` (for sqf256 every
cell is a whole active triangle), Taylor disks `B(c, R)` and representer disks `B̄(c, R_rep)` of the
exported centres.  All numerical facts come from the decided checks of `LbbFull.Sqf256Mesh`.
-/

open MeasureTheory Metric Complex ComplexConjugate Matrix Function Set LbbExec LbbCheck

namespace LbbFull.Sqf256M

open LbbReliab

/-! ### points -/

/-- `(x + i y) / 2^24` -/
noncomputable def mkI (x y : ℤ) : ℂ := ⟨(x : ℝ) / 2 ^ 24, (y : ℝ) / 2 ^ 24⟩

noncomputable def pt (v : ℕ) : ℂ := mkI (X v) (Y v)
noncomputable def ctrPt (c : ℕ) : ℂ := mkI (cx c) (cy c)
noncomputable def vert (i : Fin 12296) (k : Fin 3) : ℂ := pt (tv i k)

lemma mkI_sub (a b c d : ℤ) : mkI a b - mkI c d = mkI (a - c) (b - d) := by
  apply Complex.ext <;> simp only [mkI, Complex.sub_re, Complex.sub_im, Int.cast_sub] <;> ring

lemma norm_le_of_sq {z : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : z.re ^ 2 + z.im ^ 2 ≤ s ^ 2) : ‖z‖ ≤ s := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z]

lemma le_norm_of_sq {z : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : s ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : s ≤ ‖z‖ := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z]

lemma norm_mkI_le_sqrt (x y q : ℤ) (hq : 0 ≤ q) (h : x ^ 2 + y ^ 2 ≤ q) :
    ‖mkI x y‖ ≤ √(q : ℝ) / 2 ^ 24 := by
  apply norm_le_of_sq (by positivity)
  have h' : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast h
  simp only [mkI, div_pow]
  rw [Real.sq_sqrt (by exact_mod_cast hq), ← add_div]
  gcongr

lemma norm_mkI_le (x y e : ℤ) (he : 0 ≤ e) (h : x ^ 2 + y ^ 2 ≤ e ^ 2) :
    ‖mkI x y‖ ≤ (e : ℝ) / 2 ^ 24 := by
  apply norm_le_of_sq (by positivity)
  have h' : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (e : ℝ) ^ 2 := by exact_mod_cast h
  simp only [mkI, div_pow]
  rw [← add_div]
  gcongr

lemma le_norm_mkI (x y e : ℤ) (he : 0 ≤ e) (h : e ^ 2 ≤ x ^ 2 + y ^ 2) :
    (e : ℝ) / 2 ^ 24 ≤ ‖mkI x y‖ := by
  apply le_norm_of_sq (by positivity)
  have h' : (e : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast h
  simp only [mkI, div_pow]
  rw [← add_div]
  gcongr

/-! ### triangles -/

/-- closed triangle = convex hull of its three vertices -/
noncomputable def triC (i : Fin 12296) : Set ℂ := convexHull ℝ (range (vert i))

/-- half-open triangle: points of `triC i` not in an earlier triangle -/
noncomputable def Tm (i : Fin 12296) : Set ℂ :=
  triC i \ ⋃ k ∈ Finset.univ.filter (fun k : Fin 12296 => k < i), triC k

lemma triC_sub_closedBall (i : Fin 12296) (z : ℂ) (s : ℝ) (h : ∀ k, dist (vert i k) z ≤ s) :
    triC i ⊆ closedBall z s :=
  convexHull_min (by rintro _ ⟨k, rfl⟩; exact mem_closedBall.mpr (h k)) (convex_closedBall z s)

lemma triC_closed (i : Fin 12296) : IsClosed (triC i) := by
  unfold triC
  exact (finite_range (vert i)).isClosed_convexHull ℝ

lemma hTm (i : Fin 12296) : MeasurableSet (Tm i) :=
  (triC_closed i).measurableSet.diff
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (triC_closed k).measurableSet)

lemma hTd : Pairwise (Disjoint on Tm) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hxj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hxi.1⟩)
  · exact hxi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hxj.1⟩)

lemma min'_char {S : Finset (Fin 12296)} (hS : S.Nonempty) (i : Fin 12296) (hi : i ∈ S)
    (hmin : ∀ k ∈ S, ¬ k < i) : S.min' hS = i :=
  le_antisymm (S.min'_le i hi) (not_lt.mp (hmin _ (S.min'_mem hS)))

lemma exists_Tm {x : ℂ} {i : Fin 12296} (h : x ∈ triC i) : ∃ k, x ∈ Tm k := by
  classical
  let S := Finset.univ.filter (fun k => x ∈ triC k)
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨S.min' hne, (Finset.mem_filter.mp (S.min'_mem hne)).2, ?_⟩
  intro hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
  have hk' := (Finset.mem_filter.mp hk).2
  exact absurd hk' (not_lt.mpr (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩)))

lemma hTc_of_cover (hcov : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, triC i) :
    ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, Tm i :=
  hcov.mono fun _ hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr (exists_Tm hi)

lemma frontier_Tm (i : Fin 12296) : frontier (Tm i) ⊆
    frontier (triC i) ∪ ⋃ k ∈ Finset.univ.filter (fun k : Fin 12296 => k < i), frontier (triC k) := by
  intro x hx
  unfold Tm at hx
  rw [Set.sdiff_eq] at hx
  rcases frontier_inter_subset _ _ hx with ⟨h, _⟩ | ⟨_, h⟩
  · exact Or.inl h
  · rw [frontier_compl] at h
    exact Or.inr (Finset.frontier_biUnion_subset _ _ h)

lemma frontier_triC_null (k : Fin 12296) : volume (frontier (triC k)) = 0 :=
  (convex_convexHull ℝ _).addHaar_frontier volume

lemma hTfr (i : Fin 12296) : volume (frontier (Tm i)) = 0 :=
  measure_mono_null (frontier_Tm i) (measure_union_null (frontier_triC_null i)
    (measure_iUnion_null fun k => measure_iUnion_null fun _ => frontier_triC_null k))

/-! ### multiplier -/

noncomputable def alC (i : Fin 12296) : ℂ := ⟨(alr i : ℝ), (ali i : ℝ)⟩
noncomputable def beC (i : Fin 12296) : ℂ := ⟨(ber i : ℝ), (bei i : ℝ)⟩
noncomputable def gaC (i : Fin 12296) : ℂ := ⟨(gar i : ℝ), (gai i : ℝ)⟩

/-- `w_T = 1 - β_T` -/
noncomputable def wM (i : Fin 12296) : ℂ := 1 - beC i

/-- passive = not active -/
def pasM (i : Fin 12296) : Prop := act i = false

instance : DecidablePred pasM := fun i => inferInstanceAs (Decidable (act i = false))

/-- affine piece on triangle `i`: `α z + β z̄ + γ` -/
noncomputable def aff (i : Fin 12296) (z : ℂ) : ℂ := alC i * z + beC i * conj z + gaC i

noncomputable def firstIdx (z : ℂ) (h : ∃ i, z ∈ triC i) : Fin 12296 := by
  classical
  exact (Finset.univ.filter (fun i => z ∈ triC i)).min'
    (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

/-- the piecewise affine multiplier `m` (first triangle containing `z`; `0` outside the mesh) -/
noncomputable def m256 (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ i, z ∈ triC i then aff (firstIdx z h) z else 0

lemma firstIdx_eq {i : Fin 12296} {z : ℂ} (hz : z ∈ Tm i) (h : ∃ i, z ∈ triC i) :
    firstIdx z h = i := by
  classical
  unfold firstIdx
  apply min'_char
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩
  · intro k hk hlt
    exact hz.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
      (Finset.mem_filter.mp hk).2⟩)

lemma hm_aff (i : Fin 12296) : ∃ α β γ : ℂ,
    (∀ z ∈ Tm i, m256 z = α * z + β * conj z + γ) ∧ wM i = 1 - β := by
  refine ⟨alC i, beC i, gaC i, fun z hz => ?_, rfl⟩
  unfold m256
  rw [dif_pos ⟨i, hz.1⟩, firstIdx_eq hz]
  rfl

lemma normsq_w (i : Fin 12296) : ‖wM i‖ ^ 2 = (1 - (ber i : ℝ)) ^ 2 + (bei i : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [wM, beC, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  ring

lemma norm_w_le (i : Fin 12296) : ‖wM i‖ ≤ (wbar i : ℝ) := by
  have h := chkWbar_ok i
  have h1 : (0 : ℝ) ≤ wbar i := by exact_mod_cast h.1
  have h2 : ((1 : ℝ) - ber i) ^ 2 + (bei i : ℝ) ^ 2 ≤ (wbar i : ℝ) ^ 2 := by exact_mod_cast h.2
  apply norm_le_of_sq h1
  have h3 := normsq_w i
  have h4 : ‖wM i‖ ^ 2 = (wM i).re ^ 2 + (wM i).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  linarith

lemma hpas (i : Fin 12296) (hi : pasM i) : ‖wM i‖ < (3979 / 6250 : ℝ) := by
  have h := chkPas_ok i hi
  have h2' : ((((1 : ℚ) - ber i) ^ 2 + bei i ^ 2 : ℚ) : ℝ) < (((3979 / 6250 : ℚ) ^ 2 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr h
  have h2 : ((1 : ℝ) - ber i) ^ 2 + (bei i : ℝ) ^ 2 < (3979 / 6250 : ℝ) ^ 2 := by
    push_cast at h2'; linarith
  have h3 := normsq_w i
  nlinarith [norm_nonneg (wM i)]

/-! ### `m256` vanishes outside the square -/

lemma mem_of_min' {p : Fin 12296 → Prop} [DecidablePred p] (hS : (Finset.univ.filter p).Nonempty) :
    p ((Finset.univ.filter p).min' hS) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2

lemma firstIdx_mem (z : ℂ) (h : ∃ i, z ∈ triC i) : z ∈ triC (firstIdx z h) := by
  classical
  unfold firstIdx
  exact mem_of_min' (p := fun i => z ∈ triC i) _

lemma aff_comb (i : Fin 12296) (x y : ℂ) (a b : ℝ) (hab : a + b = 1) :
    aff i (a • x + b • y) = (a : ℂ) * aff i x + (b : ℂ) * aff i y := by
  have hb : (b : ℂ) = 1 - a := by
    rw [show b = 1 - a by linarith]; push_cast; ring
  simp only [aff, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
  rw [hb]; ring

/-- `{z | ℓ z ≤ 1 ∧ (ℓ z = 1 → aff z = 0)}` for `ℓ z = s re z + u im z` (convex: a face argument) -/
def Kset (i : Fin 12296) (s u : ℝ) : Set ℂ :=
  {z | s * z.re + u * z.im ≤ 1 ∧ (s * z.re + u * z.im = 1 → aff i z = 0)}

lemma Kset_convex (i : Fin 12296) (s u : ℝ) : Convex ℝ (Kset i s u) := by
  intro x hx y hy a b ha hb hab
  have hl : s * (a • x + b • y).re + u * (a • x + b • y).im
      = a * (s * x.re + u * x.im) + b * (s * y.re + u * y.im) := by
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  have p1 := mul_nonneg ha (sub_nonneg.mpr hx.1)
  have p2 := mul_nonneg hb (sub_nonneg.mpr hy.1)
  refine ⟨?_, fun h => ?_⟩
  · rw [hl]; nlinarith
  · rw [aff_comb i x y a b hab]
    rw [hl] at h
    have h1 : a * (1 - (s * x.re + u * x.im)) = 0 := by nlinarith
    have h2 : b * (1 - (s * y.re + u * y.im)) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with ha0 | hx1
    · rcases mul_eq_zero.mp h2 with hb0 | hy1
      · exfalso; linarith
      · rw [ha0, hy.2 (by linarith)]; simp
    · rcases mul_eq_zero.mp h2 with hb0 | hy1
      · rw [hb0, hx.2 (by linarith)]; simp
      · rw [hx.2 (by linarith), hy.2 (by linarith)]; simp

lemma aff_pt (i : Fin 12296) (v : ℕ) :
    aff i (pt v) = ⟨(affRe i (X v) (Y v) : ℝ), (affIm i (X v) (Y v) : ℝ)⟩ := by
  apply Complex.ext
  · simp only [aff, alC, beC, gaC, pt, mkI, affRe, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    push_cast; ring
  · simp only [aff, alC, beC, gaC, pt, mkI, affIm, Complex.add_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    push_cast; ring

lemma vert_mem_K (i : Fin 12296) (k : Fin 3) (s u : ℝ)
    (hsu : ((s = 1 ∨ s = -1) ∧ u = 0) ∨ (s = 0 ∧ (u = 1 ∨ u = -1))) : vert i k ∈ Kset i s u := by
  have hb := chkBd_ok i k
  have hx : |(X (tv i k) : ℝ)| ≤ 2 ^ 24 := by
    have h : |X (tv i k)| ≤ (2 : ℤ) ^ 24 := hb.1
    exact_mod_cast h
  have hy : |(Y (tv i k) : ℝ)| ≤ 2 ^ 24 := by
    have h : |Y (tv i k)| ≤ (2 : ℤ) ^ 24 := hb.2.1
    exact_mod_cast h
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have haff : (|X (tv i k)| = (2 : ℤ) ^ 24 ∨ |Y (tv i k)| = (2 : ℤ) ^ 24) → aff i (vert i k) = 0 := by
    intro h
    obtain ⟨h1, h2⟩ := hb.2.2 h
    unfold vert
    rw [aff_pt, h1, h2]
    apply Complex.ext <;> simp
  have hre : (vert i k).re = (X (tv i k) : ℝ) / 2 ^ 24 := rfl
  have him : (vert i k).im = (Y (tv i k) : ℝ) / 2 ^ 24 := rfl
  have ex : ∀ t : ℤ, ((t : ℝ) = 2 ^ 24 ∨ (t : ℝ) = -2 ^ 24) → |t| = (2 : ℤ) ^ 24 := by
    intro t ht
    rw [abs_eq (by norm_num)]
    rcases ht with ht | ht
    · left; exact_mod_cast ht
    · right; exact_mod_cast ht
  refine ⟨?_, fun h => haff ?_⟩
  · rw [hre, him]
    rcases hsu with ⟨hs | hs, hu⟩ | ⟨hs, hu | hu⟩ <;> subst hs hu <;> linarith
  · rw [hre, him] at h
    rcases hsu with ⟨hs | hs, hu⟩ | ⟨hs, hu | hu⟩ <;> subst hs hu
    · exact Or.inl (ex _ (Or.inl (by linarith)))
    · exact Or.inl (ex _ (Or.inr (by linarith)))
    · exact Or.inr (ex _ (Or.inl (by linarith)))
    · exact Or.inr (ex _ (Or.inr (by linarith)))

lemma triC_sub_K (i : Fin 12296) (s u : ℝ)
    (hsu : ((s = 1 ∨ s = -1) ∧ u = 0) ∨ (s = 0 ∧ (u = 1 ∨ u = -1))) : triC i ⊆ Kset i s u :=
  convexHull_min (by rintro _ ⟨k, rfl⟩; exact vert_mem_K i k s u hsu) (Kset_convex i s u)

lemma hm0 : ∀ z ∉ squareΩ, m256 z = 0 := by
  intro z hz
  unfold m256
  by_cases h : ∃ i, z ∈ triC i
  · rw [dif_pos h]
    have hzk := firstIdx_mem z h
    have K1 := triC_sub_K (firstIdx z h) 1 0 (by norm_num) hzk
    have K2 := triC_sub_K (firstIdx z h) (-1) 0 (by norm_num) hzk
    have K3 := triC_sub_K (firstIdx z h) 0 1 (by norm_num) hzk
    have K4 := triC_sub_K (firstIdx z h) 0 (-1) (by norm_num) hzk
    simp only [Kset, mem_setOf_eq] at K1 K2 K3 K4
    by_contra hne
    apply hz
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases K2.1.lt_or_eq with h' | h'
      · linarith
      · exact absurd (K2.2 h') hne
    · rcases K1.1.lt_or_eq with h' | h'
      · linarith
      · exact absurd (K1.2 h') hne
    · rcases K4.1.lt_or_eq with h' | h'
      · linarith
      · exact absurd (K4.2 h') hne
    · rcases K3.1.lt_or_eq with h' | h'
      · linarith
      · exact absurd (K3.2 h') hne
  · rw [dif_neg h]

/-! ### cells, disks -/

noncomputable def Cm (j : Fin 96) : Set ℂ := Tm (parentN j)
noncomputable def aM (j : Fin 96) : ℂ := ctrPt (cidx j)
noncomputable def RdM (j : Fin 96) : ℝ := (Rint (cidx j) : ℝ) / 2 ^ 24
noncomputable def rM (j : Fin 96) : ℝ := √(r2 j : ℝ) / 2 ^ 24

lemma hCm (j : Fin 96) : MeasurableSet (Cm j) := hTm _

lemma hCd : Pairwise (Disjoint on Cm) := fun j j' hjj' =>
  hTd (fun h => hjj' (chkCells_ok.2.1 j j' h))

lemma hCpar (j : Fin 96) : ¬ pasM (parentN j) := by
  have h := (chkCells_ok.1 j).2.2
  simp [pasM, h]

lemma hCcov (i : Fin 12296) (hi : ¬ pasM i) :
    Tm i = ⋃ j ∈ Finset.univ.filter (fun j => parentN j = i), Cm j := by
  have ha : act i = true := by simpa [pasM] using hi
  obtain ⟨j, hj⟩ := chkCells_ok.2.2 i ha
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, Cm]
  constructor
  · intro hx; exact ⟨j, hj, by rw [hj]; exact hx⟩
  · rintro ⟨k, hk, hx⟩; rw [← hk]; exact hx

lemma hr0 (j : Fin 96) : 0 ≤ rM j := by unfold rM; positivity

lemma hrR (j : Fin 96) : rM j < RdM j := by
  have hb := chkBall_ok j
  have hR : (0 : ℝ) < Rint (cidx j) := by exact_mod_cast (chkDisk_ok (cidx j)).1
  have h1 : (r2 j : ℝ) < (Rint (cidx j) : ℝ) ^ 2 := by exact_mod_cast hb.2.1
  unfold rM RdM
  have : √(r2 j : ℝ) < (Rint (cidx j) : ℝ) := by
    calc √(r2 j : ℝ) < √((Rint (cidx j) : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by exact_mod_cast hb.1) h1
      _ = Rint (cidx j) := Real.sqrt_sq hR.le
  gcongr

lemma hCball (j : Fin 96) : Cm j ⊆ closedBall (aM j) (rM j) := by
  intro x hx
  refine triC_sub_closedBall (parentN j) (aM j) (rM j) (fun k => ?_) hx.1
  have hb := chkBall_ok j
  rw [dist_eq_norm]
  unfold vert pt aM ctrPt rM
  rw [mkI_sub]
  exact norm_mkI_le_sqrt _ _ _ hb.1 (hb.2.2 k)

lemma mem_Ioo_of_lt (u c R : ℝ) (h1 : |u - c| < R) (h2 : |c| + R ≤ 1) : u ∈ Ioo (-1 : ℝ) 1 := by
  have := abs_sub_abs_le_abs_sub u c
  exact Set.mem_Ioo.mpr (abs_lt.mp (by linarith))

lemma mem_Ioo_of_le (u c R : ℝ) (h1 : |u - c| ≤ R) (h2 : |c| + R < 1) : u ∈ Ioo (-1 : ℝ) 1 := by
  have := abs_sub_abs_le_abs_sub u c
  exact Set.mem_Ioo.mpr (abs_lt.mp (by linarith))

lemma scaled_le_one (a R : ℤ) (h : |a| + R ≤ (2 : ℤ) ^ 24) :
    |(a : ℝ) / 2 ^ 24| + (R : ℝ) / 2 ^ 24 ≤ 1 := by
  have h' : |(a : ℝ)| + (R : ℝ) ≤ 2 ^ 24 := by exact_mod_cast h
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24), ← add_div,
    div_le_one (by norm_num)]
  exact h'

lemma scaled_lt_one (a R : ℤ) (h : |a| + R < (2 : ℤ) ^ 24) :
    |(a : ℝ) / 2 ^ 24| + (R : ℝ) / 2 ^ 24 < 1 := by
  have h' : |(a : ℝ)| + (R : ℝ) < 2 ^ 24 := by exact_mod_cast h
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24), ← add_div,
    div_lt_one (by norm_num)]
  exact h'

lemma ball_sub (c : Fin 22) : ball (ctrPt c) ((Rint c : ℝ) / 2 ^ 24) ⊆ squareΩ := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hr := abs_re_le_norm (z - ctrPt c)
  have hi := abs_im_le_norm (z - ctrPt c)
  have e1 : (z - ctrPt c).re = z.re - (cx c : ℝ) / 2 ^ 24 := rfl
  have e2 : (z - ctrPt c).im = z.im - (cy c : ℝ) / 2 ^ 24 := rfl
  rw [e1] at hr; rw [e2] at hi
  have hd := chkDisk_ok c
  exact ⟨mem_Ioo_of_lt _ _ _ (lt_of_le_of_lt hr hz) (scaled_le_one _ _ hd.2.2.1),
    mem_Ioo_of_lt _ _ _ (lt_of_le_of_lt hi hz) (scaled_le_one _ _ hd.2.2.2.1)⟩

lemma closedBall_sub (c : Fin 22) : closedBall (ctrPt c) ((Rrep c : ℝ) / 2 ^ 24) ⊆ squareΩ := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hr := abs_re_le_norm (z - ctrPt c)
  have hi := abs_im_le_norm (z - ctrPt c)
  have e1 : (z - ctrPt c).re = z.re - (cx c : ℝ) / 2 ^ 24 := rfl
  have e2 : (z - ctrPt c).im = z.im - (cy c : ℝ) / 2 ^ 24 := rfl
  rw [e1] at hr; rw [e2] at hi
  have hd := chkDisk_ok c
  exact ⟨mem_Ioo_of_le _ _ _ (le_trans hr hz) (scaled_lt_one _ _ hd.2.2.2.2.1),
    mem_Ioo_of_le _ _ _ (le_trans hi hz) (scaled_lt_one _ _ hd.2.2.2.2.2)⟩

lemma hDΩ (j : Fin 96) : ball (aM j) (RdM j) ⊆ squareΩ := ball_sub (cidx j)

/-! ### functional index `b = c·13 + n` (centre-major, `p = 12`) -/

noncomputable def ctrB (b : Fin 286) : ℂ := ctrPt ((b : ℕ) / 13)
def degB (b : Fin 286) : ℕ := (b : ℕ) % 13
noncomputable def RrB (b : Fin 286) : ℝ := (Rrep ((b : ℕ) / 13) : ℝ) / 2 ^ 24

def idxM (j : Fin 96) (n : Fin (12 + 1)) : Fin 286 :=
  ⟨(cidx j : ℕ) * 13 + n, by have := (cidx j).isLt; have := n.isLt; omega⟩

lemma hidx_c (j : Fin 96) (n : Fin (12 + 1)) : ctrB (idxM j n) = aM j := by
  have := n.isLt
  simp only [ctrB, idxM, aM]
  congr 1
  omega

lemma hidx_d (j : Fin 96) (n : Fin (12 + 1)) : degB (idxM j n) = n := by
  have := n.isLt
  simp only [degB, idxM]
  omega

lemma hRr (b : Fin 286) : 0 < RrB b := by
  have h := (chkDisk_ok ⟨(b : ℕ) / 13, by have := b.isLt; omega⟩).2.1
  have h' : (0 : ℝ) < (Rrep ((b : ℕ) / 13) : ℝ) := by exact_mod_cast h
  unfold RrB; positivity

lemma hRrΩ (b : Fin 286) : closedBall (ctrB b) (RrB b) ⊆ squareΩ :=
  closedBall_sub ⟨(b : ℕ) / 13, by have := b.isLt; omega⟩

/-! ### overlap bound `hρ` -/

lemma not_mem_ball_of_certDisj (i : Fin 12296) (c : Fin 22) (hd : certDisj i c) {x : ℂ}
    (hx : x ∈ triC i) : x ∉ ball (ctrPt c) ((Rint c : ℝ) / 2 ^ 24) := by
  have hem := chkEm_ok i
  have hR := (chkDisk_ok c).1
  have hx0 : dist x (vert i 0) ≤ (em i : ℝ) / 2 ^ 24 := by
    refine mem_closedBall.mp (triC_sub_closedBall i (vert i 0) _ (fun k => ?_) hx)
    rw [dist_eq_norm]
    unfold vert pt
    rw [mkI_sub]
    exact norm_mkI_le _ _ _ hem.1 (hem.2 k 0)
  have hv : ((Rint c + em i : ℤ) : ℝ) / 2 ^ 24 ≤ dist (vert i 0) (ctrPt c) := by
    rw [dist_eq_norm]
    unfold vert pt ctrPt
    rw [mkI_sub]
    exact le_norm_mkI _ _ _ (by linarith [hem.1]) (hd 0)
  push_cast at hv
  have htri := dist_triangle (vert i 0) x (ctrPt c)
  rw [mem_ball, not_lt]
  rw [dist_comm] at hx0
  linarith

lemma rho_le (i : Fin 12296) (x : ℂ) (hx : x ∈ triC i) :
    rho (fun j => ball (aM j) (RdM j))
      (fun j => ‖wM (parentN j)‖ * (1 + 1 / (1/128 : ℝ)) * (rM j / RdM j) ^ (2 * 12 + 4)) x
      ≤ 129 * (Esum i : ℝ) := by
  classical
  simp only [rho, Esum, Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hR : (0 : ℝ) < Rint (cidx j) := by exact_mod_cast (chkDisk_ok (cidx j)).1
  have hb := chkBall_ok j
  have hr2 : (0 : ℝ) ≤ r2 j := by exact_mod_cast hb.1
  have hwb : (0 : ℝ) ≤ wbar (parentN j) := by exact_mod_cast (chkWbar_ok (parentN j)).1
  have hnw := norm_w_le (parentN j)
  have hratio : (rM j / RdM j) ^ 28 = ((r2 j : ℝ) / (Rint (cidx j) : ℝ) ^ 2) ^ 14 := by
    have e : rM j / RdM j = √(r2 j : ℝ) / (Rint (cidx j) : ℝ) := by
      simp only [rM, RdM]; field_simp
    rw [e, show (28 : ℕ) = 2 * 14 by norm_num, pow_mul, div_pow, Real.sq_sqrt hr2]
  have ht : (0 : ℝ) ≤ ((r2 j : ℝ) / (Rint (cidx j) : ℝ) ^ 2) ^ 14 := by positivity
  by_cases hd : certDisj i (cidx j)
  · rw [if_pos hd, Set.indicator_apply,
      if_neg (show x ∉ ball (aM j) (RdM j) from not_mem_ball_of_certDisj i (cidx j) hd hx)]
    simp
  · rw [if_neg hd]
    push_cast
    have key : ‖wM (parentN j)‖ * (1 + 1 / (1/128 : ℝ)) * (rM j / RdM j) ^ 28
        ≤ 129 * ((wbar (parentN j) : ℝ) * ((r2 j : ℝ) / (Rint (cidx j) : ℝ) ^ 2) ^ 14) := by
      rw [hratio]; nlinarith [mul_le_mul_of_nonneg_right hnw ht]
    rw [Set.indicator_apply]
    split_ifs
    · exact key
    · exact mul_nonneg (by norm_num) (mul_nonneg hwb ht)

lemma cq_le (i : Fin 12296) : (cq i : ℝ) ≤ cT (3979/6250 : ℝ) wM pasM i := by
  unfold cq cT
  by_cases ha : act i = true
  · have hp : ¬ pasM i := by simp [pasM, ha]
    rw [if_pos ha, if_neg hp]; norm_num
  · have hp : pasM i := by simpa [pasM] using ha
    rw [if_neg ha, if_pos hp]; push_cast; linarith [norm_w_le i]

lemma hρ (i : Fin 12296) (x : ℂ) (hx : x ∈ Tm i) :
    rho (fun j => ball (aM j) (RdM j))
      (fun j => ‖wM (parentN j)‖ * (1 + 1 / (1/128 : ℝ)) * (rM j / RdM j) ^ (2 * 12 + 4)) x
      ≤ rEps sqf256 * cT (3979/6250 : ℝ) wM pasM i := by
  have h1 := rho_le i x hx.1
  have h2 : (129 : ℝ) * (Esum i : ℝ) ≤ rEps sqf256 * (cq i : ℝ) := by
    have h : (((1 + 1 / (1 / 128 : ℚ)) * Esum i : ℚ) : ℝ)
        ≤ ((((sqf256.epsn : ℚ) / (sqf256.epsd : ℚ)) * cq i : ℚ) : ℝ) := Rat.cast_le.mpr (chkRho_ok i)
    push_cast at h
    unfold rEps
    linarith
  have h3 := mul_le_mul_of_nonneg_left (cq_le i) (rEps_bounds sqf256 sqf256EpsOk).1
  linarith

end LbbFull.Sqf256M

namespace LbbFull

open LbbReliab Sqf256M

/-- **End-to-end certificate for the square, concrete mesh of `sqf_n256.npz`.**  All data/geometry
hypotheses (a) are discharged by the decided checks of `LbbFull.Sqf256Mesh`, except: `hcov` (the
closed triangles cover the square a.e.), `hm` (the piecewise affine multiplier `m256` is Lipschitz;
`m256 = 0` outside the square is proved, `hm0`), the scaling `sc` and the correctors `χ, γ` (not
contained in the npz).  (b) `hGram` and (c) `hQenc` remain as in `square_sqf256_kappa_le`. -/
theorem square_sqf256_kappa_le_mesh
    (hcov : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, triC i)
    (Lm : NNReal) (hm : LipschitzWith Lm m256)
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
  square_sqf256_kappa_le Tm hTm hTd (hTc_of_cover hcov) hTfr wM pasM hpas m256 Lm hm hm0 hm_aff
    Cm parentN hCm hCd hCpar hCcov aM rM RdM hr0 hrR hCball hDΩ 12 ctrB degB sc hsc idxM hidx_c hidx_d
    RrB hRr hRrΩ χ Lχ hχ hχ0 γ hρ hGram hQenc

/-- Conditional consequence for `β` (mesh version): if `β² = (1 - κ)/2`, then `β² ≥ (1 - κ₀)/2`. -/
theorem square_sqf256_beta_sq_mesh
    (hcov : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, triC i)
    (Lm : NNReal) (hm : LipschitzWith Lm m256)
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
        ≤ (fun k => realify c (Fin.cast sqf256_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf256_hn k))))
    (β : ℝ) (hβ : β ^ 2 = (1 - kappaOf squareΩ) / 2) :
    (1 - 3979/6250) / 2 ≤ β ^ 2 := by
  have h := square_sqf256_kappa_le_mesh hcov Lm hm sc hsc χ Lχ hχ hχ0 γ hGram hQenc
  rw [hβ]
  linarith

end LbbFull
