import Mathlib

/-!
# General mesh lemmas (no data)

* `lipschitzWith_of_closed_cover`: a function that is `L`-Lipschitz on each set of a finite closed
  cover of `ℂ` is `L`-Lipschitz (chaining along segments; no convexity of the pieces needed).
* `pair_cert`: two-step separating-line certificate for two convex hulls: their intersection is
  Lebesgue-null and contained in the hulls of the "face" vertex sets (gives conformity).
* `cover_of_area`: triangles in `[-1,1]²` with pairwise null intersections and `∑ |cross| ≥ 8`
  (i.e. total area `≥ 4`) cover the open square everywhere.
-/

open MeasureTheory Metric Set Function

namespace LbbFull.MeshGen

/-! ### 1. Lipschitz from a finite closed cover -/

theorem dist_le_of_closed_cover_Icc {E : Type*} [PseudoMetricSpace E] {ι : Type*} [DecidableEq ι]
    (I : ι → Set ℝ) (hI : ∀ k, IsClosed (I k)) (g : ℝ → E) (C : ℝ)
    (hg : ∀ k, ∀ s ∈ I k, ∀ t ∈ I k, dist (g s) (g t) ≤ C * |s - t|) (F : Finset ι) :
    ∀ a b : ℝ, a ≤ b → Icc a b ⊆ ⋃ k ∈ F, I k → dist (g a) (g b) ≤ C * (b - a) := by
  refine Finset.strongInduction (p := fun F => ∀ a b : ℝ, a ≤ b → Icc a b ⊆ ⋃ k ∈ F, I k →
    dist (g a) (g b) ≤ C * (b - a)) (fun F ih => ?_) F
  intro a b hab hcov
  obtain ⟨k, hkF, hbk⟩ : ∃ k ∈ F, b ∈ I k := by
    have hb := hcov ⟨hab, le_rfl⟩
    simp only [mem_iUnion, exists_prop] at hb
    exact hb
  have hSne : (I k ∩ Icc a b).Nonempty := ⟨b, hbk, hab, le_rfl⟩
  have hSbdd : BddBelow (I k ∩ Icc a b) := ⟨a, fun x hx => hx.2.1⟩
  have hSc : IsClosed (I k ∩ Icc a b) := (hI k).inter isClosed_Icc
  obtain ⟨a', ha'S, hlow⟩ : ∃ a', a' ∈ I k ∩ Icc a b ∧ ∀ t ∈ I k ∩ Icc a b, a' ≤ t :=
    ⟨sInf (I k ∩ Icc a b), hSc.csInf_mem hSne hSbdd, fun t ht => csInf_le hSbdd ht⟩
  have hstep : dist (g a') (g b) ≤ C * (b - a') := by
    have h := hg k a' ha'S.1 b hbk
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha'S.2.2)] at h
  rcases eq_or_lt_of_le ha'S.2.1 with h | h
  · rw [h]; exact hstep
  · have hsub : Icc a a' ⊆ ⋃ j ∈ F.erase k, I j := by
      have hclosed : IsClosed (⋃ j ∈ F.erase k, I j) := isClosed_biUnion_finset (fun j _ => hI j)
      have hIco : Ico a a' ⊆ ⋃ j ∈ F.erase k, I j := by
        intro t ht
        have htab : t ∈ Icc a b := ⟨ht.1, ht.2.le.trans ha'S.2.2⟩
        have ht' := hcov htab
        simp only [mem_iUnion, exists_prop] at ht'
        obtain ⟨j, hjF, htj⟩ := ht'
        have hjk : j ≠ k := by
          rintro rfl
          exact absurd (hlow t ⟨htj, htab⟩) (not_le.mpr ht.2)
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, hjF⟩, htj⟩
      rw [← closure_Ico h.ne]
      exact closure_minimal hIco hclosed
    have h1 := ih (F.erase k) (Finset.erase_ssubset hkF) a a' h.le hsub
    calc dist (g a) (g b) ≤ dist (g a) (g a') + dist (g a') (g b) := dist_triangle _ _ _
      _ ≤ C * (a' - a) + C * (b - a') := add_le_add h1 hstep
      _ = C * (b - a) := by ring

/-- **Piecewise Lipschitz ⇒ Lipschitz** for a finite closed cover of `ℂ`. -/
theorem lipschitzWith_of_closed_cover {F : Type*} [PseudoMetricSpace F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : ι → Set ℂ) (hK : ∀ k, IsClosed (K k)) (hcov : ∀ x, ∃ k, x ∈ K k)
    (f : ℂ → F) (L : NNReal) (hf : ∀ k, LipschitzOnWith L f (K k)) : LipschitzWith L f := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  let p : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)
  have hp : Continuous p := by fun_prop
  have hdp : ∀ s t, dist (p s) (p t) = |s - t| * dist w z := by
    intro s t
    rw [dist_eq_norm, dist_eq_norm]
    have : p s - p t = ((s - t : ℝ) : ℂ) * (w - z) := by simp only [p]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have key := dist_le_of_closed_cover_Icc (fun k => p ⁻¹' K k) (fun k => (hK k).preimage hp)
    (f ∘ p) (L * dist w z) (fun k s hs t ht => by
      have h := (hf k).dist_le_mul (p s) hs (p t) ht
      rw [hdp] at h
      exact h.trans_eq (by ring)) Finset.univ 0 1 zero_le_one (fun t _ => by
        obtain ⟨k, hk⟩ := hcov (p t)
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_univ _, hk⟩)
  have h0 : p 0 = z := by simp [p]
  have h1 : p 1 = w := by simp [p]
  simp only [comp_apply, h0, h1, sub_zero, mul_one] at key
  rw [dist_comm w z] at key
  exact key

/-! ### 2. Lines, faces, separation certificates -/

/-- `a·re + b·im` -/
def lin (a b : ℝ) (x : ℂ) : ℝ := a * x.re + b * x.im

lemma lin_comb (a b : ℝ) (x y : ℂ) (s t : ℝ) :
    lin a b (s • x + t • y) = s * lin a b x + t * lin a b y := by
  simp only [lin, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

lemma hull_sub_halfspace {P : Set ℂ} {a b c : ℝ} (h : ∀ p ∈ P, lin a b p ≤ c) :
    convexHull ℝ P ⊆ {x | lin a b x ≤ c} := by
  refine convexHull_min h ?_
  intro x hx y hy s t hs ht hst
  simp only [mem_setOf_eq, lin_comb] at *
  have hsc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

lemma face_sub {P : Set ℂ} {a b c : ℝ} (h : ∀ p ∈ P, lin a b p ≤ c) :
    convexHull ℝ P ∩ {x | c ≤ lin a b x} ⊆ convexHull ℝ {p ∈ P | lin a b p = c} := by
  let H := convexHull ℝ {p ∈ P | lin a b p = c}
  let K : Set ℂ := {x | lin a b x ≤ c ∧ (lin a b x = c → x ∈ H)}
  have hK : Convex ℝ K := by
    intro x hx y hy s t hs ht hst
    have hx1 := hx.1
    have hy1 := hy.1
    have hsc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    refine ⟨?_, fun he => ?_⟩
    · rw [lin_comb]
      nlinarith [mul_le_mul_of_nonneg_left hx1 hs, mul_le_mul_of_nonneg_left hy1 ht]
    · rw [lin_comb] at he
      by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        rw [hs0, ht1, zero_smul, one_smul, zero_add]
        exact hy.2 (by rw [hs0, ht1] at he; linarith)
      by_cases ht0 : t = 0
      · have hs1 : s = 1 := by linarith
        rw [ht0, hs1, zero_smul, one_smul, add_zero]
        exact hx.2 (by rw [ht0, hs1] at he; linarith)
      have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hxe : lin a b x = c := by
        nlinarith [mul_nonneg hsp.le (sub_nonneg.mpr hx1), mul_nonneg htp.le (sub_nonneg.mpr hy1)]
      have hye : lin a b y = c := by
        nlinarith [mul_nonneg hsp.le (sub_nonneg.mpr hx1), mul_nonneg htp.le (sub_nonneg.mpr hy1)]
      exact (convex_convexHull ℝ _) (hx.2 hxe) (hy.2 hye) hs ht hst
  have hPK : P ⊆ K := fun p hp => ⟨h p hp, fun he => subset_convexHull ℝ _ ⟨hp, he⟩⟩
  rintro x ⟨hx, hcx⟩
  have hxK := convexHull_min hPK hK hx
  exact hxK.2 (le_antisymm hxK.1 hcx)

lemma inter_sub_faces {P Q : Set ℂ} {a b c : ℝ} (hP : ∀ p ∈ P, lin a b p ≤ c)
    (hQ : ∀ q ∈ Q, c ≤ lin a b q) :
    convexHull ℝ P ∩ convexHull ℝ Q ⊆
      convexHull ℝ {p ∈ P | lin a b p = c} ∩ convexHull ℝ {q ∈ Q | lin a b q = c} := by
  rintro x ⟨hxP, hxQ⟩
  have h1 : lin a b x ≤ c := hull_sub_halfspace hP hxP
  have hQ' : ∀ q ∈ Q, lin (-a) (-b) q ≤ -c := fun q hq => by
    have := hQ q hq; simp only [lin] at *; linarith
  have h2 : lin (-a) (-b) x ≤ -c := hull_sub_halfspace hQ' hxQ
  have h2' : c ≤ lin a b x := by simp only [lin] at *; linarith
  refine ⟨face_sub hP ⟨hxP, h2'⟩, ?_⟩
  have h3 : -c ≤ lin (-a) (-b) x := by simp only [lin] at *; linarith
  have h4 := face_sub hQ' ⟨hxQ, h3⟩
  have hset : {q ∈ Q | lin (-a) (-b) q = -c} = {q ∈ Q | lin a b q = c} := by
    ext q; simp only [mem_setOf_eq, lin]; constructor <;> rintro ⟨hq, he⟩ <;> exact ⟨hq, by linarith⟩
  rwa [hset] at h4

/-- the linear functional `a·re + b·im` -/
noncomputable def linL (a b : ℝ) : ℂ →ₗ[ℝ] ℝ := a • Complex.reLm + b • Complex.imLm

lemma linL_apply (a b : ℝ) (x : ℂ) : linL a b x = lin a b x := by
  simp [linL, lin]

/-- subsets of a line are Lebesgue-null -/
lemma volume_sub_line {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {S : Set ℂ}
    (hS : ∀ x ∈ S, lin a b x = c) : volume S = 0 := by
  rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · simp [h]
  have hker : LinearMap.ker (linL a b) ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h0
    have h1 := LinearMap.congr_fun h0 1
    have h2 := LinearMap.congr_fun h0 Complex.I
    simp [linL] at h1 h2
    rcases hab with h | h
    · exact h h1
    · exact h h2
  have hsub : S ⊆ (fun y => p + y) '' (LinearMap.ker (linL a b) : Set ℂ) := by
    intro x hx
    refine ⟨x - p, ?_, by simp⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, linL_apply, hS x hx, hS p hp, sub_self]
  refine measure_mono_null hsub ?_
  rw [Set.image_add_left, measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hker

/-- **Two-step separation certificate** for convex hulls of `P` and `Q`. -/
theorem pair_cert {P Q : Set ℂ} {a b c a2 b2 c2 : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hP : ∀ p ∈ P, lin a b p ≤ c) (hQ : ∀ q ∈ Q, c ≤ lin a b q)
    (hP2 : ∀ p ∈ P, lin a b p = c → lin a2 b2 p ≤ c2)
    (hQ2 : ∀ q ∈ Q, lin a b q = c → c2 ≤ lin a2 b2 q) :
    volume (convexHull ℝ P ∩ convexHull ℝ Q) = 0 ∧
    convexHull ℝ P ∩ convexHull ℝ Q ⊆
      convexHull ℝ {p ∈ P | lin a b p = c ∧ lin a2 b2 p = c2} ∩
        convexHull ℝ {q ∈ Q | lin a b q = c ∧ lin a2 b2 q = c2} := by
  refine ⟨volume_sub_line hab (fun x hx => le_antisymm (hull_sub_halfspace hP hx.1) ?_), ?_⟩
  · have hQ' : ∀ q ∈ Q, lin (-a) (-b) q ≤ -c := fun q hq => by
      have := hQ q hq; simp only [lin] at *; linarith
    have := hull_sub_halfspace hQ' hx.2
    simp only [mem_setOf_eq, lin] at *; linarith
  · intro x hx
    have h1 := inter_sub_faces hP hQ hx
    have h2 := inter_sub_faces (P := {p ∈ P | lin a b p = c}) (Q := {q ∈ Q | lin a b q = c})
      (a := a2) (b := b2) (c := c2) (fun p hp => hP2 p hp.1 hp.2) (fun q hq => hQ2 q hq.1 hq.2) h1
    have e1 : {p ∈ {p ∈ P | lin a b p = c} | lin a2 b2 p = c2} =
        {p ∈ P | lin a b p = c ∧ lin a2 b2 p = c2} := by ext; simp [and_assoc]
    have e2 : {q ∈ {q ∈ Q | lin a b q = c} | lin a2 b2 q = c2} =
        {q ∈ Q | lin a b q = c ∧ lin a2 b2 q = c2} := by ext; simp [and_assoc]
    rwa [e1, e2] at h2

/-- functions preserving affine combinations -/
def AffC (f : ℂ → ℂ) : Prop :=
  ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → f (s • x + t • y) = (s : ℂ) * f x + (t : ℂ) * f y

lemma eq_on_hull {f g : ℂ → ℂ} (hf : AffC f) (hg : AffC g) {P : Set ℂ} (h : ∀ p ∈ P, f p = g p) :
    ∀ x ∈ convexHull ℝ P, f x = g x := by
  have hK : Convex ℝ {x | f x = g x} := by
    intro x hx y hy s t _ _ hst
    simp only [mem_setOf_eq] at *
    rw [hf x y s t hst, hg x y s t hst, hx, hy]
  exact fun x hx => convexHull_min (fun p hp => h p hp) hK hx

/-! ### 3. Area and cover of the square -/

/-- the open square `(-1,1)²` -/
def sqO : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1 : ℝ) 1 ∧ z.im ∈ Ioo (-1 : ℝ) 1}

lemma isOpen_sqO : IsOpen sqO :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- the reference triangle `{x, y ≥ 0, x + y ≤ 1}` -/
def Δ0 : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

lemma volume_Δ0_ne_top : volume Δ0 ≠ ⊤ := by
  refine (Bornology.IsBounded.measure_lt_top ?_).ne
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
  intro z ⟨h1, h2, h3⟩
  rw [mem_closedBall, dist_zero_right]
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h1, abs_of_nonneg h2] at this
  linarith

/-- `z ↦ re z · u + im z · v` -/
noncomputable def linC (u v : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  Complex.reLm.smulRight u + Complex.imLm.smulRight v

lemma linC_apply (u v z : ℂ) : linC u v z = (z.re : ℂ) * u + (z.im : ℂ) * v := by
  simp [linC, Complex.real_smul]

lemma det_linC (u v : ℂ) : LinearMap.det (linC u v) = u.re * v.im - u.im * v.re := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, linC_apply]
  ring

lemma vol_affine_image (p u v : ℂ) :
    volume ((fun z => p + linC u v z) '' Δ0) =
      ENNReal.ofReal |u.re * v.im - u.im * v.re| * volume Δ0 := by
  have : (fun z => p + linC u v z) '' Δ0 = (fun y => p + y) '' (linC u v '' Δ0) := by
    rw [Set.image_image]
  rw [this, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, det_linC]

/-- cross product of the edge vectors (twice the signed area) -/
def cross3 (v : Fin 3 → ℂ) : ℝ :=
  (v 1 - v 0).re * (v 2 - v 0).im - (v 1 - v 0).im * (v 2 - v 0).re

lemma image_sub_hull (v : Fin 3 → ℂ) :
    (fun z => v 0 + linC (v 1 - v 0) (v 2 - v 0) z) '' Δ0 ⊆ convexHull ℝ (range v) := by
  rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
  have key := (convex_convexHull ℝ (range v)).sum_mem (t := Finset.univ)
    (w := ![1 - z.re - z.im, z.re, z.im]) (z := v) ?_ ?_ ?_
  · convert key using 1
    simp only [Fin.sum_univ_three, linC_apply, Complex.real_smul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  · intro i _
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i _; exact subset_convexHull ℝ _ (mem_range_self i)

/-- the closed square as two reference-triangle images -/
noncomputable def A1 (z : ℂ) : ℂ := (⟨-1, -1⟩ : ℂ) + linC ⟨2, 0⟩ ⟨2, 2⟩ z
noncomputable def A2 (z : ℂ) : ℂ := (⟨-1, -1⟩ : ℂ) + linC ⟨2, 2⟩ ⟨0, 2⟩ z

lemma closedSq_sub (z : ℂ) (hx : |z.re| ≤ 1) (hy : |z.im| ≤ 1) : z ∈ A1 '' Δ0 ∪ A2 '' Δ0 := by
  rw [abs_le] at hx hy
  rcases le_total z.im z.re with h | h
  · left
    refine ⟨⟨(z.re - z.im) / 2, (z.im + 1) / 2⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · show 0 ≤ (z.re - z.im) / 2; linarith
    · show 0 ≤ (z.im + 1) / 2; linarith
    · show (z.re - z.im) / 2 + (z.im + 1) / 2 ≤ 1; linarith
    · apply Complex.ext <;> simp [A1, linC_apply] <;> ring
  · right
    refine ⟨⟨(z.re + 1) / 2, (z.im - z.re) / 2⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · show 0 ≤ (z.re + 1) / 2; linarith
    · show 0 ≤ (z.im - z.re) / 2; linarith
    · show (z.re + 1) / 2 + (z.im - z.re) / 2 ≤ 1; linarith
    · apply Complex.ext <;> simp [A2, linC_apply] <;> ring

lemma vol_A1 : volume (A1 '' Δ0) = ENNReal.ofReal 4 * volume Δ0 := by
  have := vol_affine_image (⟨-1, -1⟩ : ℂ) ⟨2, 0⟩ ⟨2, 2⟩
  rw [show A1 = fun z => (⟨-1, -1⟩ : ℂ) + linC ⟨2, 0⟩ ⟨2, 2⟩ z from rfl, this]
  norm_num

lemma vol_A2 : volume (A2 '' Δ0) = ENNReal.ofReal 4 * volume Δ0 := by
  have := vol_affine_image (⟨-1, -1⟩ : ℂ) ⟨2, 2⟩ ⟨0, 2⟩
  rw [show A2 = fun z => (⟨-1, -1⟩ : ℂ) + linC ⟨2, 2⟩ ⟨0, 2⟩ z from rfl, this]
  norm_num

lemma convex_closedSq : Convex ℝ {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_setOf_eq, abs_le, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] at *
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- **Cover theorem.** -/
theorem cover_of_area {ι : Type*} [Fintype ι] (v : ι → Fin 3 → ℂ)
    (hsq : ∀ i k, |(v i k).re| ≤ 1 ∧ |(v i k).im| ≤ 1)
    (hnull : ∀ i j, i ≠ j →
      volume (convexHull ℝ (range (v i)) ∩ convexHull ℝ (range (v j))) = 0)
    (harea : 8 ≤ ∑ i, |cross3 (v i)|) :
    sqO ⊆ ⋃ i, convexHull ℝ (range (v i)) := by
  classical
  set U := ⋃ i, convexHull ℝ (range (v i)) with hUdef
  set S := A1 '' Δ0 ∪ A2 '' Δ0 with hSdef
  have hUc : IsClosed U :=
    isClosed_iUnion_of_finite (fun i => (finite_range (v i)).isClosed_convexHull ℝ)
  have hUS : U ⊆ S := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hK : convexHull ℝ (range (v i)) ⊆ {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} :=
      convexHull_min (by rintro _ ⟨k, rfl⟩; exact hsq i k) convex_closedSq
    exact closedSq_sub x (hK hi).1 (hK hi).2
  have hS_le : volume S ≤ ENNReal.ofReal 8 * volume Δ0 := by
    calc volume S ≤ volume (A1 '' Δ0) + volume (A2 '' Δ0) := measure_union_le _ _
      _ = ENNReal.ofReal 8 * volume Δ0 := by
        rw [vol_A1, vol_A2, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have hU_ge : ENNReal.ofReal 8 * volume Δ0 ≤ volume U := by
    have h1 : volume U = ∑ i, volume (convexHull ℝ (range (v i))) := by
      rw [hUdef, measure_iUnion₀ ?_ ?_, tsum_fintype]
      · intro i j hij; exact hnull i j hij
      · intro i
        exact ((finite_range (v i)).isClosed_convexHull ℝ).measurableSet.nullMeasurableSet
    have h2 : ∀ i, ENNReal.ofReal |cross3 (v i)| * volume Δ0 ≤
        volume (convexHull ℝ (range (v i))) := by
      intro i
      have := measure_mono (μ := volume) (image_sub_hull (v i))
      rwa [vol_affine_image] at this
    calc ENNReal.ofReal 8 * volume Δ0
        ≤ ENNReal.ofReal (∑ i, |cross3 (v i)|) * volume Δ0 := by
          gcongr
      _ = ∑ i, ENNReal.ofReal |cross3 (v i)| * volume Δ0 := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), Finset.sum_mul]
      _ ≤ ∑ i, volume (convexHull ℝ (range (v i))) := Finset.sum_le_sum (fun i _ => h2 i)
      _ = volume U := h1.symm
  have hUfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_Δ0_ne_top)
      ((measure_mono hUS).trans hS_le)
  have hSU : volume (S \ U) = 0 := by
    rw [measure_sdiff hUS hUc.measurableSet.nullMeasurableSet hUfin]
    exact tsub_eq_zero_of_le (hS_le.trans hU_ge)
  have hsqS : sqO ⊆ S := fun z hz =>
    closedSq_sub z (abs_le.mpr ⟨hz.1.1.le, hz.1.2.le⟩) (abs_le.mpr ⟨hz.2.1.le, hz.2.2.le⟩)
  have h0 : volume (sqO \ U) = 0 :=
    measure_mono_null (show sqO \ U ⊆ S \ U from fun x hx => ⟨hsqS hx.1, hx.2⟩) hSU
  have hempty := ((isOpen_sqO.sdiff hUc).measure_eq_zero_iff volume).mp h0
  intro x hx
  by_contra hxU
  have : x ∈ sqO \ U := ⟨hx, hxU⟩
  rw [hempty] at this
  exact this

end LbbFull.MeshGen
