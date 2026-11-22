import Mathlib
import LbbReliab.Crit

/-!
# Realification `ℂ^N ≅ ℝ^(N+N)` and the real matrix of `Q`

Index convention (audit, (M3)/(M7)): `j = s N + a`, `s = 0` ↦ real part, `s = 1` ↦ imaginary part,
implemented through `finSumFinEquiv : Fin N ⊕ Fin N ≃ Fin (N + N)`.
-/

open Matrix Complex ComplexConjugate

namespace LbbReliab

noncomputable section

/-- Realification `ĉ` of `c ∈ ℂ^N`. -/
def realify {N : ℕ} (c : Fin N → ℂ) : Fin (N + N) → ℝ :=
  fun k => Sum.elim (fun a => (c a).re) (fun a => (c a).im) (finSumFinEquiv.symm k)

/-- Inverse of `realify`. -/
def complexify {N : ℕ} (x : Fin (N + N) → ℝ) : Fin N → ℂ :=
  fun a => ⟨x (finSumFinEquiv (Sum.inl a)), x (finSumFinEquiv (Sum.inr a))⟩

@[simp] lemma realify_inl {N : ℕ} (c : Fin N → ℂ) (a : Fin N) :
    realify c (finSumFinEquiv (Sum.inl a)) = (c a).re := by
  unfold realify; rw [Equiv.symm_apply_apply]; rfl

@[simp] lemma realify_inr {N : ℕ} (c : Fin N → ℂ) (a : Fin N) :
    realify c (finSumFinEquiv (Sum.inr a)) = (c a).im := by
  unfold realify; rw [Equiv.symm_apply_apply]; rfl

lemma realify_complexify {N : ℕ} (x : Fin (N + N) → ℝ) : realify (complexify x) = x := by
  funext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  cases s with
  | inl a => rw [realify_inl]; rfl
  | inr a => rw [realify_inr]; rfl

lemma sum_fin_add {N : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin (N + N) → M) :
    ∑ k, g k = ∑ a, g (finSumFinEquiv (Sum.inl a)) + ∑ a, g (finSumFinEquiv (Sum.inr a)) := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]

/-- `ŷ ⬝ ĉ = Re (y* c)`. -/
lemma dot_realify {N : ℕ} (y c : Fin N → ℂ) :
    realify y ⬝ᵥ realify c = ∑ a, (conj (y a) * c a).re := by
  unfold dotProduct
  rw [sum_fin_add]
  simp only [realify_inl, realify_inr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The real `2N × 2N` matrix of the form `c ↦ Re(cᵀ S c) + Re(c* H c)`:
`[[S₁+H₁, -(S₂+H₂)], [H₂-S₂, H₁-S₁]]` (audit (M7)). -/
def MQofSH {N : ℕ} (S H : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  Matrix.of fun k l =>
    match finSumFinEquiv.symm k, finSumFinEquiv.symm l with
    | Sum.inl a, Sum.inl b => (S a b).re + (H a b).re
    | Sum.inl a, Sum.inr b => -(S a b).im - (H a b).im
    | Sum.inr a, Sum.inl b => (H a b).im - (S a b).im
    | Sum.inr a, Sum.inr b => (H a b).re - (S a b).re

/-- The quadratic form `Q_{S,H}(c) = Re(Σ c_a c_b S_ab) + Re(Σ c̄_a c_b H_ab)`. -/
def QSH {N : ℕ} (S H : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) : ℝ :=
  (∑ a, ∑ b, c a * c b * S a b).re + (∑ a, ∑ b, conj (c a) * c b * H a b).re

theorem QSH_eq {N : ℕ} (S H : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) :
    QSH S H c = realify c ⬝ᵥ (MQofSH S H *ᵥ realify c) := by
  have lhs : QSH S H c = ∑ a, ∑ b, ((c a * c b * S a b).re + (conj (c a) * c b * H a b).re) := by
    simp only [QSH, Complex.re_sum, ← Finset.sum_add_distrib]
  have rhs : realify c ⬝ᵥ (MQofSH S H *ᵥ realify c) =
      ∑ a, ∑ b, ((c a).re * ((S a b).re + (H a b).re) * (c b).re
        + (c a).re * (-(S a b).im - (H a b).im) * (c b).im
        + (c a).im * ((H a b).im - (S a b).im) * (c b).re
        + (c a).im * ((H a b).re - (S a b).re) * (c b).im) := by
    simp only [dotProduct, mulVec]
    rw [sum_fin_add]
    simp only [sum_fin_add, realify_inl, realify_inr, MQofSH, Matrix.of_apply,
      Equiv.symm_apply_apply, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Bilinear evaluation `Σ_a Σ_b G_ab M_ab`. -/
def bil {N : ℕ} (G M : Matrix (Fin N) (Fin N) ℂ) : ℂ := ∑ a, ∑ b, G a b * M a b

lemma bil_sum {N : ℕ} {K : Type*} (s : Finset K) (G : Matrix (Fin N) (Fin N) ℂ)
    (M : K → Matrix (Fin N) (Fin N) ℂ) :
    bil G (∑ k ∈ s, M k) = ∑ k ∈ s, bil G (M k) := by
  unfold bil
  simp only [Matrix.sum_apply, Finset.mul_sum]
  calc ∑ a, ∑ b, ∑ k ∈ s, G a b * M k a b = ∑ a, ∑ k ∈ s, ∑ b, G a b * M k a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Single-entry matrix. -/
def single' {N : ℕ} (i j : Fin N) (x : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if a = i ∧ b = j then x else 0

lemma bil_single {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (x : ℂ) :
    bil G (single' i j x) = G i j * x := by
  unfold bil single'
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma QSH_bil {N : ℕ} (S H : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) :
    QSH S H c = (bil (Matrix.of fun a b => c a * c b) S).re
      + (bil (Matrix.of fun a b => conj (c a) * c b) H).re := by
  simp [QSH, bil]

end

end LbbReliab
