import Mathlib
import Lbbcheck.CertSqf64Eval

/-!
# Mesh data of `sqf_n64.npz` (square, sqf64) as exact integers, and the decided checks

`data/sqf64_mesh.txt` is generated from `sqf_n64.npz` by `scripts/gen_sqf64_mesh.py` (exact rational
re-computation of the verifier's quantities: affine coefficients of the multiplier per triangle,
`wbar_T`, edge bounds `em_T`, cell radii `r²`).  It is read with `include_str` and parsed at run
time; every check below is decided by `native_decide` on the parsed tokens.
-/

open LbbExec LbbCheck

namespace LbbFull.Sqf64M

/-- whitespace separated integers -/
def parseInts (s : String) : Array Int :=
  (LbbExec.tokens s).foldl
    (fun acc t => match t.toInt? with | some v => acc.push v | none => acc) #[]

def meshStr : String := include_str "../data/sqf64_mesh.txt"

def tok : Array Int := parseInts meshStr

def oPX : ℕ := 0
def oPY : ℕ := 1565
def oTV : ℕ := 3130
def oACT : ℕ := 12370
def oALR : ℕ := 15450
def oALI : ℕ := 21610
def oBER : ℕ := 27770
def oBEI : ℕ := 33930
def oGAR : ℕ := 40090
def oGAI : ℕ := 46250
def oWB : ℕ := 52410
def oEM : ℕ := 58570
def oCP : ℕ := 61650
def oAS : ℕ := 61746
def oR2 : ℕ := 61842
def oCX : ℕ := 61938
def oCY : ℕ := 61960
def oRI : ℕ := 61982
def oRR : ℕ := 62004
def oMR : ℕ := 62026
def oMI : ℕ := 63591

def X (v : ℕ) : ℤ := tok[oPX + v]!
def Y (v : ℕ) : ℤ := tok[oPY + v]!
def tv (i k : ℕ) : ℕ := (tok[oTV + 3 * i + k]!).toNat
def act (i : ℕ) : Bool := tok[oACT + i]! == 1
def rat (o i : ℕ) : ℚ := (tok[o + 2 * i]! : ℚ) / (tok[o + 2 * i + 1]! : ℚ)
def alr (i : ℕ) : ℚ := rat oALR i
def ali (i : ℕ) : ℚ := rat oALI i
def ber (i : ℕ) : ℚ := rat oBER i
def bei (i : ℕ) : ℚ := rat oBEI i
def gar (i : ℕ) : ℚ := rat oGAR i
def gai (i : ℕ) : ℚ := rat oGAI i
def wbar (i : ℕ) : ℚ := rat oWB i
def em (i : ℕ) : ℤ := tok[oEM + i]!
def cpar (j : ℕ) : ℕ := (tok[oCP + j]!).toNat
def asg (j : ℕ) : ℕ := (tok[oAS + j]!).toNat
def r2 (j : ℕ) : ℤ := tok[oR2 + j]!
def cx (c : ℕ) : ℤ := tok[oCX + c]!
def cy (c : ℕ) : ℤ := tok[oCY + c]!
def Rint (c : ℕ) : ℤ := tok[oRI + c]!
def Rrep (c : ℕ) : ℤ := tok[oRR + c]!
def Mre (v : ℕ) : ℤ := tok[oMR + v]!
def Mim (v : ℕ) : ℤ := tok[oMI + v]!

/-- `2^24`: coordinates are `int / 2^24`, multiplier values `int / 2^44`. -/
def S24 : ℤ := 2 ^ 24

/-- cell `j` → its triangle, and its Taylor centre -/
def parentN (j : Fin 96) : Fin 3080 := Fin.ofNat 3080 (cpar j)
def cidx (j : Fin 96) : Fin 22 := Fin.ofNat 22 (asg j)

/-- Disjointness certificate of the verifier (A7): all vertices at distance `≥ R + em`. -/
def certDisj (i : Fin 3080) (c : ℕ) : Prop :=
  ∀ k : Fin 3, (Rint c + em i) ^ 2 ≤ (X (tv i k) - cx c) ^ 2 + (Y (tv i k) - cy c) ^ 2

instance (i : Fin 3080) (c : ℕ) : Decidable (certDisj i c) := by unfold certDisj; infer_instance

/-! ### Checks (decided) -/

/-- the affine coefficients interpolate the nodal values of `m` at the three vertices -/
def chkInterp : Prop := ∀ i : Fin 3080, ∀ k : Fin 3,
  alr i * (X (tv i k) : ℚ) / 2 ^ 24 - ali i * (Y (tv i k) : ℚ) / 2 ^ 24
    + ber i * (X (tv i k) : ℚ) / 2 ^ 24 + bei i * (Y (tv i k) : ℚ) / 2 ^ 24 + gar i
      = (Mre (tv i k) : ℚ) / 2 ^ 44 ∧
  alr i * (Y (tv i k) : ℚ) / 2 ^ 24 + ali i * (X (tv i k) : ℚ) / 2 ^ 24
    - ber i * (Y (tv i k) : ℚ) / 2 ^ 24 + bei i * (X (tv i k) : ℚ) / 2 ^ 24 + gai i
      = (Mim (tv i k) : ℚ) / 2 ^ 44

/-- passive (= not active) triangles: `|w_T|² < κ₀²`, `w_T = 1 - β_T` -/
def chkPas : Prop := ∀ i : Fin 3080, act i = false →
  (1 - ber i) ^ 2 + bei i ^ 2 < (15919 / 25000 : ℚ) ^ 2

/-- `wbar_T ≥ |w_T|` -/
def chkWbar : Prop := ∀ i : Fin 3080, 0 ≤ wbar i ∧ (1 - ber i) ^ 2 + bei i ^ 2 ≤ wbar i ^ 2

/-- cells: parents are active and in range, the parent map is injective and hits every active
triangle, centres in range -/
def chkCells : Prop :=
  (∀ j : Fin 96, cpar j < 3080 ∧ asg j < 22 ∧ act (parentN j) = true) ∧
  (∀ j j' : Fin 96, parentN j = parentN j' → j = j') ∧
  (∀ i : Fin 3080, act i = true → ∃ j : Fin 96, parentN j = i)

/-- cell vertices within `r_j` of the centre, `r_j < R`. -/
def chkBall : Prop := ∀ j : Fin 96, 0 ≤ r2 j ∧ r2 j < Rint (cidx j) ^ 2 ∧
  ∀ k : Fin 3, (X (tv (parentN j) k) - cx (cidx j)) ^ 2 + (Y (tv (parentN j) k) - cy (cidx j)) ^ 2
    ≤ r2 j

/-- disks inside the open square: `|c| + R ≤ 1` (Taylor disks), `|c| + R_rep < 1` (representers) -/
def chkDisk : Prop := ∀ c : Fin 22, 0 < Rint c ∧ 0 < Rrep c ∧
  |cx c| + Rint c ≤ S24 ∧ |cy c| + Rint c ≤ S24 ∧ |cx c| + Rrep c < S24 ∧ |cy c| + Rrep c < S24

/-- `em_T` bounds every edge length -/
def chkEm : Prop := ∀ i : Fin 3080, 0 ≤ em i ∧ ∀ k k' : Fin 3,
  (X (tv i k) - X (tv i k')) ^ 2 + (Y (tv i k) - Y (tv i k')) ^ 2 ≤ em i ^ 2

/-- `ρ₀(T_i)`-sum of the verifier (A7): cells whose Taylor disk is not certified disjoint from `T_i` -/
def Esum (i : Fin 3080) : ℚ := ∑ j : Fin 96, if certDisj i (cidx j) then (0 : ℚ) else
  wbar (parentN j) * ((r2 j : ℚ) / (Rint (cidx j) : ℚ) ^ 2) ^ 14

/-- `c_T` with `wbar` in place of `|w_T|` -/
def cq (i : Fin 3080) : ℚ := if act i = true then (15919 / 25000 : ℚ) else 15919 / 25000 - wbar i

/-- the overlap bound (verifier A7 + eps): `(1+1/η) ρ₀(T) ≤ eps · c_T` with the exported `eps` -/
def chkRho : Prop := ∀ i : Fin 3080,
  (1 + 1 / (1 / 256 : ℚ)) * Esum i ≤ ((sqf64.epsn : ℚ) / (sqf64.epsd : ℚ)) * cq i

/-- real and imaginary part of `α z + β z̄ + γ` at `z = (x + i y)/2^24` -/
def affRe (i : Fin 3080) (x y : ℤ) : ℚ :=
  alr i * (x : ℚ) / 2 ^ 24 - ali i * (y : ℚ) / 2 ^ 24 + ber i * (x : ℚ) / 2 ^ 24
    + bei i * (y : ℚ) / 2 ^ 24 + gar i
def affIm (i : Fin 3080) (x y : ℤ) : ℚ :=
  alr i * (y : ℚ) / 2 ^ 24 + ali i * (x : ℚ) / 2 ^ 24 - ber i * (y : ℚ) / 2 ^ 24
    + bei i * (x : ℚ) / 2 ^ 24 + gai i

/-- vertices lie in the closed square; at vertices on its boundary the affine piece vanishes -/
def chkBd : Prop := ∀ i : Fin 3080, ∀ k : Fin 3,
  |X (tv i k)| ≤ S24 ∧ |Y (tv i k)| ≤ S24 ∧
  ((|X (tv i k)| = S24 ∨ |Y (tv i k)| = S24) →
    affRe i (X (tv i k)) (Y (tv i k)) = 0 ∧ affIm i (X (tv i k)) (Y (tv i k)) = 0)

theorem chkInterp_ok : chkInterp := by unfold chkInterp; native_decide
theorem chkPas_ok : chkPas := by unfold chkPas; native_decide
theorem chkWbar_ok : chkWbar := by unfold chkWbar; native_decide
theorem chkCells_ok : chkCells := by unfold chkCells; native_decide
theorem chkBall_ok : chkBall := by unfold chkBall; native_decide
theorem chkDisk_ok : chkDisk := by unfold chkDisk; native_decide
theorem chkEm_ok : chkEm := by unfold chkEm; native_decide
theorem chkRho_ok : chkRho := by unfold chkRho; native_decide
theorem chkBd_ok : chkBd := by unfold chkBd; native_decide

end LbbFull.Sqf64M
