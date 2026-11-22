/-!
# Executable mesh checks (core Lean only; precompiled to native code)

`pairOk m i j` searches a two-step separating-line certificate for the closed triangles `i`, `j`
(candidate first directions: the two axes and the six edge normals of both triangles, each with
both orientations; second direction `0` or `±` the tangent).  Soundness is proved in
`LbbFull.Sqf64Cover` / `LbbFull.Sqf256Cover` from `LbbFull.MeshGen.pair_cert`.
-/

namespace LbbMeshExec

structure Mesh where
  tok : Array Int
  oPX : Nat
  oPY : Nat
  oTV : Nat
  nT : Nat

def Mesh.tvI (m : Mesh) (i k : Nat) : Int := m.tok[m.oTV + 3 * i + k]!
def Mesh.vx (m : Mesh) (i k : Nat) : Int := m.tok[m.oPX + (m.tvI i k).toNat]!
def Mesh.vy (m : Mesh) (i k : Nat) : Int := m.tok[m.oPY + (m.tvI i k).toNat]!

def all3 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2
def any3 (p : Nat → Bool) : Bool := p 0 || p 1 || p 2

/-- certificate conditions with explicit levels `c` (first line) and `c2` (second line) -/
def sepC (m : Mesh) (i j : Nat) (a b a2 b2 c c2 : Int) : Bool :=
  (a != 0 || b != 0) &&
  all3 (fun k => decide (a * m.vx i k + b * m.vy i k ≤ c)) &&
  all3 (fun k => decide (c ≤ a * m.vx j k + b * m.vy j k)) &&
  all3 (fun k => !(a * m.vx i k + b * m.vy i k == c) ||
    decide (a2 * m.vx i k + b2 * m.vy i k ≤ c2)) &&
  all3 (fun k => !(a * m.vx j k + b * m.vy j k == c) ||
    decide (c2 ≤ a2 * m.vx j k + b2 * m.vy j k)) &&
  (all3 (fun k => !((a * m.vx j k + b * m.vy j k == c) && (a2 * m.vx j k + b2 * m.vy j k == c2))) ||
   all3 (fun k => !((a * m.vx i k + b * m.vy i k == c) && (a2 * m.vx i k + b2 * m.vy i k == c2)) ||
      any3 (fun k' => m.tvI i k == m.tvI j k')))

def cOf (m : Mesh) (i : Nat) (a b : Int) : Int :=
  max (a * m.vx i 0 + b * m.vy i 0) (max (a * m.vx i 1 + b * m.vy i 1) (a * m.vx i 2 + b * m.vy i 2))

def c2Of (m : Mesh) (i : Nat) (a b a2 b2 : Int) : Int :=
  let c := cOf m i a b
  let l := fun k => a * m.vx i k + b * m.vy i k
  let l2 := fun k => a2 * m.vx i k + b2 * m.vy i k
  let k0 := if l 0 == c then 0 else if l 1 == c then 1 else 2
  let g := fun k => if l k == c then l2 k else l2 k0
  max (g 0) (max (g 1) (g 2))

def sepOk (m : Mesh) (i j : Nat) (a b a2 b2 : Int) : Bool :=
  sepC m i j a b a2 b2 (cOf m i a b) (c2Of m i a b a2 b2)

def tryDir (m : Mesh) (i j : Nat) (ab : Int × Int) : Bool :=
  [((0 : Int), (0 : Int)), (-ab.2, ab.1), (ab.2, -ab.1)].any (fun cd => sepOk m i j ab.1 ab.2 cd.1 cd.2)

def edgeN (m : Mesh) (t : Nat) : List (Int × Int) :=
  let ex := fun k k1 => m.vx t k1 - m.vx t k
  let ey := fun k k1 => m.vy t k1 - m.vy t k
  [(ey 0 1, -ex 0 1), (-ey 0 1, ex 0 1), (ey 1 2, -ex 1 2), (-ey 1 2, ex 1 2),
   (ey 2 0, -ex 2 0), (-ey 2 0, ex 2 0)]

def axisOk (m : Mesh) (i j : Nat) : Bool :=
  [((1 : Int), (0 : Int)), (-1, 0), (0, 1), (0, -1)].any (tryDir m i j)

def edgeOk (m : Mesh) (i j : Nat) : Bool := (edgeN m i ++ edgeN m j).any (tryDir m i j)

def pairOk (m : Mesh) (i j : Nat) : Bool := axisOk m i j || edgeOk m i j

/-- all unordered pairs `i < j < nT` -/
def allPairs (m : Mesh) : Bool :=
  (List.range m.nT).all (fun j => (List.range j).all (fun i => pairOk m i j))

end LbbMeshExec
