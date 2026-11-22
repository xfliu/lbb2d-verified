/-!
# Executable core of the Level-B checker, version 2 (core Lean only: `Int`, `Rat`, `Array`, `ByteArray`)

Compiled to native code (`precompileModules`), evaluated by `native_decide`.  The meaning of every
function used by `check` is fixed by the lemmas of `Lbbcheck/Checker.lean` (kernel-checked).  The parser
is not verified: by definition the certified matrices are those it returns.
-/
namespace LbbExec

abbrev Mat := Array (Array Int)

/-- `∑_{k<m} f k * g k` (zero factors skipped). -/
def dotAux (f g : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => if f k = 0 then dotAux f g k else dotAux f g k + f k * g k

/-- `∑_{k<m} f k`. -/
def sumAux (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumAux f k + f k

/-- entry `(i,j)` (0 outside the array). -/
@[inline] def get (A : Mat) (i j : Nat) : Int := (A[i]!)[j]!

/-- `acc + ∑_{k<m} a[k] * b[k]` with zero entries of `a` or `b` skipped (tail recursive). -/
def dotRow (a b : Array Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let x := a[k]!
    if x = 0 then dotRow a b k acc
    else
      let y := b[k]!
      if y = 0 then dotRow a b k acc else dotRow a b k (acc + x * y)

/-- transpose of the leading `n × n` block. -/
def transp (n : Nat) (A : Mat) : Mat :=
  Array.ofFn (n := n) fun j => Array.ofFn (n := n) fun i => get A i.1 j.1

/-- row `i` of `A Bᵀ`. -/
def rowABt (n : Nat) (A B : Mat) (i : Nat) : Array Int :=
  let a := A[i]!
  Array.ofFn (n := n) fun j => dotRow a (B[j.1]!) n 0

/-- `(A Bᵀ)_{ij} = ∑_k A_{ik} B_{jk}` (reference definition). -/
def mulABt (n : Nat) (A B : Mat) : Mat := Array.ofFn (n := n) fun i => rowABt n A B i.1

/-- fresh copy of a matrix (new objects; `-(-x) = x`).  Used so that each task works on objects it owns. -/
def dcopy (A : Mat) : Mat := A.map fun r => r.map fun x => -(-x)

/-- the product in `T` parallel tasks, each computing a block of `n / T + 1` rows;
if `cp`, each task first makes private copies of the operands. -/
def mulABtPar (cp : Bool) (T n : Nat) (A B : Mat) : Mat :=
  let T := max T 1
  let C := n / T + 1
  let parts : Array (Task Mat) := Array.ofFn (n := T) fun t =>
    Task.spawn fun _ =>
      let A' := if cp then dcopy A else A
      let B' := if cp then dcopy B else B
      Array.ofFn (n := C) fun r => if t.1 * C + r.1 < n then rowABt n A' B' (t.1 * C + r.1) else #[]
  Array.ofFn (n := n) fun i => ((parts[i.1 / C]!).get)[i.1 % C]!

/-- all `i < n` satisfy `p i`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

def maxBelow (n : Nat) (f : Nat → Int) : Int := (List.range n).foldl (fun m i => max m (f i)) 0

def iabs (x : Int) : Int := (Int.natAbs x : Int)

def rowAbs (A : Mat) (n i : Nat) : Int := sumAux (fun j => iabs (get A i j)) n
def colAbs (A : Mat) (n j : Nat) : Int := sumAux (fun i => iabs (get A i j)) n
def rowSum (A : Mat) (n i : Nat) : Int := sumAux (fun j => get A i j) n
def colSum (A : Mat) (n j : Nat) : Int := sumAux (fun i => get A i j) n
def sqSum (A : Mat) (n : Nat) : Int := sumAux (fun i => sumAux (fun j => get A i j * get A i j) n) n

/-- off-diagonal absolute row + column sum of row `i`. -/
def offAbs (A : Mat) (n i : Nat) : Int :=
  sumAux (fun j => if j = i then 0 else iabs (get A i j) + iabs (get A j i)) n
def gNum (Y : Mat) (n i : Nat) : Int := 2 * get Y i i + offAbs Y n i
def gDen (G : Mat) (n i : Nat) : Int := 2 * get G i i - offAbs G n i

/-- entry bound of `R - F Fᵀ` at the common scale `2^-S`. -/
def eR (Rm FF Rr : Mat) (p1 p2 p3 : Int) (i j : Nat) : Int :=
  iabs (get Rm i j * p1 - get FF i j * p2) + get Rr i j * p3
def sumE (Rm FF Rr : Mat) (p1 p2 p3 : Int) (n : Nat) : Int :=
  sumAux (fun i => sumAux (fun j => eR Rm FF Rr p1 p2 p3 i j * eR Rm FF Rr p1 p2 p3 i j) n) n

def gershOk (Y G : Mat) (n : Nat) (lm pa pb : Int) : Bool :=
  allBelow n fun i => decide (0 < gDen G n i) && decide (gNum Y n i * pa ≤ lm * gDen G n i * pb)

def boundOk (n : Nat) (f : Nat → Int) (q : Int) : Bool := allBelow n fun i => decide (f i ≤ q)

/-- certificate data. Real value of a matrix entry: `int / 2^s`. -/
structure Cert where
  n : Nat := 0
  k0n : Int := 0
  k0d : Int := 1
  epsn : Int := 0
  epsd : Int := 1
  dm : Int := 0
  ds : Nat := 0
  lm : Int := 0
  ls : Nat := 0
  sR : Nat := 0
  sRr : Nat := 0
  sQ : Nat := 0
  sQr : Nat := 0
  sF : Nat := 0
  sV : Nat := 0
  Rm : Mat := #[]
  Rr : Mat := #[]
  Qm : Mat := #[]
  Qr : Mat := #[]
  F : Mat := #[]
  V : Mat := #[]
deriving Inhabited

def dy (m : Int) (s : Nat) : Rat := (m : Rat) / ((2 : Rat) ^ s)

/-- the two scalar inequalities (hA), (hB) of `Lbb.final_step`, with `t = 2^-k`. -/
def finalOk (c : Cert) (qQi qEi F2 : Int) (k : Nat) : Bool :=
  let lam := dy c.lm c.ls
  let δ := dy c.dm c.ds
  let qQ := dy qQi c.sQ
  let qE := dy qEi c.sQr
  let f2 := dy F2 (2 * c.sF)
  let t : Rat := 1 / (2 : Rat) ^ k
  let eps : Rat := (c.epsn : Rat) / (c.epsd : Rat)
  decide (lam + δ * qQ * f2 / t + 2 * qE * f2 ≤ 1 - eps) &&
  decide (qQ * t + δ * qQ + 2 * qE * δ ≤ 1 - eps)

def checkWith (c : Cert) (FF Y G : Mat) : Bool :=
  let n := c.n
  let S := max c.sR (max (2 * c.sF) c.sRr)
  let sY := c.sQ + 2 * c.sF + 2 * c.sV
  let sG := 2 * c.sV
  let qQi := max (maxBelow n (rowAbs c.Qm n)) (maxBelow n (colAbs c.Qm n))
  let qEi := max (maxBelow n (rowSum c.Qr n)) (maxBelow n (colSum c.Qr n))
  let F2 := sqSum c.F n
  decide (0 < c.dm) && decide (0 ≤ c.lm) && decide (0 < c.epsd) && decide (0 ≤ qQi) && decide (0 ≤ qEi) &&
  decide (sumE c.Rm FF c.Rr (2 ^ (S - c.sR)) (2 ^ (S - 2 * c.sF)) (2 ^ (S - c.sRr)) n * 2 ^ (2 * c.ds)
          ≤ c.dm * c.dm * 2 ^ (2 * S)) &&
  gershOk Y G n c.lm (2 ^ (c.ls + sG)) (2 ^ sY) &&
  boundOk n (rowAbs c.Qm n) qQi && boundOk n (colAbs c.Qm n) qQi &&
  boundOk n (rowSum c.Qr n) qEi && boundOk n (colSum c.Qr n) qEi &&
  (List.range 64).any (finalOk c qQi qEi F2)

/-- the full decision: products `Wᵀ = V^T Fᵀ`, `F Fᵀ`, `Z = Qm W`, `Y = Wᵀ Z`, `G = Vᵀ V`, then `checkWith`.
(`mulABtPar cp T n A B` computes `A Bᵀ`; sparse operands are put first.) -/
def check (cp : Bool) (T : Nat) (c : Cert) : Bool :=
  let n := c.n
  let Vt := transp n c.V
  let Wt := mulABtPar cp T n Vt c.F
  let FF := mulABtPar cp T n c.F c.F
  let Z := mulABtPar cp T n c.Qm Wt
  let Y := mulABtPar cp T n Wt (transp n Z)
  let G := mulABtPar cp T n Vt Vt
  checkWith c FF Y G

/-! ## Byte-level parser (not verified; it *defines* the certified data) -/

def isWs (b : UInt8) : Bool := b == 32 || b == 10 || b == 9 || b == 13

partial def skipWs (s : ByteArray) (p : Nat) : Nat :=
  if p < s.size && isWs (s.get! p) then skipWs s (p + 1) else p

/-- next whitespace-delimited word (ASCII) -/
partial def word (s : ByteArray) (p : Nat) : String × Nat :=
  let p := skipWs s p
  let rec go (q : Nat) (acc : String) : String × Nat :=
    if q < s.size && !isWs (s.get! q) then go (q + 1) (acc.push (Char.ofNat (s.get! q).toNat)) else (acc, q)
  go p ""

/-- decimal natural number, digits read in blocks of 18 (small-integer arithmetic inside a block) -/
partial def natDigits (s : ByteArray) (p : Nat) : Option (Nat × Nat) :=
  let rec blk (q : Nat) (v : Nat) (len : Nat) : Nat × Nat × Nat :=
    if len < 18 && q < s.size && 48 ≤ s.get! q && s.get! q ≤ 57 then
      blk (q + 1) (v * 10 + (s.get! q - 48).toNat) (len + 1)
    else (q, v, len)
  let rec go (q : Nat) (acc : Nat) (any : Bool) : Option (Nat × Nat) :=
    let (q', v, len) := blk q 0 0
    if len = 0 then (if any then some (acc, q) else none)
    else go q' (acc * 10 ^ len + v) true
  go p 0 false

partial def int (s : ByteArray) (p : Nat) : Option (Int × Nat) := do
  let p := skipWs s p
  if p < s.size && s.get! p == 45 then
    let (v, q) ← natDigits s (p + 1)
    pure (-(v : Int), q)
  else
    let (v, q) ← natDigits s p
    pure ((v : Int), q)

def nat (s : ByteArray) (p : Nat) : Option (Nat × Nat) := do
  let (v, q) ← int s p
  if v < 0 then none else pure (v.toNat, q)

def expect (s : ByteArray) (p : Nat) (w : String) : Option Nat :=
  let (x, q) := word s p
  if x == w then some q else none

/-- `n` rows of `n` integers -/
partial def rows (s : ByteArray) (n : Nat) (p : Nat) : Option (Mat × Nat) := do
  let mut q := p
  let mut A : Mat := Array.mkEmpty n
  for _ in [0:n] do
    let mut r : Array Int := Array.mkEmpty n
    for _ in [0:n] do
      let (v, q') ← int s q
      r := r.push v
      q := q'
    A := A.push r
  pure (A, q)

/-- matrix block `name s` + n² integers -/
def mat (s : ByteArray) (n p : Nat) (name : String) : Option (Nat × Mat × Nat) := do
  let p ← expect s p name
  let (sc, p) ← nat s p
  let (A, p) ← rows s n p
  pure (sc, A, p)

/-- skip a matrix block without building it -/
partial def skipMat (s : ByteArray) (n p : Nat) (name : String) : Option Nat := do
  let p ← expect s p name
  let (_, p) ← nat s p
  let mut q := p
  for _ in [0:n*n] do
    let (_, q') := word s q
    q := q'
  pure q

/-- `key a b` lines (values discarded) -/
def scalars (s : ByteArray) (p : Nat) : List String → Option Nat
  | [] => some p
  | key :: ks => do
    let q ← expect s p key; let (_, q) ← int s q; let (_, q) ← int s q
    scalars s q ks

/-- verifier export (format LBBX1): header, `R_mid R_rad Q_mid Q_rad` used; its `F, V` and scalar
bounds are skipped.  Proposal (format LBBP1, untrusted): `delta`, `lambda1`, `F`, `V`. -/
def parse2 (ex pr : ByteArray) : Option Cert := do
  let p ← expect ex 0 "LBBX1"
  let p ← expect ex p "n"; let (n, p) ← nat ex p
  let p ← expect ex p "kappa0"; let (k0n, p) ← int ex p; let (k0d, p) ← int ex p
  let p ← expect ex p "eta"; let (_, p) ← int ex p; let (_, p) ← int ex p
  let p ← expect ex p "eps"; let (epsn, p) ← int ex p; let (epsd, p) ← int ex p
  let p1 ← scalars ex p ["delta", "lambda1", "q", "fnorm", "Lambda_up", "total"]
  let p2 ← expect ex p1 "certified"; let (_, p3) ← int ex p2
  let (sR, Rm, p) ← mat ex n p3 "R_mid"
  let (sRr, Rr, p) ← mat ex n p "R_rad"
  let (sQ, Qm, p) ← mat ex n p "Q_mid"
  let (sQr, Qr, p) ← mat ex n p "Q_rad"
  let p ← skipMat ex n p "F"
  let p ← skipMat ex n p "V"
  let _ ← expect ex p "END"
  let q ← expect pr 0 "LBBP1"
  let q ← expect pr q "n"; let (n2, q) ← nat pr q
  if n2 != n then none
  let q ← expect pr q "delta"; let (dm, q) ← int pr q; let (ds, q) ← nat pr q
  let q ← expect pr q "lambda1"; let (lm, q) ← int pr q; let (ls, q) ← nat pr q
  let (sF, F, q) ← mat pr n q "F"
  let (sV, V, q) ← mat pr n q "V"
  let _ ← expect pr q "END"
  pure { n, k0n, k0d, epsn, epsd, dm, ds, lm, ls, sR, sRr, sQ, sQr, sF, sV, Rm, Rr, Qm, Qr, F, V }

end LbbExec
