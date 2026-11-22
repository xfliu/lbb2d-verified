/-!
# Executable core of the Level-B checker (core Lean only: `Int`, `Rat`, `Array`)

Compiled to native code (`precompileModules`), evaluated by `native_decide`.  The meaning of every
function is fixed by the lemmas of `Lbbcheck/Checker.lean` (kernel-checked); correctness of the
*evaluation* relies on the Lean compiler and runtime (GMP integers), i.e. on `Lean.ofReduceBool`.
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

/-- transpose of the leading `n × n` block. -/
def transp (n : Nat) (A : Mat) : Mat :=
  Array.ofFn (n := n) fun j => Array.ofFn (n := n) fun i => get A i.1 j.1

/-- row `i` of `A Bᵀ`. -/
def rowABt (n : Nat) (A B : Mat) (i : Nat) : Array Int :=
  Array.ofFn (n := n) fun j => dotAux (fun k => get A i k) (fun k => get B j.1 k) n

/-- `(A Bᵀ)_{ij} = ∑_k A_{ik} B_{jk}` (reference definition). -/
def mulABt (n : Nat) (A B : Mat) : Mat := Array.ofFn (n := n) fun i => rowABt n A B i.1

/-- the same product, one task per row (parallel evaluation; logically `Task.get (Task.spawn f) = f ()`). -/
def mulABtPar (n : Nat) (A B : Mat) : Mat :=
  (Array.ofFn (n := n) fun i => Task.spawn fun _ => rowABt n A B i.1).map Task.get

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

/-- exported data of the final stage. Real value of a matrix entry: `int / 2^s`. -/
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
  let k := (c.ds + 2 * c.sF - (Nat.log2 c.dm.toNat + Nat.log2 F2.toNat)) / 2
  decide (0 < c.dm) && decide (0 ≤ c.lm) && decide (0 < c.epsd) && decide (0 ≤ qQi) && decide (0 ≤ qEi) &&
  decide (sumE c.Rm FF c.Rr (2 ^ (S - c.sR)) (2 ^ (S - 2 * c.sF)) (2 ^ (S - c.sRr)) n * 2 ^ (2 * c.ds)
          ≤ c.dm * c.dm * 2 ^ (2 * S)) &&
  gershOk Y G n c.lm (2 ^ (c.ls + sG)) (2 ^ sY) &&
  boundOk n (rowAbs c.Qm n) qQi && boundOk n (colAbs c.Qm n) qQi &&
  boundOk n (rowSum c.Qr n) qEi && boundOk n (colSum c.Qr n) qEi &&
  finalOk c qQi qEi F2 k

/-- the full decision: products `W = F V`, `F Fᵀ`, `Y = Wᵀ (Qm W)`, `G = Vᵀ V`, then `checkWith`. -/
def check (c : Cert) : Bool :=
  let n := c.n
  let Vt := transp n c.V
  let W := mulABtPar n c.F Vt
  let Wt := transp n W
  let FF := mulABtPar n c.F c.F
  let Z := mulABtPar n c.Qm Wt
  let Y := mulABtPar n Wt (transp n Z)
  let G := mulABtPar n Vt Vt
  checkWith c FF Y G

/-! ## Parser of the LBBX1 text format -/

/-- whitespace-separated tokens (ASCII input). -/
def tokens (s : String) : Array String := Id.run do
  let b := s.toUTF8
  let mut out : Array String := #[]
  let mut cur : String := ""
  for i in [0:b.size] do
    let ch := b[i]!
    if ch == 32 || ch == 10 || ch == 9 || ch == 13 then
      if cur != "" then
        out := out.push cur
        cur := ""
    else
      cur := cur.push (Char.ofNat ch.toNat)
  if cur != "" then out := out.push cur
  return out

def tokInt (toks : Array String) (p : Nat) : Option Int := (toks[p]!).toInt?
def tokNat (toks : Array String) (p : Nat) : Option Nat := (toks[p]!).toNat?

/-- matrix block `name s v_1 … v_{n²}` at position `p`: returns `(s, rows, next position)`. -/
def readMat (toks : Array String) (n p : Nat) (name : String) : Option (Nat × Mat × Nat) := do
  if toks[p]! != name then none
  let s ← tokNat toks (p + 1)
  if !((List.range (n * n)).all fun k => (tokInt toks (p + 2 + k)).isSome) then none
  let rows := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j =>
    (tokInt toks (p + 2 + i.1 * n + j.1)).getD 0
  pure (s, rows, p + 2 + n * n)

def expect (toks : Array String) (p : Nat) (w : String) : Option Unit :=
  if toks[p]! == w then some () else none

def parse (str : String) : Option Cert := do
  let t := tokens str
  expect t 0 "LBBX1"; expect t 1 "n"
  let n ← tokNat t 2
  expect t 3 "kappa0"; let k0n ← tokInt t 4; let k0d ← tokInt t 5
  expect t 6 "eta"
  expect t 9 "eps"; let epsn ← tokInt t 10; let epsd ← tokInt t 11
  expect t 12 "delta"; let dm ← tokInt t 13; let ds ← tokNat t 14
  expect t 15 "lambda1"; let lm ← tokInt t 16; let ls ← tokNat t 17
  expect t 18 "q"; expect t 21 "fnorm"; expect t 24 "Lambda_up"; expect t 27 "total"
  expect t 30 "certified"
  let (sR, Rm, p) ← readMat t n 32 "R_mid"
  let (sRr, Rr, p) ← readMat t n p "R_rad"
  let (sQ, Qm, p) ← readMat t n p "Q_mid"
  let (sQr, Qr, p) ← readMat t n p "Q_rad"
  let (sF, F, p) ← readMat t n p "F"
  let (sV, V, p) ← readMat t n p "V"
  expect t p "END"
  pure { n, k0n, k0d, epsn, epsd, dm, ds, lm, ls, sR, sRr, sQ, sQr, sF, sV, Rm, Rr, Qm, Qr, F, V }

end LbbExec
