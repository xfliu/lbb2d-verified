import LbbExec

/-! Executable core of Level C (core Lean only; precompiled). Meaning fixed in `Lbbcheck/Poly3.lean`. -/
namespace Poly3

abbrev Term := Nat × Nat × Nat × Rat

abbrev P := List Term

def negT (t : Term) : Term := (t.1, t.2.1, t.2.2.1, -t.2.2.2)

def negP (p : P) : P := p.map negT

def dT (i : Fin 3) (t : Term) : Term :=
  match i with
  | 0 => (t.1 - 1, t.2.1, t.2.2.1, t.2.2.2 * t.1)
  | 1 => (t.1, t.2.1 - 1, t.2.2.1, t.2.2.2 * t.2.1)
  | 2 => (t.1, t.2.1, t.2.2.1 - 1, t.2.2.2 * t.2.2.1)

def dP (i : Fin 3) (p : P) : P := p.map (dT i)

def key (t : Term) : Nat × Nat × Nat := (t.1, t.2.1, t.2.2.1)

def ins (t : Term) : P → P
  | [] => if t.2.2.2 = 0 then [] else [t]
  | s :: l =>
    if key s = key t then
      (if s.2.2.2 + t.2.2.2 = 0 then l else (s.1, s.2.1, s.2.2.1, s.2.2.2 + t.2.2.2) :: l)
    else s :: ins t l

def norm (p : P) : P := p.foldr ins []

def mulT (s t : Term) : Term := (s.1 + t.1, s.2.1 + t.2.1, s.2.2.1 + t.2.2.1, s.2.2.2 * t.2.2.2)

def mulP (p q : P) : P := p.flatMap fun s => q.map (mulT s)

def mom (lo hi : Rat) (k : Nat) : Rat := (hi ^ (k + 1) - lo ^ (k + 1)) / (k + 1)

-- `∫_{lo}^{hi} x^k`.
def boxI (lo hi : Fin 3 → Rat) : P → Rat
  | [] => 0
  | t :: l => t.2.2.2 * (mom (lo 0) (hi 0) t.1 * mom (lo 1) (hi 1) t.2.1 * mom (lo 2) (hi 2) t.2.2.1) +
      boxI lo hi l

-- exact integral of `p` over the box `∏ [lo i, hi i]`.
def boxMul (lo hi : Fin 3 → Rat) (p q : P) : Rat := (p.map fun s => boxI lo hi (q.map (mulT s))).sum

-- `∫ p q` as a sum of row sums (recursion depth `len p + len q`, not `len p * len q`).
-- polynomial from a string of quintuples `a b c num den` (whitespace separated); not verified:
-- it *defines* the polynomial about which the theorems speak
def term5 (b : ByteArray) (p : Nat) : Option (Term × Nat) := do
  let (x, p1) ← LbbExec.int b p
  let (y, p2) ← LbbExec.int b p1
  let (z, p3) ← LbbExec.int b p2
  let (num, p4) ← LbbExec.int b p3
  let (den, p5) ← LbbExec.int b p4
  pure ((x.toNat, y.toNat, z.toNat, mkRat num den.toNat), p5)

partial def termsFrom (b : ByteArray) (p : Nat) (acc : Array Term) : Array Term :=
  match term5 b p with
  | some (t, q) => termsFrom b q (acc.push t)
  | none => acc

def parseP (s : String) : P := (termsFrom s.toUTF8 0 #[]).toList

end Poly3
