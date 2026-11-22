import Lbbcheck.Exec
open LbbExec

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

def randMat (n : Nat) (seed bits : Nat) : Mat := Id.run do
  let mut s := seed
  let mut A : Mat := #[]
  for _ in [0:n] do
    let mut row : Array Int := #[]
    for _ in [0:n] do
      s := lcg s
      let s2 := lcg s
      s := s2
      row := row.push ((Int.ofNat ((s * 18446744073709551616 + s2) % (2 ^ bits))) - Int.ofNat (2 ^ (bits - 1)))
    A := A.push row
  return A

def bench (n : Nat) : IO Unit := do
  let A := randMat n 1 90
  let B := randMat n 7 90
  let t0 ← IO.monoMsNow
  let C := mulABt n A B
  let x := get C 3 5
  IO.println s!"n={n} entry={x}"
  let t1 ← IO.monoMsNow
  IO.println s!"mulABt time {t1 - t0} ms"
  let r : Rat := (1 : Rat) / 3 + 2
  IO.println s!"core Rat ok: {r}"

#eval bench 200
#eval bench 572
