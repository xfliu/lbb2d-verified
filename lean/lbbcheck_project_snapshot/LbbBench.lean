import LbbExec
open LbbExec

def main (args : List String) : IO Unit := do
  match args with
  | [ex, pr, cp, T] =>
    let t0 ← IO.monoMsNow
    let a ← IO.FS.readBinFile ex
    let b ← IO.FS.readBinFile pr
    let t1 ← IO.monoMsNow
    match parse2 a b with
    | none => IO.println "PARSE FAILED"
    | some c =>
      let t2 ← IO.monoMsNow
      IO.println s!"read {t1 - t0} ms, parse {t2 - t1} ms, n = {c.n}"
      let r := check (cp == "1") T.toNat! c
      let t3 ← IO.monoMsNow
      IO.println s!"check = {r}  ({t3 - t2} ms, cp={cp}, T={T})"
  | _ => IO.println "usage: lbbbench EXPORT PROPOSAL CP T"
