import Verifier.Tests.Common
/-! Runs check. Standard input: the image, its digest, the list, the table and the proof in hexadecimal, one a line.
The argument is the number of altered proofs to try. -/
open TerminalVerifier in
def main (a : List String) : IO Unit := do
  let i ← IO.getStdin
  let img := unhex (← i.getLine); let pin := unhex (← i.getLine); let l := unhex (← i.getLine); let t := unhex (← i.getLine); let pf := unhex (← i.getLine)
  let v := fun l t p => ((check img pin l t p).1).getD "accept"
  let c := match hid real img l t pf with
    | (.ok x, _) => certified x
    | _ => false
  IO.println s!"proof of {pf.size} bytes: {v l t pf}; certified last layer: {c}"
  IO.println s!"altered list: {v (flip l 0) t pf}"
  if t.size ≠ 0 then IO.println s!"altered table: {v l (flip t 0) pf}"
  flips (a.headD "0").toNat! pf fun p => v l t p == "accept"
