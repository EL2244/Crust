import Verifier.Tests.Common
/-! The verifier's layers on the four-call test program (kind 1), with setup1 in place of setup.
Standard input: the image, the list and the proof in hexadecimal, one a line. The argument is the number of altered proofs to try. -/
namespace TerminalVerifier
/-- the public words of a program of kind 1 -/
def pubs1 (l : ByteArray) : Array F := let iv := iv3.set! 28 (iv3[28]! ^^^ 2); let h := b3c iv (l ++ l) 0x717000010006 64 27
  #[1, u128 h 0, u128 h 16] ++ (Array.range 8).map fun j => ⟨u64 l (8 * (j % 4)), 0⟩
def upper1 (q : Prog) : M Next := do
  let c ← get
  if (← get64 1) = 1 then let ep ← getB 256; need (!isZ ep) "zero salt"; modify ({ · with ep })
  begin (← eff .pre)
  let mut nx ← run (← level1 q (pubs1 c.list))
  for _ in [2:c.par.ly.size] do nx ← layer nx (← eff .pre)
  return nx
/-- setup for an image with one format of kind 1; the child's digest is not opened -/
def setup1 (img list : ByteArray) : Pg (Next × Ch) := match (do
    let x := (u64 img 64).toNat; let y := (u64 img 72).toNat; let par := parsePar ((String.fromUTF8? (img.extract (512 + x) (512 + x + y))).getD "?")
    let f : Fm := ⟨img.extract 512 (512 + x), par, 1⟩
    bad (!parOk par ∨ !certOk par) "bounds"
    let q ← (body f [] .empty).on (← (do let _ ← R.raw 656; unpack).on f.p)
    pure (upper1 q { img, list, table := .empty, ep := zeros 32, fmt := 0, par })) with
  | Except.error s => .fail s
  | .ok p => p
/-- fin with setup1 -/
def check1 (img list pf : ByteArray) : String × Bool × Nat × Nat :=
  match ((setup1 img list).op { pf, top := false, gl := 1 }).run real with
  | (.ok a, s) => let c := certified a
    match ((layer a.1 s.pre a.2).op { s with top := true, gl := 0 }).run real with
    | (.ok _, t) => (if t.done then "accept" else "trailing bits", c, s.rd, (a.1.jobs.map (·.nb)).sum)
    | (.error e, _) => (e, c, s.rd, 0)
  | (.error e, _) => ("hidden: " ++ e, false, 0, 0)
end TerminalVerifier
open TerminalVerifier in
def main (a : List String) : IO Unit := do
  let i ← IO.getStdin; let img := unhex (← i.getLine); let l := unhex (← i.getLine); let pf := unhex (← i.getLine)
  let r := check1 img l pf
  IO.println s!"proof of {pf.size} bytes: {r.1}; certified last layer: {r.2.1}; Keccak calls in the last layer: {r.2.2.2}"
  IO.println s!"altered list: {(check1 img (flip l 0) pf).1}"
  flips (a.headD "0").toNat! pf fun p => (check1 img l p).1 == "accept"
