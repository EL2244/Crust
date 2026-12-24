import WideSignerLink.SignatureWords
/-! A test: Lean's key generation, signer and verifier at BLAKE3 against vectors of the C signer, one a line on standard input, in hexadecimal words. -/
open TowerField Leaf CompiledCircuits WordSigSet WideSignerLink
def hexWord (s : String) : K := .ofNat 64 (s.foldl (fun a c => 16 * a + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0)
def main : IO Unit := do
  let h ← IO.getStdin
  repeat
    let s := (← h.getLine).trimAscii.toString
    if s.isEmpty then break
    let l := (s.splitOn " ").map hexWord; let S := Set.of realC (four l 0) std
    let flips := (List.range 40).filter fun i => accepts realC (flip l (8 + 92 * i) i)
    IO.println s!"key equal {keyOf realC S (four l 4) == four l 12}, signature equal {(signOf realC S (four l 8) (four l 4)).map (·.words) == some (l.drop 16)}, accepted {accepts realC l}, flips accepted {flips.length} of 40"
