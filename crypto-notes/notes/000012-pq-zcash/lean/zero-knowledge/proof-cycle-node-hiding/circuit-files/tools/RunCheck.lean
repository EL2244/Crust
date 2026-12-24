import tools.ReadPlan
/-! RunCheck DIR: runs the check on the block file DIR/k, the masked circuits DIR/c.ID and the advice DIR/plan.ID,
and on changed copies of the circuit 11. -/
open NodeHiding.Files TowerField RecursiveVerifier

/-- G with the word x added to the linear constraint that defines the word c -/
def leak (G : Nat → Nat → Lc) (c x : Nat) (q r : Nat) : Lc := let l := G q r
  if q = 3 then match l.find? (·.1 = c) with | some e => l ++ [(x, e.2)] | none => l else l
/-- G with f applied to the form s of the product that defines the words o -/
def alter (G : Nat → Nat → Lc) (o : List Nat) (s : Nat) (f : Lc → Lc) (q r : Nat) : Lc :=
  if q = s ∧ o.all (· ∈ cols (G (if s < 3 then 2 else 8) r)) then f (G q r) else G q r

def main (args : List String) : IO Unit := do
  let dir := args[0]!
  let k ← IO.FS.readBinFile s!"{dir}/k"
  let key ← IO.FS.readBinFile s!"{dir}/key"
  IO.println s!"registry key {String.join (key.toList.map fun x => (String.ofList (Nat.toDigits 16 (256 + x.toNat))).drop 1 |>.toString)}"
  for i in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19] do
    let b ← IO.FS.readBinFile s!"{dir}/c.{i}"
    let G := look (tab 32 16384 (ProductDecider.Gm b)) fun _ _ => []
    let a ← IO.FS.readBinFile s!"{dir}/plan.{i}"
    let P := (readPlan G).run' (a, 0)
    IO.println s!"id {i}: okFile {okFile k b P}; point of {P.n} entries, {P.weight.ps.length} claims, {P.acc.length} words of accumulator"
    if i = 11 then
      let o := 8 * ((CompiledCircuits.offs b)[35]! + 2 + CompiledCircuits.wd b (CompiledCircuits.offs b)[35]!)
      IO.println s!"  changed, an entry moved into the zone: okFile {okFile k (b.set! (o + 1) 3) P}"
      let kl := look (tab 3 16384 (ProductDecider.kr k)) (ProductDecider.kr k)
      let pad := (P.pi 5)[0]!; let last := ((List.range 16384).find? fun r => G 3 r = []).getD 0
      let tie := fun e => 256 * ((P.e0 e)[0]! / 256) + 168
      let w := (List.range P.steps.size).filterMap fun m => match P.mask m, P.step m with
        | some _, .solve k o => if (P.pi 20)[0]! ∈ k.ps.flatMap (cols ·.2) then some o else none
        | _, _ => none
      for (name, G') in [("a challenge reads a later pad", leak G (tie 2) pad), ("a challenge reads the salt", leak G (tie 2) P.salt[0]!),
          ("the header reads the salt", leak G P.acc[0]! P.salt[0]!), ("the header reads a word of the input", leak G P.acc[0]! (cols P.claim.ps[0]!.1)[0]!),
          ("the pads' digest reads the key of the salt", leak G (256 * (pad / 256) + 176) P.κ[0]!),
          ("a constraint on a pad", fun q r => if q = 3 ∧ r = last then [(pad, kT 1)] else G q r),
          ("a salt word left out of the commitment", alter G [P.y[0]!] 31 fun _ => []),
          ("a weight without its pad", alter G w[0]! 1 (·.filter (·.1 ∉ P.pi 20))),
          ("a weight of degree two", alter G w[0]! 0 (· ++ P.pt 20)),
          ("a round without its pad", alter G (P.u 3) 0 (·.filter (·.1 ∉ P.pi 3))),
          ("another trapdoor constant", fun q r => let a := if q = 1 then G 0 r else if 24 ≤ q then G (q - 8) r else []
            if cols a = [P.br] ∧ cols (G q r) ≠ [P.br] then G q r ++ [(168, ⟨5, 6, 7⟩)] else G q r)] do
        let G' := look (tab 32 16384 G') fun _ _ => []; let P := (readPlan G').run' (a, 0)
        let parts := [("steps", P.stepsOk), ("rows", P.rowsOk G'), ("blocks", P.blocksOk kl G'), ("shape", P.shapeOk), ("flow", P.flowOk),
          ("draws", P.drawsOk), ("weights", P.weightsOk), ("fold", P.foldOk), ("only", P.onlyOk kl G')]
        IO.println s!"  changed, {name}: refused by {(parts.filter (!·.2)).map (·.1)}"
