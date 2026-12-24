import WriteFiles
import Proof.TrapdoorHidden
import Proof.OtherCipher
/-! Runs of the validator theR.
  Run files DIR OUT    writes the validator's files and advice from the prover's folder
  Run chain OUT CHAIN  runs theR on CHAIN/blocks, and on damaged copies; runs the test witB on CHAIN/other
  Run met OUT CHAIN    runs the test metB on CHAIN/blocks and the witnesses in CHAIN -/
open ReadStatement RecursiveGate
def readBlocks (b : ByteArray) : List (List Str) := Id.run do
  let n := fun o => val (b.extract o (o + 8)).toList; let mut o := 0; let mut l := #[]
  while o < b.size do
    let mut p := #[]; let k := n o; o := o + 8
    for _ in [0:k] do let m := n o; p := p.push (b.extract (o + 8) (o + 8 + m)).toList; o := o + 8 + m
    l := l.push p.toList
  return l.toList
/-- The lines of an inner table, in the order of the code's rows. -/
def innerTable (hist : Bool) (b : ByteArray) : ByteArray := Id.run do
  let L := if hist then HistoryProof.lv 0 0 else ServiceProof.lv 0 0; let κ := LedgerRules.ChainCircuits.ChildWeights.kap (if hist then 12 else 10) 2
  let w := wn b 0; let mut t : Array U := .replicate (64 * L.k) 0
  for j in [0:b.size / 8 - 1] do
    let x := wu b (j + 1)
    if x ≠ 0 then for h in [0, 1] do
      let i := TowerProofs.OracleLayers.gath κ (2 * (j % w) + h + 2 ^ 10 * (j / w)); let r := i / 2 ^ L.m
      t := t.modify (L.k * (r / 2) + i % 2 ^ L.m) (· ||| ((x >>> .ofNat (32 * h)) &&& 0xffffffff) <<< .ofNat (32 * (r % 2)))
  return LedgerRules.BackendDecider.bytes t
/-- The witnesses, each before those of its children. -/
def witnesses (A : Adv) (dir : String) : IO (List Ob) := do
  let mut l := []; let mut n := 0
  while ← System.FilePath.pathExists s!"{dir}/t.{n}" do
    let b ← IO.FS.readBinFile s!"{dir}/t.{n}"; let o : Ob := ⟨kd (wn b 0), wn b 1, b.extract 16 b.size⟩
    if let [y] := kidsI pk0 A o.kind o.t then
      let a := y.toArray; let mask := (InnerProofs.sig (a.getD · 0) 247).toNat; let hist := o.kind ≠ 3
      l := ⟨kd ((if hist then 256 else 192) + mask), 0, innerTable hist (← IO.FS.readBinFile s!"{dir}/i.{n}")⟩ :: l
    l := o :: l; n := n + 1
  return l
/-- The wallets' accounts and notes, and what each mined payment signs. -/
def named (b : ByteArray) (ch : Chain) : Claims := Id.run do
  let w := fun i => W.mk (wu b i) (wu b (i + 1)) (wu b (i + 2)) (wu b (i + 3)); let mut i := 1; let mut as := []; let mut ns := []
  for _ in [0:wn b 0] do
    let n := wn b (i + 1); as := ⟨wn b i, (List.range n).map fun j => (w (i + 2 + 8 * j), w (i + 6 + 8 * j)), w (i + 2 + 8 * n), w (i + 6 + 8 * n)⟩ :: as; i := i + 10 + 8 * n
  while i < b.size / 8 do ns := ⟨w i, w (i + 4), w (i + 8), w (i + 12), wn b (i + 16)⟩ :: ns; i := i + 17
  return ⟨ns, ch.bodies.map (·.s), [], as⟩
def bad (s : Str) (i : Nat) : Str := s.modify i (· ^^^ 1)
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def main (a : List String) : IO Unit := do
  if a[0]! = "files" then return ← ValidatorTools.writeFiles a[1]! a[2]!
  let fl ← (List.range 234).mapM fun j => IO.FS.readBinFile s!"{a[1]!}/f.{j}"; let ad ← IO.FS.readBinFile s!"{a[1]!}/advice"
  let bs := readBlocks (← IO.FS.readBinFile s!"{a[2]!}/blocks"); let F := dec fl; let κ := keyOf fl
  let some A := adv F ad | return
  say s!"circuit digest {LedgerRules.ChainCircuits.hex κ.bytes}"
  if a[0]! = "met" then
    let l ← witnesses A a[2]!
    say s!"{l.length} witnesses, of which {l.countP (·.st = 0)} for inner proofs; circuits used {((l.filter (·.st ≠ 0)).map (·.kind.1)).eraseDups.mergeSort}"
    let some ch := parse bs | return
    let N := named (← IO.FS.readBinFile s!"{a[2]!}/named") ch; let cms := ch.leaves c0; let shown := ch.bodies.flatMap fun b => b.pairs.map fun g => (g.1, b.x)
    let aks := N.accts.map fun x => H c0 1 ((x.msgs c0).headD default).2
    say s!"named: {N.accts.length} accounts, {N.signed.length} payments, {N.notes.length} notes; of an account {N.notes.countP (·.ak ∈ aks)}, on the chain {N.notes.countP (·.cm c0 ∈ cms)}, spent {N.notes.countP fun o => shown.any fun g => g.1 = o.nf c0 g.2}"
    let ok := metB pk0 c0 fl ad [(bs, l, N)]; say s!"metB {ok}"
    if !ok then say s!"load test {ldB pk0 c0 κ F A}, tables fail at {(l.zipIdx.filter (!·.1.ok F)).map (·.2)}, below {below pk0 κ F A l}"
    for o in l.take 1 do say s!"metB without the first witness {met1 pk0 c0 F A κ (bs, l.tail, N)} (id {o.kind})"
    return
  let r := theR.run c0 fl ad bs
  say s!"{bs.length} blocks, {(bs.map (·.length - 3)).sum} block proofs: accepted {r.isSome}, listed calls {r.map fun x => x.2.1.length + x.2.2.length}"
  let mint := readBlocks (← IO.FS.readBinFile s!"{a[2]!}/mint")
  say s!"with a block of 1,000 mints of the largest value: accepted {(chain pk0 c0 κ F (bs ++ mint)).isSome}"
  -- the load test does not depend on the blocks, so the damaged chains start after it
  let takes := fun bs => (chain pk0 c0 κ F bs).isSome
  let some p := bs.findIdx? (3 < ·.length) | return
  let short := bs.take (p + 1); let b := bs[p]!; let count := fun (l : List (List (List Str))) => s!"refused {l.countP (!takes ·)} of {l.length}"
  say s!"the first {p + 1} blocks: accepted {takes short}"
  let every := fun (s : Str) n => (List.range n).map (· * s.length / n)
  say s!"one bit of the header: {count ((every b[0]! 8).map fun i => short.set p (b.set 0 (bad b[0]! i)))}"
  say s!"one bit of the body: {count ((every b[2]! 40).map fun i => short.set p (b.set 2 (bad b[2]! i)))}"
  say s!"one bit of the proof: {count ((every b[3]! 8).map fun i => short.set p (b.set 3 (bad b[3]! i)))}"
  let some (roots, _) := chain pk0 c0 κ F short | return
  let item := fun (e : Str) => roots.head! ++ limbs e.tail
  say s!"one bit of the proof, given to the verifier alone: accepted {rootOk F κ (item b[3]!)} before, refused {(every b[3]! 40).countP fun i => !rootOk F κ (item (bad b[3]! (i + 1)))} of 40"
  say s!"a block left out, repeated, or without its proof: {count [short.eraseIdx (p - 1), short ++ [b], short.set p (b.take 3)]}"
  let other := roots.head! ++ limbs (← IO.FS.readBinFile s!"{a[2]!}/other").toList; let wit := fun f y => witB pk0 f lits κ y fl
  say s!"the proof made under the other cipher: witB {wit otherF other} there, {wit real other} under BLAKE3's"
  say s!"the proof of the block: witB {wit real (item b[3]!)} under BLAKE3's cipher, {wit otherF (item b[3]!)} under the other"
