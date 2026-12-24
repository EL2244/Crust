import PlainWords.ChainTest
import RecursiveGate.FirstHiddenChildren
import tools.Checks
import tools.Validator
/-! DIR OUT: runs the test of chain_safe on the circuits in DIR and on the files that instance-files wrote in OUT. Everything built here is untrusted advice for the test. -/
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules LedgerRules.ChainCircuits LedgerRules.BackendDecider CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables RecursiveGate RecursiveGate.HonestCodewords TowerField
namespace Tools.ChainRun
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
@[inline] def get8 (b : @& ByteArray) (o : Nat) : UInt64 := wu b (o / 8)
def set8 (b : ByteArray) (o : Nat) (x : UInt64) : ByteArray := Id.run do
  let mut b := b; for j in [0:8] do b := b.set! (o + j) (x >>> (8 * j).toUInt64).toUInt8
  return b
def push8 (b : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut b := b; for j in [0:8] do b := b.push (x >>> (8 * j).toUInt64).toUInt8
  return b
/-- A table from the first word of a digest to the place of its call, plus one; 16 bytes a slot. -/
def slot (t : @& ByteArray) (k : UInt64) : Nat := Id.run do
  let n := t.size / 16; let mut i := k.toNat % n
  while get8 t (16 * i + 8) ≠ 0 ∧ get8 t (16 * i) ≠ k do i := if i + 1 = n then 0 else i + 1
  return i
def look (t : @& ByteArray) (k : UInt64) : Nat := let v := get8 t (16 * slot t k + 8); if v = 0 then 2 ^ 40 - 1 else v.toNat - 1
structure Log where
  t : ByteArray
  E : Array Cx
def Log.list (l : Log) (u : Cx) : Log := let k := u.lo.a; let i := slot l.t k; let v := get8 l.t (16 * i + 8)
  if v ≠ 0 ∧ v.toNat ≤ 2 ^ 40 then l else let ⟨t, E⟩ := l; ⟨set8 (set8 t (16 * i) k) (16 * i + 8) (E.size + 1).toUInt64, E.push u⟩
/-- the calls of one message of a tree, as pairs of digest word and place -/
def pairs (o : ByteArray) (i : Nat) (k : W4) (m : Array UInt64) : ByteArray × W4 := Id.run do
  let mut o := o; let mut v := k
  for j in [0:(m.size - 1) / 8 + 1] do v := (bkX m j v).lo; o := push8 (push8 o v.a) (i + j).toUInt64
  return (o, v)
def above (τ : Nat) (T : RecursiveGate.Tr) (D : Nat → W4) : Nat → Nat → ByteArray → ByteArray × W4
  | 0, x, o => (o, D x)
  | h + 1, x, o => let a := above τ T D h (2 * x) o; let b := above τ T D h (2 * x + 1) a.1; pairs b.1 (tag τ (h + 1) x) (T.k (h + 1)) (two a.2 b.2)
def Log.tree (l : Log) (τ : Nat) (T : RecursiveGate.Tr) : Log := Id.run do
  let A := RecursiveGate.par ((T.t * 2 ^ T.d - 1) / 2 ^ T.m + 1) fun c => Id.run do
    let a := T.ch c; let mut o := ByteArray.empty; let mut d := #[]
    for y in [0:2 ^ T.m] do let r := pairs o (tag τ 0 (y + 2 ^ T.m * c)) (T.k 0) (a.getD y #[]); o := r.1; d := d.push r.2
    return (o, d)
  let S := RecursiveGate.par (2 * T.t) fun x => above τ T (fun X => (A[X / 2 ^ T.m]!.2).getD (X % 2 ^ T.m) .z) (T.d - 1) x .empty
  let y := top fc (encW (T.k 31)) (S.toList.flatMap fun y => (encW y.2).l)
  let mut l := (y.1 :: y.2).foldl (fun l u => l.list (ofCu u)) l
  for o in A.map (·.1) ++ S.map (·.1) do
    for j in [0:o.size / 16] do
      let k := wu o (2 * j); let p := wu o (2 * j + 1); let i := slot l.t k; let v := get8 l.t (16 * i + 8)
      if v = 0 then let ⟨t, E⟩ := l; l := ⟨set8 (set8 t (16 * i) k) (16 * i + 8) (p + 1), E⟩
      else if v.toNat > 2 ^ 40 then l := ((cf (fun _ => T) #[] p.toNat).map l.list).getD l
  return l
/-- the calls of a tree of an inner proof, from its columns at the points with e idle bits -/
def innerTree (C l d e : Nat) (cols : Array Ws) : Array Cx := Id.run do
  let tg := fun k b i => (i + 2 ^ 32 * (k + 16 * l + 256 * b + 2 ^ 16 * C)).toUInt64; let mut o := #[]
  let call := fun (o : Array Cx) t k p q => let u : Cx := ⟨t, 0x1b00000040, k, p, q⟩; (o.push u, u.lo)
  let mut a : Array W4 := #[]
  for x in [0:cols.size] do
    let c := cols[x]!; let mut y := g4 c 0
    for j in [0:1 + (c.size - 5) / 8] do (o, y) := call o (tg 4 j (x * 2 ^ e)) y (g4 c (4 + 8 * j)) (g4 c (8 + 8 * j))
    a := a.push y
  let mut up := d; let mut g := 0
  while up ≠ min (d % 3) 1 do
    let h := up - if up ≥ 3 then 3 else 1; let mut b := #[]
    for s in [0:cols.size / 2 ^ (d - e)] do for i in [0:2 ^ (h - e)] do
      let c := fun k => a.getD (s * 2 ^ (up - e) + (k * 2 ^ h + i * 2 ^ e) % 2 ^ up / 2 ^ e) .z; let x := s * 2 ^ d + i * 2 ^ e
      if up - h = 1 then let r := call o (tg 5 (2 * g) x) (c 0) (c 1) .z; o := r.1; b := b.push r.2
      else
        let r0 := call o (tg 5 (2 * g) x) (c 0) (c 1) (c 2); let r1 := call r0.1 (tg 5 (2 * g) (x + 2 ^ h)) (c 4) (c 5) (c 6)
        let r2 := call r1.1 (tg 5 (2 * g) (x + 5 * 2 ^ h)) (c 3) (c 7) .z; let r := call r2.1 (tg 5 (2 * g + 1) x) r0.2 r1.2 r2.2; o := r.1; b := b.push r.2
    a := b; up := h; g := g + 1
  return o
def columns (P : Ws) (N W n m : Nat) (row : Nat → Nat → UInt64) : Array Ws := let T := tab W fun a => tab n (row a)
  ((RecursiveGate.par (N / 2 ^ m + 1) fun c => let y := tab W fun a => encC P T[a]! c m 0 1; tab (2 ^ m) fun x => tab W fun a => (y[a]!)[x]!).flatten).extract 0 N
/-- the steps of an inner proof among the calls of the table that verifies it, newest first -/
def steps (C : Nat) (l : List Cx) : List Cx := (l.filter fun u => u.lf = 0x1b00000040 ∧ u.t.toNat / 2 ^ 32 = 1 + 2 ^ 16 * C).mergeSort (·.t ≥ ·.t)
def symbols (κ : List Nat) (m e : Nat) (b : ByteArray) : Ws := Id.run do
  let w := wn b 0; let mut S : Ws := .replicate (2 ^ (m - e) * 128) 0
  for j in [0:b.size / 8 - 1] do
    let x := wu b (j + 1)
    if x ≠ 0 then for h in [0, 1] do S := S.set! (TowerProofs.OracleLayers.gath κ (2 * (j % w) + h + 2 ^ 10 * (j / w)) / 2 ^ e) ((x >>> .ofNat (32 * h)) &&& 0xffffffff)
  return S
def strata (d steps : Nat) : Nat := 2 * steps / 2 ^ min (d % 3) 1
open HistoryLog HiddenChild MaskedVerifierText in
def history (pk : W4) (l : List Cx) (f : ByteArray) : HistoryLog.Pf × Array Cx :=
  let C := (tg 1 0 0 0).toNat / 2 ^ 48; let c := steps C l; let e := Nat.log2 (256 - (c.reverse.getD 6 ⟨0, 0, .z, .z, .z⟩).q.c.toNat); let S := symbols kp 17 e f
  let t := text (SP pk); let s := HistoryLog.look (bndX t.sp c.reverse); let r := rounds t.sp []; let y := (rcX s [cvX s (HiddenChild.sl (r.drop 370) 1 7)] [4, 4] ((r.drop 370).drop 8)).1
  let A := g0 e S; let G1 := gN e 17 (y.getD 0 []) fun i => kf (A.getD i 0); let G2 := gN e 13 (y.getD 1 []) (G1.getD · 0); let R := rts (hf t) (c.map zc)
  let tree := fun l n row => let d := t.dp l; innerTree C l d e (columns (pts (sp e)) (strata d (R.getD l []).length * 2 ^ (d - e)) (t.nw l) n (17 - e) row)
  (⟨c, e, S⟩, tree 0 (416 * 2 ^ (8 - e)) (r0 e A) ++ tree 1 (2 ^ (13 - e)) (rN e 13 G1) ++ tree 2 (2 ^ (9 - e)) (rN e 9 G2))
open ServiceLog ServiceTables IndexedVerifierText in
def service (pk : W4) (l : List Cx) (f : ByteArray) : ServiceLog.Pf × Array Cx :=
  let C := (tg 1 0 0 0).toNat / 2 ^ 48; let c := steps C l; let e := Nat.log2 (64 - (c.reverse.getD 6 ⟨0, 0, .z, .z, .z⟩).q.c.toNat); let S := symbols kp 15 e f
  let t := text (SP pk); let s := ServiceLog.look (bndX t.sp c.reverse); let r := rounds t.sp []; let y := (rcX s [cvX s (ServiceTables.sl (r.drop 345) 1 7)] [4, 4] ((r.drop 345).drop 8)).1
  let A := g0 e S; let G1 := gN e 15 (y.getD 0 []) fun i => kf (A.getD i 0); let G2 := gN e 11 (y.getD 1 []) (G1.getD · 0); let R := rts (hf t) (c.map zc)
  let tree := fun l n row => let d := t.dp l; innerTree C l d e (columns (pts (sp e)) (strata d (R.getD l []).length * 2 ^ (d - e)) (t.nw l) n (15 - e) row)
  (⟨c, e, S⟩, tree 0 (480 * 2 ^ (6 - e)) (r0 e A) ++ tree 1 (2 ^ (11 - e)) (rN e 11 G1) ++ tree 2 (2 ^ (7 - e)) (rN e 7 G2))
/-- the steps of a transcript among the messages of its verifier, newest first -/
def transcript (key : Leaf.Dg) (l : List (List K)) : List Km := Id.run do
  let m := Std.HashMap.ofList (l.reverse.map fun x => ((x.drop 4).take 4, x)); let mut s := key; let mut o := []
  for _ in [0:2000] do
    let some x := m[s.l]? | break
    let z : Km := (dg x 0, x.drop 4); o := z :: o; s := (xof cF z.1 z.2 0).1
  return o
instance : Hashable W4 := ⟨fun x => mixHash (mixHash x.a x.b) (mixHash x.c x.d)⟩
def index (o x : Ops W4) (D : List (Safe.Call W4)) : (Array (Safe.Call W4) × (Safe.Call W4 → Nat)) × (W4 → Option (Safe.Call W4)) × (W4 → Option (Safe.Call W4)) :=
  let m := D.foldl (fun (m : Std.HashMap (Safe.Call W4) Nat) a => m.insertIfNew a m.size) {}
  let a := m.fold (fun a k v => a.set! v k) (Array.replicate m.size (0, []))
  let by_ := fun (o : Ops W4) => Task.spawn fun _ => Std.HashMap.ofList (a.toList.map fun c => (o.H c.1 c.2, c)); let u := by_ o; let v := by_ x
  dbgTrace s!"{D.length} listed calls of the ledger, {a.size} distinct" fun _ => ((a, (m.getD · 0)), (u.get[·]?), (v.get[·]?))
instance {α β} [Inhabited α] : Inhabited (α ⊕ β) := ⟨.inl default⟩
deriving instance Inhabited for Lay, Prog, CompiledCircuits.Adv, AdTop, HiddenVerifierText.Map, TowerProofs.SliceQuantum.AdF, TowerProofs.SlotProgramsModel.Adv, TowerProofs.LvC, TowerProofs.SliceQuantum.AdL, TowerProofs.ByteImages.AdI, TowerProofs.ByteImages.ListProofImage.Ad
/-- The table's test reads only the sizes of a memo format. -/
def memo : PS W4 := ⟨2, 49, 8, 2, fun _ => [], fun _ => true, fun _ x => ([], x), fun _ _ => .z, fun x _ => x, fun _ => 0, fun _ _ => true⟩
def row (c : CompiledCircuits.Cfg) (key : W4) : Ln3 Unit Unit Unit := (0, ⟨c, ⟨key.a.toBitVec, key.b.toBitVec, key.c.toBitVec, key.d.toBitVec⟩, 4095, .empty, default, default, default, fun _ => default, id⟩, default, fun _ => default)
def run [S : Shp] (c : CompiledCircuits.Cfg) (dir out : String) : IO Unit := do
  let x ← load c dir; let rd := fun (s : String) => do if ← System.FilePath.pathExists s!"{out}/{s}" then IO.FS.readBinFile s!"{out}/{s}" else pure .empty
  let mut n := 0; while ← System.FilePath.pathExists s!"{out}/o.{n}" do n := n + 1
  let b := row c x.key; let g := gt b S x.z x.ct x.a; let R := fastR g; let w4 := fun (o : ByteArray) i => (⟨wu o i, wu o (i + 1), wu o (i + 2), wu o (i + 3)⟩ : W4)
  -- parents come before their children
  let F0 ← (Array.range n).mapM fun j => do
    let i := n - 1 - j; let o ← rd s!"o.{i}"
    pure (⟨wn o 0, wn o 1, (encW (w4 o 2)).l, (o.extract (8 * 134) o.size).toList, ← rd s!"t.{i}", ← rd s!"z.{i}", ← rd s!"s.{i}", [], fun h => w4 o (6 + 4 * h)⟩ : Fil)
  let none : Fil := ⟨0, 0, [], [], .empty, .empty, .empty, [], fun _ => .z⟩
  let pre := RecursiveGate.par n fun j => ((obW R (F0.getD · none) j).pre (xof cF) R g.VA g.X).2
  let Fa := F0.mapIdx fun j f => { f with st := transcript (encW x.key) pre[j]! }; let F := (Fa.getD · none)
  let last := Std.HashMap.ofList ((List.range n).map fun j => (((F j).st.head?.map fun z => (xof cF z.1 z.2 0).1.a).getD 0, j))
  let blocks := RecursiveGate.par n fun j => (blkC (g.cap (F j).id) (g.nr (F j).id (obW R F j).w)).map ofCu
  let mut P := []; let mut P' := []; let mut inner := #[]
  for j in [0:n] do
    let f ← rd s!"i.{n - 1 - j}"
    if f.size > 0 then
      if (F j).id = 3 then let y := service c.chid blocks[j]! f; P' := y.1 :: P'; inner := inner ++ y.2
      else let y := history c.chid blocks[j]! f; P := y.1 :: P; inner := inner ++ y.2
  let size := ((List.range n).map fun j => let e := shape (F j).id; ((List.range e[7]!).map fun l => e[8 + 4 * l + 2]! * 2 ^ e[8 + 4 * l + 1]! * (3 + (if l = 0 then e[1]! + 12 else 3 * 2 ^ e[8 + 4 * l]!) / 8)).sum).sum + inner.size + 2 ^ 22
  let zero := ByteArray.mk (.replicate (2 ^ 20) 0); let mut t := ByteArray.emptyWithCapacity (24 * size + 2 ^ 21)
  while t.size < 24 * size do t := t ++ zero
  let mut l : Log := inner.foldl Log.list ⟨t, #[]⟩
  for j in [0:n] do l := (pre[j]!.flatMap (msgC cF)).foldl (fun l u => l.list (ofCu u)) (blocks[j]!.foldl Log.list l)
  for j in [0:n] do for (T, i) in (trsW R F j).zipIdx do l := l.tree (16 * j + i) T
  let all := ((List.range (l.t.size / 16 / 2 ^ 16)).map fun a => (2 ^ 16).fold (fun i _ s => if get8 l.t (16 * (2 ^ 16 * a + i) + 8) = 0 then s else s + 1) (0 : Nat)).sum
  say s!"{n} proofs, of circuits {((Fa.toList.map (·.id)).eraseDups).mergeSort}; {P.length} history proofs and {P'.length} service proofs; {all} calls of the provers"
  let raw := ((← IO.FS.lines s!"{out}/blocks").toList.map fun s => match (s.splitOn " ").map Validator.unhex with
    | [h, lb, y] => let w := fun i => W4.ofNat (Codec.ofLE ((h.drop (32 * i)).take 32)); (((w 0, w 1), w 2), lb, y)
    | _ => (((.z, .z), .z), [], [])).reverse
  let store := (Fa.toList.filter (·.id = 65)).zipIdx.map fun (f, _) => let y := 1 :: f.e; ((bytes (hsh ⟨y.toArray⟩)).toList, y)
  let st := fun e => (store.lookup e).getD []; let J := fun (y : Nat × Pack W4 × Bytes) => (Fa.findIdx? fun f => f.id = 65 ∧ f.e = (st y.2.2).tail).getD n
  let nf ← rd "notes"; let mut N : List (Safe.HN W4 × Quo W4) := []; let mut p := 1
  for _ in [0:wn nf 0] do
    let w := fun i => w4 nf (p + 4 * i); let k := wn nf (p + 34)
    N := ((⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, wu nf (p + 32)⟩), ⟨wu nf (p + 33), (List.range k).map fun i => (w4 nf (p + 35 + 8 * i), w4 nf (p + 39 + 8 * i)), w 7⟩) :: N; p := p + 35 + 8 * k
  let ex : Ex := ⟨.recSig, 16, false, false, [(vsDf memo, true)]⟩; let sh := RootCheck.rgy x.key x.z.k g.S 65 11; let o := Validator.o; let I := Validator.c.instQ rfl c.chid QuadByteHash.p12
  let parts := (chainParts b sh ex (ps1 memo) 8 1024 {} S x.z x.ct x.sv x.a st 1 8192 50000 raw n F l.E (look l.t) (last.getD · 0) P P' J (index o I.x.o) N).map fun p => Task.spawn (prio := .dedicated) fun _ => p.get
  if k : tabX b [] (fun _ => ex) = true then if let some y := chainOf b sh ex {} S x.z x.ct x.a st 1 8192 50000 raw k then
    let ch := y.2.1; let lv := Safe.leafs o ch; let shown := N.countP fun u => (Safe.pairsOf ch).any (Safe.HN.hit o c.P c.Hs (c.P.x ch.length + 2) u.1)
    say s!"{ch.length} blocks accepted, with {y.2.2.2.2.length} block proofs; {N.length} named notes, {N.countP (·.1.2.cm o ∈ lv)} on the chain, {shown} spent"
  for (s, v) in ["circuit files", "tables and trees", "inner proofs", "block proofs", "named notes", "listed calls"].zip parts do say s!"{s}: {v.get}"
  say s!"the test that mixAllFirst adds: {fstOk c x.z x.sv}"
  -- controls: one word of a table, and one call left out of the log
  let bad := fun j => if j = 0 then { F j with w := (F j).w.set! 4000 ((F j).w.get! 4000 ^^^ 1) } else F j
  say s!"with one bit of a table changed: {forW g n bad l.E (look l.t) (last.getD · 0 % n)}"
  let u := (inner.getD 0 ⟨0, 0, .z, .z, .z⟩).lo.a
  say s!"without one call of an inner proof: {kidsB l.E (fun k => if k = u then 2 ^ 40 - 1 else look l.t k) c.chid P P'}"
def main (a : List String) : IO Unit := do let (c, S) ← setting a[0]!; run (S := S) c a[0]! a[1]!
end Tools.ChainRun
