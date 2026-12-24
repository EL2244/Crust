import NodePrograms.SlotFormChecker
import Verifier.Tests.Common
/-! Runs the checkers on compiled programs. Standard input holds files in hexadecimal, one a line. With the arguments lift N, it runs lift on a program of
compile-batch with N slots. With the argument seal, it runs implies and suffix on a program of compile-seal, its file .cert and its circuit.
The hints are found here, and the theorems do not rely on the search. -/
namespace NodeLayerPrograms
open TowerProofs TowerProofs.Q
variable (U : Pg)
/-- the words of a form, without the constant -/
def wordsOf (f : Nat) : List Nat := (U.fo[f]!.map (·.1)).filter (· ≠ 0)
/-- the first row that names word w -/
def firstRow (w : Nat) : Nat := (U.ro.findIdx? fun r => (wordsOf U r.2).contains w).getD 0
/-- From row r on, a row with one product and one plain word defines that word: its expansion, and the row. -/
def expand (r : Nat) : Array (Option Po) × Std.HashMap Nat Nat := Id.run do
  let mut A := #[]; let mut dr := {}
  for i in [r:U.ro.size] do
    if let ([_], [(w, 0, 0)]) := (U.ro[i]!.1, U.fo[U.ro[i]!.2]!) then
      let p := pnf (([4096 * w], 1) :: rowU U (fun u => A.getD u none) i)
      A := (A ++ Array.replicate (w - A.size) none).push (some p); dr := dr.insert w i
  return (A, dr)
/-- the chaining value after the tag block, bytes 592 to 655 of the file -/
def tagCv (b : ByteArray) : Q × Q :=
  let o := Leaf.cmp 0 64 1 ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, 0x9B05688C510E527F#64, 0x5BE0CD191F83D9AB#64⟩
    ((List.range 8).map fun i => BitVec.ofNat 64 (CompiledCircuits.le b (592 + 8 * i) 8))
  (jn2 o.1 o.2, jn2 o.3 o.4)
def runLift (b : ByteArray) (n : Nat) : IO Unit := do
  let U := parseProgram b; let hd := fun i => CompiledCircuits.le b (4 * i) 4
  let la := hd 14 - 7; let nl := hd 2 - 1; let lb := (2 * nl - 1).log2; let nt := 2 * 2 ^ la + 4 * nl
  let c1 := (U.ca.findIdx? fun x => ctr U x = (0, 0x0a00000040#64)).getD 0
  let r := firstRow U (cw U c1 0); let (A, dr) := expand U r
  let h : Hs := ⟨id, id, (dr.getD · 0), id, id, fun _ => [], fun _ => []⟩
  let bv := (Array.range 128).map fun k => ((List.range' (nt + 1) (U.vw.size - nt - 1)).find? fun v =>
    U.vw[v]! == (Array.range 128).map fun i => if i = k then (1 : Q) else 0).getD 0
  let rows : Std.HashMap (List (List Nat)) Nat := .ofList ((List.range' r (U.ro.size - r)).map fun i => ((rowU U (fun _ => none) i).map (·.1), i))
  -- a slot has four long rows for the list and two for the anchors; their products are (live, word) and then (bit of z, view of u)
  let long := ((List.range' r (U.ro.size - r)).filter fun i => 2 < U.ro[i]!.1.length).toArray
  let wd := fun i j (s : Nat × Nat → Nat) => (wordsOf U (s U.ro[long[i]!]!.1[j]!)).headD 0
  let y := fun u => ((A.getD u none).getD []).getLast!.1.headD 0 / 4096
  let xw := (Array.range n).map fun i => let u := wd (6 * i) 1 (·.2)
    #[wd (6 * i) 0 (·.1), y u, u, wd (6 * i) 1 (·.1), wd (6 * i + 4) 1 (·.2), wd (6 * i + 4) 1 (·.1)]
  let t := tagCv b
  let run := fun V c h0 => lift V h nt c n la lb nl h0 t.2 (bv[·]!) (fun i j => (xw[i]!)[j]!) (fun p => rows.getD (p.map (·.1)) 0) A
  IO.println s!"calls {U.ca.size}, rows {U.ro.size}, slots {n} from call {c1}, list words {nl}, anchors {128 * 2 ^ la}: lift {run U c1 t.1}"
  IO.println s!"slots read from the last {n} calls: {run U (U.ca.size - n) t.1}"
  IO.println s!"another tag: {run U c1 (t.1 + 1)}"
  for (s, i) in [("key", r), ("digest", r + 2), ("index", r + 4), ("list", long[0]!), ("anchor", long[4]!), ("parity", long[6 * n]!)] do
    IO.println s!"one row on the {s} removed: {run { U with ro := U.ro.set! i ([], 0) } c1 t.1}"
open TowerField RowChecker in
/-- the inverse of (a, b) ↦ e(a) + X e(b), by elimination over GF(2) -/
def inverse (P : Pg) : Array Q := Id.run do
  let mut M := (Array.range 128).map fun i => (BitVec.toNat (io P true (sp (of (2 ^ i)))), 2 ^ i)
  for i in [0:128] do
    let j := ((List.range' i (128 - i)).find? fun j => M[j]!.1.testBit i).getD i
    M := M.swapIfInBounds i j; let p := M[i]!
    M := M.mapIdx fun k x => if k ≠ i ∧ x.1.testBit i then (x.1 ^^^ p.1, x.2 ^^^ p.2) else x
  return M.map (of ·.2)
open TowerField RowChecker in
/-- the views that are halves of a word, or parts of it under e -/
def templates (P : Pg) (inv : Array Q) : Tp := (List.range P.vw.size).flatMap fun v => [true, false].flatMap fun E =>
  ((if E then [var 128, var 129, var 130, var 131, [(130, one), (131, yT)]] else [var 128, var 129, [(128, one), (129, yT)]]).filter fun t =>
    same (view P v) fun x => io P E (lcv (atom inv x) t)).map ((E, v, 0), ·)
/-- the first call of the suffix, which has rank 40 -/
def sealCalls (P : Pg) : Nat := (P.ca.findIdx? fun x => (ctr P x).1.toNat / 2 ^ 16 = 40 + 2 ^ 16 * 0x7170).getD P.ca.size
/-- the first row of the suffix, on the last word of its first message -/
def sealRows (P : Pg) (c0 : Nat) : Nat := if c0 < P.ca.size then firstRow P (yw P c0 0 (mw P 0 - 1)) else P.ro.size
open TowerField RowChecker LayoutChecks in
def runSuffix (P : Pg) (inv : Array Q) (tp : Tp) (D : Nat → List (Nat × K)) (c0 : Nat) : IO Unit := do
  let nb := P.ib == 0
  let r := sealRows P c0; let rs := List.range' r (P.ro.size - r)
  let m := fun i => kl (D (mc (c0 - (17 + na P) / 8) i))
  -- the row of a point names word 3 + g and the challenge
  let pt := (Array.range (ng P)).map fun g => (rs.find? fun i => P.ro[i]!.1.isEmpty && (wordsOf P P.ro[i]!.2).contains (3 + g)).getD 0
  let zw := pt.map fun i => (wordsOf P P.ro[i]!.2).foldl max 0
  -- a product in the cubic extension takes two rows and two new words, in the order of the compiler
  let pr := (rs.filter fun i => !P.ro[i]!.1.isEmpty).toArray; let out := fun i => (wordsOf P P.ro[pr[i]!]!.2).foldl max 0
  let mut keys : Array (Nat × Nat × Nat) := #[]; let mut H : Std.HashMap (Nat × Nat × Nat) Lc := {}
  let tensor := fun (q : Bool) e n => (List.range n).flatMap fun i => ((List.range (2 ^ i)).filter fun j => j ≠ 0 || q && i ≠ 0).map ((e, i, ·))
  for g in [0:ng P] do
    for e in [8 * g, 8 * g + 4] do
      let x := fun i => if e % 8 = 0 then aL P m (oo P g + i) else frb (zw[g]!) (132 + kk P g - P.G) i
      for i in [0:kk P g] do H := H.insert (if i < 3 then (e, i, 0) else (e + 1, i - 3, 0)) (x i)
      keys := keys ++ tensor false e 3 ++ tensor false (e + 1) (kk P g - 3) ++ (List.range (2 ^ (kk P g - 3))).map ((e + 2, 0, ·)) ++ [(e + 3, 0, 0)]
  if !nb then
    H := (H.insert (56, 0, 0) (aL P m 34)).insert (57, 0, 0) (aL P m 39)
    keys := keys ++ tensor true 56 5 ++ tensor true 57 P.ib ++ ((List.range (2 ^ P.ib)).filter (P.um[·]! ≠ 0)).map ((58, 0, ·))
  let mut zr : Std.HashMap Nat Nat := {}; let mut mode : Std.HashMap Nat Nat := {}
  for (k, i) in keys.zipIdx do
    H := H.insert k [(256 * out (2 * i) + 130, one), (256 * out (2 * i) + 131, yT), (256 * out (2 * i + 1) + 130, y2T)]
    zr := zr.insert (out (2 * i + 1)) (pr[2 * i + 1]! + 1)
    if k.1 < 8 * ng P ∧ 4 ≤ k.1 % 8 then for j in [2 * i, 2 * i + 1] do mode := mode.insert pr[j]! (zw[k.1 / 8]! + 3)
  let md := rs.flatMap fun i => if P.ro[i]!.1.isEmpty then [(i, 0), (i, 1), (i, 2)] else [(i, mode.getD i 0)]
  let run := fun V nb => suffix V inv tp D c0 (fun e i j => H.getD (e, i, j) []) (zw[·]!) md (zr.getD · 0) nb
  IO.println s!"ib {P.ib}, groups {(List.range (ng P)).map (kk P)}: suffix {run P nb}"
  IO.println s!"the other numbering of calls: {run P !nb}"
  IO.println s!"first two calls exchanged: {run { P with ca := P.ca.swapIfInBounds c0 (c0 + 1) } nb}"
  for (s, i) in [("key", firstRow P (cw P c0 0)), ("first product", pr[0]!), ("first point", pt[0]!), ("last product", pr[2 * keys.size - 1]!), ("end value", P.ro.size - 1)] do
    IO.println s!"one row on the {s} removed: {run { P with ro := P.ro.set! i ([], 0) } nb}"
open TowerField RowChecker CompiledCircuits in
/-- e is the compiler's file .cert, which names word t of block b as 48 b + t - 166, and c the circuit -/
def runSeal (b e c : ByteArray) : IO Unit := do
  let P := parse b; let inv := inverse P; let tp := templates P inv; let c0 := sealCalls P
  let mut at' : Std.HashMap Nat (List Nat) := .ofList [(2, [0])]
  for i in [0:wd e 23] do
    let k := wd e (26 + 3 * i); at' := at'.insert (wd e (24 + 3 * i)) [256 * wd e (25 + 3 * i) + if k < 2 then 128 + k else k - 2]
  for i in [0:c0] do for j in [0:4] do
    let h := fun t => 256 * cw P i (t + j / 2) + 128 + j % 2
    at' := (at'.insert (48 * i + 66 + j) [h 6, h 8]).insert (48 * i + 90 + j) [h 8, h 0]
  let mut E : Std.HashMap Nat (List (Nat × K)) := at'.map fun _ l => l.map (·, 1#64)
  let mut p := 24 + 3 * wd e 23
  for _ in [0:e.size] do
    if e.size ≤ 8 * p then break
    E := E.insert (wd e p) ((List.range (wd e (p + 1))).flatMap fun i => (at'.getD (wd e (p + 2 + 2 * i)) []).map (·, BitVec.ofNat 64 (wd e (p + 3 + 2 * i))))
    p := p + 2 + 2 * wd e (p + 1)
  let D := fun j => E.getD (48 * (j / 256) + (j % 256 - 166)) []
  let ad := fun i => at'.contains (48 * i + 24)
  let fixed := fun w => ((P.ro.find? fun r => r.1.isEmpty && wordsOf P r.2 == [w]).bind fun r => P.fo[r.2]!.find? (·.1 == 0)).elim 0 (P.co[·.2.2]!)
  let h0 := c0 - (17 + na P) / 8; let ka := dg (fixed (cw P (h0 - 1) 0)) (fixed (cw P (h0 - 1) 1))
  let r := sealRows P c0
  let md := (List.range r).flatMap fun i => [(i, 0), (i, 1)] ++ if P.ro[i]!.1.length = 64 ∨ P.fo[P.ro[i]!.2]!.any (·.2.1 ≠ 0) ∧ P.ro[i]!.1.isEmpty then [(i, 2)] else []
  let run := fun V id ka => implies V inv tp D ad c0 md c ka id (wd e 1)
  IO.println s!"calls {P.ca.size}, rows {P.ro.size}, seal {c0}, circuit {wd e 0}, rank {wd e 1}: implies {run P (wd e 0) ka}"
  IO.println s!"another circuit number: {run P (wd e 0 + 1) ka}"
  IO.println s!"another key of the header's hash: {run P (wd e 0) (dg 0 0)}"
  for i in [0, r / 2, r - 1] do IO.println s!"row {i} removed: {run { P with ro := P.ro.set! i ([], 0) } (wd e 0) ka}"
  runSuffix P inv tp D c0
end NodeLayerPrograms
open NodeLayerPrograms in
def main (a : List String) : IO Unit := do
  let i ← IO.getStdin; let file := TerminalVerifier.unhex <$> i.getLine; let b ← file
  match a with
  | ["lift", n] => runLift b n.toNat!
  | _ => runSeal b (← file) (← file)
