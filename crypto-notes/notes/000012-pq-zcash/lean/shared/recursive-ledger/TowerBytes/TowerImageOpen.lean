import TowerBytes.ListProofImage
import TowerBytes.RangeTests
import TowerProofs.OracleFieldWords
/-! The image of the tower, opened once: records, digests, the checks of nodes and wraps on bytes. Definitions only. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages.MergeTowerImage
open SlotProgramsModel SliceQuantum ReferenceVerifier BlakeCipher BlakeCompression
open Rows (D In Out)
/-- file, its section 2, tables 11.. (own views), last verifiers of formats 1.. (that of the last node format is the wraps' program) -/
structure Im where
  (m s : ByteArray)
  T : Array Prog
  V : Array Raw
  W : Thunk (Array GSeal.ImagePinning.W.PW)
  hW : W.get = T.map GSeal.ImagePinning.W.pw
def par {α} (n : ℕ) (f : ℕ → α) : Array α := ((Array.range n).map fun i => Task.spawn fun _ => f i).map (·.get)
def mkI (m s : ByteArray) (T : Array Prog) (V : Array Raw) : Im := ⟨m, s, T, V, .mk fun _ => T.map GSeal.ImagePinning.W.pw, rfl⟩
def opn (m : ByteArray) : Im := let s := sec m 2; let r := min (hw s 1) 16
  mkI m s (par (r + 1) fun i => (pg (sec s (2 + i))).P) (par (r + min (hw s 2) 8) fun i => pg (sec s (if i + 1 = r then 2 + r else 3 + r + i)))
/-- the second block of BLAKE3 under the chaining value h -/
def hsh (h a b : Q × Q) : Q × Q := let z := mkIn 0 0x0a00000040#64 [h.1, h.2, a.1, a.2, b.1, b.2]; let o := out4 z (Rows.E z); (o.getD 0 0, o.getD 1 0)
namespace Im
variable (I : Im)
/-- formats: 0 batch, 1..r nodes, r + 1..n wraps -/
def r : ℕ := I.T.size - 1
def n : ℕ := I.V.size
def rc (x : ℕ) : ByteArray := if x = 0 then sec I.m 3 else (sec I.s 0).extract (392 * (x - 1)) (392 * x)
def pb (x : ℕ) : ByteArray := sec I.s (2 + min (r32 (I.rc x) 36 - 11) I.r)
def fmt (x : ℕ) : ReferenceVerifier.Fmt := let r := I.rc x
  if x = 0 then { fmtK r with ns := 2 * 2 ^ min (hw I.m 11) 15 } else let f := ListProofImage.fmtN r (I.pb x); { f with nU := f.nU + r32 r 16 }
/-- FD: name, net, branch, PCS header, numbers, then the digests of slot program and schedule, or of the node's program and the gate tables -/
def fds : Array (Q × Q) := par (I.n + 1) fun x => let r := I.rc x; let u := ws I.m 64 2 ++ ws r 72 40 ++ ws r 0 8
  let y := hashW (if x = 0 then ws "pq/proof/node/fmt-k".toUTF8 0 4 ++ u ++ (hash (sec I.m 4)).l ++ (hash (sec I.m 5)).l else ws "pq/proof/node/fmt".toUTF8 0 4 ++ u ++ (hash (I.pb x)).l ++ List.replicate 8 0 ++ ListProofImage.NDG)
  (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)
/-- chaining value after tag block j (it, sp, an) -/
def cv (j : ℕ) : Q × Q := let g := sec I.s 1; let y := low (Rows.E (call IV 0 64 1 (d32 g 192 (64 * j)) (d32 g 192 (64 * j + 32)))); (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)
def sh (j : ℕ) : List ℕ := let h := fun i => hw I.m (64 * j + i); (List.range' 16 8).map h ++ [if h 44 = 0 then 15 else h 44, hw I.m 8 * h 56, hw I.m 9 * h 56, h 55]
def lf (f : ℕ → AdF) (j : ℕ) : Lf := lfOf (KeccakPrograms.ByteWires.parse (sec I.m (16 - j))) (sec I.m (6 + 11 * j)) { f j with sh := I.sh j, ex := sec I.m (7 + 11 * j) }
/-- the tabulated evaluation on machine words -/
def tv (i : ℕ) (v : List (List Q)) : Q := (GSeal.ImagePinning.W.tw (fun t => match I.W.get[t - 11]? with | some u => u | none => GSeal.ImagePinning.W.pw ListProofImage.e0) i (v.map (List.map GSeal.ImagePinning.W.ψ))).φ
def run (x : ℕ) (S : List Q) (p : ByteArray) : OP In Out Bool := match I.V[x - 1]? with | some R => nodeCheck R I.tv S p | none => .ret false
/-- statement of a node: words, the last pushed first -/
def stm (an : Q × Q) (l : List (Q × Q)) : Q × Q := let h := I.cv 0; hsh h (l.foldr (fun x c => hsh h c x) (0, 0)) an
/-- The mempool check of node x on statement N -/
def node (x : ℕ) (N : Q × Q) (p : ByteArray) : OP In Out Bool := if 0 < x ∧ x ≤ I.r then I.run x [N.1, N.2] p else .ret false
def gg (x : ℕ) : ℕ := min (r32 (I.rc x) 4) 10
/-- padding clients repeat the first statement -/
def pad (x : ℕ) (L : List (Q × Q)) : List (Q × Q) := L ++ List.replicate (2 ^ I.gg x - L.length) (L.headD (0, 0))
def stmW (x : ℕ) (L : List (Q × Q)) : List Q := (I.pad x L).flatMap fun N => ListProofImage.dig (r32 (I.rc I.r) 0) [N.1, N.2]
/-- The block check: statements L of the last node format, under the first wrap that holds them -/
def wrap (L : List (Q × Q)) (p : ByteArray) : OP In Out Bool := match (List.range' (I.r + 1) (I.n - I.r)).find? fun x => L.length ≤ 2 ^ I.gg x with
  | some x => if L = [] then .ret false else I.run x (I.stmW x L) p
  | none => .ret false
/-- runs (anchor, words; the last pushed first), none empty or above the format's room -/
def stamp (x : ℕ) (R : List ((Q × Q) × List (Q × Q))) (p : ByteArray) : OP In Out Bool := let L := R.map fun y => I.stm y.1 y.2
  if R.all fun y => y.2 ≠ [] ∧ y.2.length ≤ 2 ^ (I.gg 0 + 2 + min x I.r) then if I.r < x then I.wrap L p else match L with | [N] => I.node x N p | _ => .ret false else .ret false
/-- a program: calls and claims are within their caps (the reader may still cut the number of views, the ends of forms and the lengths of a claim's runs), the sections fill the file but for its last 4,096 bytes, places are those of the words, the digest of its tables is in its head; claims are on gate tables (below 11) or on the programs of the image (from 11) -/
def rng (dg : Array D) (b : ByteArray) : Bool := let R := pg b; let h := (R.hd.getD · 0)
  ((List.range 16).all (fun i => h i = r32 b (4 * i)) ∧ R.len + 4096 = b.size ∧ h 0 ≤ 64 ∧ h 1 ≤ 128 ∧ h 3 ≤ 128 ∧ h 4 ≤ 20 ∧ h 13 ≤ 2048 ∧ h 18 ≤ 64 ∧ h 19 ≤ 512 ∧
    hashW ((List.range 48).flatMap fun t => if 11 ≤ t ∧ R.P.clm.any (·.1 = t) then (dg.getD (t - 11) ⟨0, 0, 0, 0⟩).l else [0, 0, 0, 0]) = d32 b b.size 224) &&
  (R.P.clm.all fun c => c.1 < 11 + dg.size) && R.P.form = R.fw.map (List.map fun t => (R.loc.getD t.1 0, t.2))
def fill (m : ByteArray) (k : ℕ) : Bool := hw m 0 = 0x6567616d692d7170 ∧ hw m 3 = k ∧ m.size = 1024 + ((List.range' 24 k).map fun j => (hw m j + 63) / 64 * 64).sum
/-- the first words u of the record of format y, a wrap if w: rank, runs, mask, table, and word 15, whose bit 17 marks salted columns, which a merge may have or not -/
def recOk (y : ℕ) (w : Bool) (u : ℕ → ℕ) : Bool := (List.range 18).map u = [32 + y, u 1, 4, 1, if w then 0 else 5, 1, 0, 0, 0, 10 + y, 0, u 1, 0, 0, 0, u 15, 0, 0] ∧ (u 15 = 2 ^ 16 ∨ !w ∧ u 15 = 2 ^ 16 + 2 ^ 17)
/-- every header word that is not read above is forced, but for the lengths of the sections; sections of the outer file from 3 on are numbered as in the union image, and one that no check reads is free; section 3 is the batch's record without its tag block; ranks are 1, 33.., the wraps' next -/
def hdOk : Bool := let h := hw I.m; let k := hw I.s; let c := 3 + I.r + I.n
  (fill I.m 19 && fill I.s c && (List.range 128).all fun i => (h i = 0 ∨ i ∈ [0, 3, 7, 8, 9, 11, 15, 44, 55, 56, 108, 119, 120] ∨ i % 64 / 8 = 2 ∨ 26 ≤ i ∧ i < 43) ∧ (k i = 0 ∨ i < 5 ∨ 24 ≤ i ∧ i < 24 + c)) &&
  (h 7 = 2 ∧ h 15 = 2 ∧ h 11 = I.gg 0 + 4 ∧ h 27 = 1024 ∧ k 1 = I.r ∧ k 1 + k 2 = I.n ∧ 0 < k 1 ∧ 0 < k 2 ∧ k 4 ≤ 15 ∧ k 24 = 392 * I.n ∧ k 25 = 192 ∧ k (26 + 2 * I.r) = 0 ∧ r32 (I.rc 0) 0 = 1) &&
  (List.range (I.n + 1)).all fun x => let u := fun j => r32 (I.rc x) (4 * j); let f := I.fmt x; let w := decide (I.r < x); let y := min x (I.r + 1); let e := 2 ^ min (f.LN - 3) 32
    (x = 0 ∨ recOk y w u ∧ (x ≤ I.r + 1 ∨ I.gg (x - 1) < u 1)) &&
    ([18, 19, 20, 24, 25].map u = [4, (f.nU * 2 ^ I.gg x + e - 1) / e, 1, u 1, 1] ∧ u 1 ≤ 10 ∧ u 22 ≤ 9 ∧ f.LN ≤ 24 ∧ f.nU ≤ 512 ∧ f.mf ≤ 65536) && (f.lv.all fun q => q.lk ≤ 30 && rngL q.fb q.nco q.t q.gq q.gf) &&
    (List.range 72).all fun j => j / 8 < u 22 ∧ j % 8 < 7 ∨ u (26 + j) = 0 ∨ x = 0 ∧ u 22 ≤ 8 ∧ 64 ≤ j
def rngs : List (Unit → Bool) := let dg := par (I.r + 1) fun i => hash (sec I.s (2 + i))
  ((List.range' 2 (1 + I.r + I.n)).map fun i _ => i = 2 + 2 * I.r || rng dg (sec I.s i)) ++ [4, 15, 16].map fun i _ => rngK (sec I.m i) (sec I.m 5) (KeccakPrograms.ByteWires.parse (sec I.m i))
end Im
end TowerProofs.ByteImages.MergeTowerImage
