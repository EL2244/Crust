import LedgerRules.SpanWideVerifier
import RecursiveGate.FastDecider
/-! The registry key and what it binds: images (the hashed bytes; kept matrices are images), bit planes of the carry block, the rows. Tests under which the circuit files and the block file are functions of the hashed strings. -/
namespace RecursiveGate
open LedgerRules.BackendDecider CompiledCircuits RecursiveVerifier.ProductDecider
def nats (l : List Nat) : ByteArray := bytes (l.toArray.map (·.toUInt64))
/-- from the shape words: zone blocks, words of a block, blocks under the commitment -/
def zbE (e : Array Nat) : Nat := e[3]! % 2 * 256 / 2 ^ (8 - e[8]!)
def nwE (e : Array Nat) : Nat := e[1]! * 2 ^ (8 - e[8]!)
def capE (e : Array Nat) : Nat := e[6]! % 2 ^ 32 * 2 ^ min ((List.range (min e[7]! 13 - 1)).map fun l => e[12 + 4 * l]!).sum 64 / 2 ^ (8 - e[8]!)
/-- the reader of a circuit: shape words, the circuit file, the narrow block matrices -/
def unimg (id : Nat) (x : ByteArray) : Array Nat × ByteArray × ByteArray := let n := 8 + 4 * min (wd x 7) 13 + 3 * (wd x 3 / 2 % 2); let e := (Array.range n).map (wd x)
  let y := (List.range 64).foldl (fun (y : ByteArray × Nat) _ => let r := wd x y.2; let m := if r = 0 then 0 else wd x (y.2 + r); let o := y.2 + 1 + r + 4 * m; (y.1 ++ nats [r, m] ++ x.extract (min (8 * (y.2 + 1)) x.size) (min (8 * o) x.size), o))
    (nats [id, zbE e, capE e, nwE e - 166, wd x n, wd x (n + 1), 1, capE e], n + 2)
  (e, y.1, x.extract (min (8 * (y.2 + if e[8]! = 7 then 808 else 0)) x.size) x.size)
@[inline] def put4 (b : ByteArray) (x : Nat) : ByteArray := ((((((((b.push x.toUInt8).push (x / 256).toUInt8).push (x / 65536).toUInt8).push (x / 16777216).toUInt8).push 0).push 0).push 0).push 0)
/-- the carry block's lists, from its bit planes -/
def unplane (P : Array ByteArray) (q : Nat) : ByteArray := let y := Nat.fold 16384 (fun r _ (y : ByteArray × ByteArray) =>
    let c := Nat.fold P.size (fun w _ c => let x := wu P[w] (16384 * q + r); if x = 0 then c else Nat.fold 64 (fun b _ c => if (x >>> b.toUInt64) &&& 1 = 1 then put4 c (256 * b + w) else c) c) y.2; (put4 y.1 (c.size / 8), c)) (put4 .empty 0, .empty)
  y.1 ++ y.2
variable (k : ByteArray) (S : Array Sp) (W : Ws) (s : Sp)
def nar : ByteArray := k.extract 0 (8 * (ko k)[3]!)
def cst : Ws := words (k.extract (8 * (ko k)[6]!) k.size)
/-- digests of the planes, constants -/
def wW : Ws := (par hsh (wide k)).flatten ++ cst k
/-- the words of the region follow the circuit file; their digest and log2 of the copies (5: okR asks s + 5 = nb) -/
def rx (b : ByteArray) : ByteArray := b.extract (min (8 * (offs b)[64]!) b.size) b.size
def rdg : ByteArray := if s.ib = 0 then bytes (hsh (rx s.b)) ++ nats [5] else .empty
/-- what the digest of a circuit hashes -/
def img : ByteArray := let O := offs s.b; let x := fun a b => s.b.extract (8 * a) (8 * b)
  (List.range 64).foldl (fun v q => v ++ x O[q]! (O[q]! + 1) ++ x (O[q]! + 2) O[q + 1]!) (bytes (s.e.map (·.toUInt64)) ++ x 4 6) ++ (if s.wide then bytes W else .empty) ++ nar k ++ rdg s
/-- the kept matrix file of the id -/
def kept : ByteArray := nats [0] ++ img k W s
def row : Ws := #[s.id, s.r0, s.r1, s.ch, s.ib].map (·.toUInt64) ++ hsh (img k W s)
/-- what the key hashes -/
def msg : Ws := let W := wW k; (#[1] : Ws) ++ ka ++ W ++ (par (row k W) S).flatten
def regKeyRegion : Ws := b2 0x6765727170 (msg k S)
/-- the recursive design's key, if no id is flat -/
theorem key_eq (h : ∀ s ∈ S, s.ib ≠ 0) : regKeyRegion k S = regKeyWide k S := by
  refine congrArg (fun x : Array (Task Ws) => b2 _ (_ ++ (x.map (·.get)).flatten)) (Array.map_congr_left fun s m => ?_); rw [row, img, rdg, if_neg (h s m), ByteArray.append_empty]; rfl
/-- the circuit file is the one its image gives (every byte is hashed or follows from id and shape); flat iff a region follows; ranges; one lane, no unread matrix; pointers rise; words and blocks are committed ones; copies are aligned -/
def fileOk : Bool := let b := s.b; let O := offs b; let e := s.e; let j := 2 ^ kb b; let nw := nwE e; let cap := capE e
  ((8 * O[64]! ≤ b.size ∧ e[0]! < 20) && let u := unimg s.id (img k W s); (u.1, u.2.1 ++ rx b, u.2.2) = (e, b, nar k ++ rdg s)) && cOkF b (zbE e) e[0]! && (0 < s.id ∧ s.id < 256 ∧ s.r0 ≤ s.r1 ∧ s.r1 < 65536 ∧ s.ch < 65536 ∧ (s.ib = 0 ↔ (rx b).size ≠ 0) ∧ s.ib ≤ 8) &&
  (e[2]! = 1 ∧ 0 < e[6]! / 2 ^ 32 ∧ e[6]! / 2 ^ 32 < 256 ∧ wd b 4 ≤ 13 ∧ cap ≤ 2 ^ e[0]! ∧ cap % j = 0 ∧ wd b 5 % j = 0 ∧ (wd b 5 = 0 → j = 1 ∧ O[32]! = 72) ∧ b.size < 2 ^ 36) &&
  (List.range 64).all fun q => let o := O[q]!; let n := wd b o
    (q % 32 < 4 ∨ q % 32 = 8 ∨ 16 ≤ q % 32 ∨ n = 0) && n.all (fun r _ => fst b o r ≤ wn b (o + 2 + r)) && (wn b (o + 1)).all fun i _ => let x := wn b (o + 2 + n + 4 * i); (166 ≤ x % 256 ∨ s.ib = 0) && x % 256 < nw && x / 256 < cap
def blkF : Bool := blkOk k && kOk k && let P := wide k; let u := par (unplane P) #[0, 1, 2]; (P.size = 200 ∧ (cst k).size = 8 ∧ k = nar k ++ u[0]! ++ u[1]! ++ u[2]! ++ bytes (cst k))
/-- THE TEST on block file, rows and circuit files -/
def regOk : Bool := 8 * ((ko k)[6]! + 8) = k.size && let W := wW k; (par (fun t : Option Sp => t.elim (blkF k) (fileOk k W)) ((S.map some).push none)).all id && 0 < S.size && (S.toList.map (·.id)).Nodup &&
  S.all fun s => S.all fun t => s.e = t.e ∨ s.e[6]! / 2 ^ 32 ≠ t.e[6]! / 2 ^ 32
def files (i : Nat) : ByteArray := ((S.find? (·.id = i)).map (·.b)).getD .empty
/-- block bits of an accumulator over the ids below 2^ib (flat: unused) -/
def dimB (ib : Nat) : Nat := S.foldl (fun n s => if s.id < 2 ^ ib then max n s.e[0]! else n) (if ib = 0 then 12 else 0)
/-- the region among the ids below 2^ib -/
def qOf (C : Nat → ByteArray) (ib : Nat) : Option ByteArray := ((List.range (2 ^ ib)).map fun j => rx (C j)).find? (·.size ≠ 0)
end RecursiveGate
