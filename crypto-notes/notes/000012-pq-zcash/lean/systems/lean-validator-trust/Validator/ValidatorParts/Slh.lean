import Forms.Sha256Words
import Forms.Slh128f
import Validator.ValidatorParts.Ledger
/-! The check of signatures on the clear side, and the code that runs in its place. -/
namespace ByteValidator.RefusalTests
open Standards Standards.Fips205
attribute [local instance] SLH_DSA_SHA2_128f
/-- slh_verify of FIPS 205 for SLH-DSA-SHA2-128f. Keys of another length than 32 bytes, and messages too long for SHA-256, are refused. -/
def slh (pk ctx msg sig : Str) : Bool :=
  if h : 82 + ctx.length + msg.length < 2 ^ 61 then (PublicKeyCheck (pk.map .ofFin)).any fun PK =>
    slh_verify (msg.map .ofFin) (sig.map .ofFin) (ctx.map .ofFin) PK (decide_eq_true (by simp only [List.length_map, Agree.Slh.n_eq]; omega))
  else false

namespace Fast
def iroot (k p : Nat) : Nat := (List.range 36).reverse.foldl (fun x b => let y := x + 2 ^ b; if y ^ k ≤ p * 2 ^ (32 * k) then y else x) 0
def primes : List Nat := ((List.range 312).filter fun p => 2 ≤ p ∧ (List.range p).all fun d => d < 2 ∨ p % d ≠ 0)
def KK : Array UInt32 := (primes.map fun p => UInt32.ofNat (iroot 3 p)).toArray
def IV : Array UInt32 := ((primes.take 8).map fun p => UInt32.ofNat (iroot 2 p)).toArray
@[inline] def rr (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)
def blk (h : Array UInt32) (m : Array UInt8) (o : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := .emptyWithCapacity 64
  for i in [0:16] do
    let g := fun j => m[o + 4 * i + j]!.toUInt32
    w := w.push (g 0 <<< 24 ||| g 1 <<< 16 ||| g 2 <<< 8 ||| g 3)
  for i in [16:64] do
    let a := w[i - 15]!; let b := w[i - 2]!
    w := w.push (w[i - 16]! + (rr a 7 ^^^ rr a 18 ^^^ a >>> 3) + w[i - 7]! + (rr b 17 ^^^ rr b 19 ^^^ b >>> 10))
  let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut k := h[7]!
  for i in [0:64] do
    let t := k + (rr e 6 ^^^ rr e 11 ^^^ rr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) + KK[i]! + w[i]!
    let u := (rr a 2 ^^^ rr a 13 ^^^ rr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    k := g; g := f; f := e; e := d + t; d := c; c := b; b := a; a := t + u
  return h.zipWith (· + ·) #[a, b, c, d, e, f, g, k]
def be (k n : Nat) : Str := (le k n).reverse
def arr (s : Str) : Array UInt8 := (s.map UInt8.ofFin).toArray
def sha (d : Str) (iv : Array UInt32 := IV) (pre : Nat := 0) : Str :=
  let n := d.length; let k := (n + 72) / 64; let m := arr (zf (64 * k - 8) (d ++ [128]) ++ be 8 (8 * (pre + n)))
  ((List.range k).foldl (fun h i => blk h m (64 * i)) iv).toList.flatMap fun x => be 4 x.toNat
/-- The verifier, with the first block of each short hash computed once. -/
def verify (pk ctx msg sig : Str) : Bool := Id.run do
  let sd := pk.take 16; let R := sig.take 16
  let x := R ++ sd ++ sha (R ++ pk ++ [0] ++ le 1 ctx.length ++ ctx ++ msg)
  let dg := sha (x ++ zero 4) ++ sha (x ++ [0, 0, 0, 1])
  let iv := blk IV (arr (zf 64 sd)) 0
  let s := (chunks 16 1068 sig).toArray
  let T := fun (ly tr ty a b c : Nat) (m : Str) => (sha (le 1 ly ++ be 8 tr ++ le 1 ty ++ be 4 a ++ be 4 b ++ be 4 c ++ m) iv 64).take 16
  let climb := fun (ly tr ty kp : Nat) (n : Str) (i h p : Nat) => (List.range h).foldl (fun n k =>
    let j := i / 2 ^ k; let y := s[p + k]!; T ly tr ty kp (k + 1) (j / 2) (if j % 2 = 1 then y ++ n else n ++ y)) n
  let mut tr := val ((dg.drop 25).take 8).reverse % 2 ^ 63
  let mut lf := dg[33]!.1 % 8
  let md := val (dg.take 25).reverse
  let rs := (List.range 33).flatMap fun i => let j := 64 * i + md / 2 ^ (194 - 6 * i) % 64
    climb 0 tr 3 lf (T 0 tr 3 lf 0 j s[1 + 7 * i]!) j 6 (2 + 7 * i)
  let mut n := T 0 tr 4 lf 0 0 rs
  for ly in [0:22] do
    let p := 232 + 38 * ly
    let d := n.flatMap fun b => [b.1 / 16, b.1 % 16]
    let cs := (d.map (15 - ·)).sum
    let c := (d ++ [cs / 256 % 16, cs / 16 % 16, cs % 16]).zipIdx.flatMap fun z =>
      (List.range' z.1 (15 - z.1)).foldl (fun y j => T ly tr 0 lf z.2 j y) s[p + z.2]!
    n := climb ly tr 2 0 (T ly tr 1 lf 0 0 c) lf 3 (p + 35)
    lf := tr % 8; tr := tr / 8
  return sig.length = 17088 ∧ n = pk.drop 16
def slh (pk ctx msg sig : Str) : Bool :=
  82 + ctx.length + msg.length < 2 ^ 61 && pk.length = 32 && ctx.length ≤ 255 && verify pk ctx msg sig

section
open Standards.Fips180 Agree Agree.Sha2 Turbo
abbrev Regs := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

def array (z : Regs) : Array UInt32 :=
  #[z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2]

def step (w : Array UInt32) : Regs → Nat → Regs
  | (a, b, c, d, e, f, g, h), i =>
    let t := h + (rr e 6 ^^^ rr e 11 ^^^ rr e 25) + (e &&& f ^^^ ~~~e &&& g) + KK[i]! + w[i]!
    (t + ((rr a 2 ^^^ rr a 13 ^^^ rr a 22) + (a &&& b ^^^ a &&& c ^^^ b &&& c)), a, b, c, d + t, e, f, g)

theorem blk_eq (s : Array UInt32) (H : Vector (Word 32) 8) (hs : words32 s = H.toList) (P : List UInt8) (i : Nat)
    (hi : 64 * i + 64 ≤ P.length) :
    words32 (Fast.blk s P.toArray (64 * i)) = (SHA256.processBlock H (block64 (bytes8 P) i)).toList := by
  have K : ∀ t < 64, KK[t]!.toBitVec = SHA256.K.toArray.getD t 0 := by decide +kernel
  have e (b p) : Fast.blk s b p = s.zipWith (· + ·) (array ((List.range' 0 64).foldl (step (Sha2.words b p))
      (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!, s[7]!))) := by
    simp only [Fast.blk, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
    generalize hw : List.foldl _ (List.foldl _ (Array.emptyWithCapacity 64) _) _ = w
    rw [show Sha2.words b p = w from hw, show (64 - 0 + 1 - 1) / 1 = 64 from rfl]
    generalize List.range' 0 64 = L
    rfl
  have loop (w) (L : List Nat) (hL : ∀ t ∈ L, t < 64) (z) : eight (array (L.foldl (step w) z)) = L.foldl
      (fun s t => SHA256.round (SHA256.K.toArray.getD t 0) w[t]!.toBitVec s) (eight (array z)) := by
    induction L generalizing z with
    | nil => rfl
    | cons t L ih =>
      obtain ⟨ht, hL⟩ := List.forall_mem_cons.1 hL
      rw [List.foldl_cons, List.foldl_cons, ih hL, ← K t ht]
      refine congrArg (List.foldl _ · L) ?_
      simp only [SHA256.round, eight, Ch, Maj, ← Sigma0_eq, ← Sigma1_eq]
      rfl
  rw [e, ← eight_eq hs]
  refine block_eq (by rw [eight_eq hs, hs]) hi ?_
  rw [← List.range_eq_range', show eight s = eight (array (s[0]!, s[1]!, s[2]!, s[3]!, s[4]!, s[5]!, s[6]!, s[7]!))
    from rfl, ← loop _ _ fun _ => List.mem_range.1]
  generalize List.foldl _ _ _ = z
  rfl

theorem be_eq (k n : Nat) : (be k n).map byte = (bytesBE (n := k) (.ofNat _ n)).toList := by
  have len (k n) : (le k n).length = k := by induction k generalizing n <;> simp [le, *]
  rw [be, List.map_reverse, bytesBE, Vector.toList_reverse]
  refine congrArg _ (List.ext_getElem (by simp [len]) fun i hi _ => BitVec.eq_of_getLsbD_eq fun j hj => ?_)
  have hi : i < k := by simpa [len] using hi
  rw [List.getElem_map, List.getElem_eq_getD 0, show ∀ b, (byte b).getLsbD j = b.1.testBit j from fun _ => rfl, getD_le _ _ _ hi hj]
  simp [bytesLE, hj, BitVec.getLsbD_ofNat, show 8 * i + j < 8 * k by omega, -BitVec.getLsbD_eq_getElem]

theorem sha_from (s : Array UInt32) (H : Vector (Word 32) 8) (hs : words32 s = H.toList) (k : Nat) (d : Str) :
    (sha d s k).map byte = bytes (n := 4) (hashFrom H k (d.map byte)).toList := by
  have p : bytes8 ((zf (64 * ((d.length + 72) / 64) - 8) (d ++ [128]) ++ be 8 (8 * (k + d.length))).map UInt8.ofFin) =
      d.map byte ++ [0x80] ++ .replicate ((119 - (d.map byte).length % 64) % 64) 0 ++
        (bytesBE (n := 8) (.ofNat _ (8 * (k + (d.map byte).length)))).toList := by
    rw [List.length_map, ← be_eq, show (119 - d.length % 64) % 64 = 64 * ((d.length + 72) / 64) - 8 - (d.length + 1) by omega,
      bytes8, List.map_map, show (·.toBitVec) ∘ UInt8.ofFin = byte from rfl]
    simp [zf, zero]; exact ⟨rfl, .inr rfl⟩
  have n := (List.length_map _).symm.trans (congrArg List.length p)
  replace n : _ / 64 = (d.length + 72) / 64 := (congrArg (· / 64) n).trans (by simp; omega)
  rw [hashFrom, ← p, List.length_map, ← blocks_eq (fun s H hs => blk_eq s H hs _) _ (fun _ => List.mem_range.1) s _ hs,
    sha, bytes, List.flatMap_map, List.map_flatMap, n]
  simp only [be_eq, arr, UInt32.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

open Agree Agree.Slh Agree.Sha2 Turbo
/-- Bytes of the standard as a string. -/
def str (X : Bytes) : Str := X.map (·.toFin)

theorem byte_str (X) : (str X).map byte = X := by simp [str, Function.comp_def]

theorem eq_str {x : Str} {X} (h : x.map byte = X) : x = str X := by simp [← h, str, Function.comp_def]

theorem str_append (X Y) : str (X ++ Y) = str X ++ str Y := List.map_append

theorem be_str (k x) : Fast.be k x = str (Slh.be k x) := eq_str (by rw [be_eq, Slh.be, toByte_eq])

theorem val_str (X) : val (str X).reverse = natOfBytesBE X := by
  rw [str, ← List.map_reverse, natOfBytesBE]
  induction X.reverse with
  | nil => rfl
  | cons b X ih => rw [List.map_cons, val, ih]; rfl

theorem sha_str (X) : Fast.sha (str X) = str (Slh.sha X) :=
  eq_str (by rw [sha_from _ Fips180.SHA256.H0 (by decide +kernel), hashFrom_zero, byte_str, Slh.sha])

/-- The short hash under a seed. -/
def T (sd : Str) (l t Y x y z : Nat) (m : Str) : Str :=
  (Fast.sha (le 1 l ++ Fast.be 8 t ++ le 1 Y ++ Fast.be 4 x ++ Fast.be 4 y ++
    Fast.be 4 z ++ m) (Fast.blk Fast.IV (Fast.arr (zf 64 sd)) 0) 64).take 16

theorem T_str (seed : 𝔹 16) (l t Y x y z X) : T (str seed) l t Y x y z (str X) = str (th seed l t Y x y z X) := by
  have e : bytes8 ((zf 64 (str seed)).map UInt8.ofFin) = seed.toList ++ .replicate 48 0 := by
    rw [bytes8, List.map_map, show (·.toBitVec) ∘ UInt8.ofFin = byte from rfl, zf, List.map_append, byte_str]
    simp [str, zero]; rfl
  rw [T, th, str.eq_1 (List.take _ _), List.map_take, ← str, Slh.sha, ← hashFrom_block _ (by simp), ← e,
    show ∀ n, le 1 n = Fast.be 1 n from fun _ => rfl, show ∀ n, le 1 n = Fast.be 1 n from fun _ => rfl]
  simp only [be_str, ← str_append]
  refine congrArg _ (eq_str ?_)
  rw [Fast.arr, sha_from _ _ (blk_eq _ Fips180.SHA256.H0 (by decide +kernel) _ 0 (by simp [zf, zero, str])),
    byte_str]

/-- The digits of a word. -/
def digits (n : Str) : List Nat :=
  let d := n.flatMap fun b => [b.1 / 16, b.1 % 16]
  let cs := (d.map (15 - ·)).sum
  d ++ [cs / 256 % 16, cs / 16 % 16, cs % 16]

/-- For contexts of at most 255 bytes, and messages that SHA-256 takes. -/
theorem verify_eq (M SIG ctx : Bytes) (PK : PublicKey) (pre) (hc : ctx.length ≤ 255) :
    Fast.verify (str PK.bytes) (str ctx) (str M) (str SIG) = slh_verify M SIG ctx PK pre := by
  have pk : PK.bytes.toList = PK.seed.toList ++ PK.root.toList := by simp [PublicKey.bytes]
  have seed : (str PK.bytes).take 16 = str PK.seed := by rw [pk, str_append, List.take_left' (by simp [str, n_eq])]
  have root : (str PK.bytes).drop 16 = str PK.root := by rw [pk, str_append, List.drop_left' (by simp [str, n_eq])]
  have flat (X : Bytes) : X.flatMap (fun b => [b.toFin]) = str X := by simp [str, List.map_eq_flatMap]
  have ck (n) (x : Str) : chunks 16 n x = (List.range n).map fun j => (x.drop (16 * j)).take 16 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp [chunks, ih, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]
  rw [slh_verify, if_neg (by omega), Bool.eq_iff_iff, sha2_verify_iff (fun b => [b.toFin])
    (fun X Y e => by rw [← byte_str X, ← flat, e, flat, byte_str]) _ _ _ _ (th' := T (str PK.seed))
    (digit' := fun x i => (digits x).getD i 0) (σ := ((chunks 16 1068 (str SIG)).toArray[·]!))
    (fun _ _ _ _ _ _ X _ => by rw [flat, flat, T_str])
    (fun X hX i hi => by rw [flat, digit_bytes X hX i hi, digits, str, List.flatMap_map]; rfl)
    fun _ j hj => by rw [flat, str.eq_1 (List.take _ _), List.map_take, List.map_drop]; simp [ck, hj, str], flat]
  generalize hD : hmsg (SIG.take 16) PK.seed PK.root (Slh.be 1 0 ++ Slh.be 1 ctx.length ++ ctx ++ M) = D
  have dg : (let R := (str SIG).take 16
      let x := R ++ str PK.seed ++ Fast.sha (R ++ str PK.bytes ++ [0] ++ le 1 (str ctx).length ++ str ctx ++ str M)
      Fast.sha (x ++ zero 4) ++ Fast.sha (x ++ [0, 0, 0, 1])) = str D := by
    rw [show le 1 (str ctx).length = Fast.be 1 ctx.length by rw [str, List.length_map]; rfl,
      show [0] = Fast.be 1 0 from rfl, show zero 4 = Fast.be 4 0 from rfl,
      show [0, 0, 0, 1] = Fast.be 4 1 from rfl, str.eq_1 SIG, ← List.map_take, ← str, ← hD, hmsg, pk]
    simp only [be_str, ← str_append, sha_str, List.append_assoc]
  simp only [Fast.verify, seed, root, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← T.eq_1, decide_eq_true_eq] at dg ⊢
  simp only [dg]
  refine and_congr (by rw [str, List.length_map]) (iff_of_eq (congrArg (· = _) ?_))
  generalize (chunks 16 1068 (str SIG)).toArray = s
  have cl (l t Y kp i x) (au : Nat → Str) (h) : (List.range h).foldl (fun n k => T (str PK.seed) l t Y kp (k + 1)
      (i / 2 ^ k / 2) (if i / 2 ^ k % 2 = 1 then au k ++ n else n ++ au k)) x =
      (Family.ofHash (T (str PK.seed)) fun x i => (digits x).getD i 0).climb l t Y kp i x au h := by
    refine congrArg (List.foldl · x _) (funext fun n => funext fun k => ?_)
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    split
    · rw [if_neg (by omega)]; rfl
    · rw [if_pos (by omega)]; rfl
  have T16 (l t Y x y z X) : (T (str PK.seed) l t Y x y z X).length = 16 := by
    rw [eq_str (x := X) rfl, T_str]; simp [str, th, length_sha]
  have tr : val (((str D).drop 25).take 8).reverse % 2 ^ 63 = tree D := by
    rw [str, ← List.map_drop, ← List.map_take, ← str, val_str, tree]
  have lf : (str D)[33]!.1 % 8 = Slh.leaf D := by
    simp only [str, Slh.leaf, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases D[33]? <;> rfl
  have ix (i) : val ((str D).take 25).reverse / 2 ^ (194 - 6 * i) % 64 = index D i := by
    rw [str, ← List.map_take, ← str, val_str, index, Nat.shiftRight_eq_div_pow]
  have fo (i k : Nat) : 2 + 7 * i + k = 1 + (7 * i + 1 + k) := by omega
  simp only [tr, lf, ix, fo, cl, Family.root, Family.fors, List.flatMap_def (l := List.range 33),
    show List.range' 0 ((22 - 0 + 1 - 1) / 1) = List.range 22 from List.range_eq_range'.symm]
  generalize hx : T _ 0 _ 4 _ 0 0 _ = x
  rw [show Family.T _ 0 _ 4 _ 0 0 _ = x from hx]
  replace hx : x.length = 16 := hx ▸ T16 ..
  generalize List.range 22 = L, tree D = t, Slh.leaf D = lf
  induction L generalizing x t lf with
  | nil => rfl
  | cons l L ih =>
    have len : (digits x).length = 35 := by simp [digits, List.length_flatMap, List.map_const', hx]
    rw [List.foldl_cons, List.foldl_cons, ← ih _ (by
      rw [Family.layer, Family.climb, List.range_succ (n := 2), List.foldl_append, List.foldl_cons, List.foldl_nil]
      split <;> exact T16 ..), Family.layer]
    simp only [← digits.eq_1, show ∀ k, 232 + 38 * l + 35 + k = 232 + 38 * l + (35 + k) by omega]
    rw [show (digits x).zipIdx = (List.range 35).map fun i => ((digits x).getD i 0, i) from
      List.ext_getElem (by simp [len]) fun i hi _ => by simp [len] at hi; simp [len, hi], List.flatMap_map,
      List.flatMap_def]
    rfl

end Fast

@[csimp] theorem slh_eq_fast : @slh = @Fast.slh := by
  funext pk ctx msg sig
  have e (x : Str) : Fast.str (x.map .ofFin) = x := (Fast.eq_str rfl).symm
  rw [slh, Fast.slh, PublicKeyCheck]
  split
  next h =>
    split
    next l =>
      have l' : pk.length = 32 := (List.length_map _).symm.trans l
      rw [Option.any_some]
      by_cases c : ctx.length ≤ 255
      · rw [← Fast.verify_eq _ _ _ _ _ (by simpa using c), e, e, e, decide_eq_true h, decide_eq_true l', decide_eq_true c]
        refine congrArg (Fast.verify · ctx msg sig) (Fast.eq_str ?_).symm
        refine List.ext_getElem (by simp [l', Agree.Slh.n_eq]) fun i hi _ => ?_
        simp only [PublicKey.bytes, Vector.getElem_toList, Vector.getElem_cast, Vector.getElem_append, Standards.getElem_slice, getElem_first]
        split
        · simp only [Nat.zero_add]
        · simp only [Nat.add_sub_cancel' (Nat.not_lt.1 ‹_›)]
      · rw [slh_verify, if_pos (by simpa using c), decide_eq_false c]; simp
    next l => rw [decide_eq_false (p := pk.length = 32) fun e => l ((List.length_map _).trans e)]; simp
  next h => simp [h]
theorem slh_nil (pk ctx m) : slh pk ctx m [] = false := by simp [slh_eq_fast, Fast.slh, show Fast.verify pk ctx m [] = false from rfl]
end ByteValidator.RefusalTests
