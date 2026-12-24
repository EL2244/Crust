import Agree.Rfc7693
import Standards.Rfc9106.Lemmas
import VerifiedGarbage.Spec.Argon2

/-! RFC 9106. A block is 1024 bytes in the text and 128 words outside, where `parseBlock` leads from one to the other. -/
namespace Agree.Rfc9106
open Standards Standards.Rfc9106
open Standards.Rfc7693 (BLAKE2b range_eq testBit_natOfBytesLE rotr_eq_rotateRight getElem_bytes)
open VG.Spec

/-! ## Encodings and hash functions -/

private theorem wordBytes {n : Nat} (a : Nat) (h) :
    Blake2.wordBytes (.ofNat (8 * n) a) = (bytesLE (.ofNatLT a h : BitVec (8 * n))).toList := by
  rw [BitVec.ofNatLT_eq_ofNat]
  exact List.ext_getElem (by simp [Blake2.wordBytes]) fun i _ _ => by simp [Blake2.wordBytes, bytesLE]

/-- Every number below `2^32`. The outside function reduces larger ones. -/
theorem le32 (a : Nat) (h) : Argon2.le32 a = (LE32 a h).toList := wordBytes (n := 4) a h

/-- Every block: word `j` consists of bytes `8j` to `8j + 7`. -/
theorem parseBlock (X : Block) (j : Nat) (h : j < 128) :
    (Argon2.parseBlock X)[j] = .ofNat 64 (int64 (block 8 X.toList ⟨j, by simpa⟩)) := by
  rw [Argon2.parseBlock, Vector.getElem_ofFn, int64]
  refine (Rfc7693.leWord (V := BLAKE2b) _).trans (congrArg (BitVec.ofNat 64 <| natOfBytesLE <| Vector.toList ·) ?_)
  ext i hi : 1
  simp [block, show 8 * j + i < 1024 by have : i < 8 := hi; omega]

private theorem getLsbD_parseBlock (X : Block) (j i : Nat) (hj : j < 128) (hi : i < 64) :
    (Argon2.parseBlock X)[j].getLsbD i = X[8 * j + i / 8].getLsbD (i % 8) := by
  simp [parseBlock, int64, testBit_natOfBytesLE, BitVec.getLsbD_ofNat, -BitVec.getLsbD_eq_getElem, hi,
    show i / 8 < 8 by omega, show 8 * j + i / 8 < 1024 by omega]

private theorem serialize_eq (x : Argon2.Block) :
    ∃ X : Block, Argon2.serialize x = X.toList ∧ Argon2.parseBlock X = x := by
  refine ⟨Standards.Rfc7693.bytes (V := BLAKE2b) x, Rfc7693.wordBytes (V := BLAKE2b) x, ?_⟩
  refine Vector.ext fun j hj => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := getElem_bytes (V := BLAKE2b) x (8 * j + i / 8) (show _ < 1024 by omega)
  rw [getLsbD_parseBlock _ _ _ hj hi, this]
  simp [show BLAKE2b.w / 8 = 8 from rfl, show (8 * j + i / 8) / 8 = j by omega, show 8 * (i / 8 % 8) + i % 8 = i by omega,
    show i % 8 < 8 by omega]

/-- Every outside block comes from a block of bytes. -/
theorem parseBlock_serialize (x : Argon2.Block) :
    (Argon2.serialize x).length = 1024 ∧ Argon2.parseBlock (Argon2.serialize x) = x := by
  obtain ⟨X, e, h⟩ := serialize_eq x
  rw [e, h]; simp

/-- Every block. -/
theorem serialize (X : Block) : Argon2.serialize (Argon2.parseBlock X) = X.toList := by
  obtain ⟨Y, e, h⟩ := serialize_eq (Argon2.parseBlock X)
  refine e.trans (congrArg Vector.toList (Vector.ext fun k hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_))
  have get (X : Block) := getLsbD_parseBlock X (k / 8) (8 * (k % 8) + i) (by omega) (by omega)
  simp only [show 8 * (k / 8) + (8 * (k % 8) + i) / 8 = k by omega, show (8 * (k % 8) + i) % 8 = i by omega] at get
  rw [← get, ← get, h]

theorem zeroBlock : Argon2.zeroBlock = Argon2.parseBlock (ZERO 1024) :=
  Vector.ext fun j hj => BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [getLsbD_parseBlock _ _ _ hj hi]; simp [Argon2.zeroBlock]

/-- Every pair of blocks. -/
theorem xorBlock (X Y : Block) :
    Argon2.xorBlock (Argon2.parseBlock X) (Argon2.parseBlock Y) = Argon2.parseBlock (X ^^^ Y : Block) :=
  Vector.ext fun j hj => BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [Argon2.xorBlock, Vector.getElem_zipWith, BitVec.getLsbD_xor]
    simp only [getLsbD_parseBlock _ _ _ hj hi]
    rw [← BitVec.getLsbD_xor]; exact congrArg (BitVec.getLsbD · _) (Vector.getElem_zipWith ..).symm

/-- Outputs of 1 to 64 bytes, and strings within the limit of BLAKE2b. -/
theorem H (x : Nat) (A : Bytes) (h) : Argon2.H x A = (H x A h).toList :=
  Rfc7693.blake2b x [] A ⟨h.1.1, h.1.2, by simp, h.2⟩

private theorem longHash (last n : Nat) (V1 : Vector Byte 64) (h : 1 ≤ last ∧ last ≤ 64) :
    Argon2.longHash last (n + 1) V1 =
      (V V1 (n + 1)).toList.flatMap (·.toList.take 32) ++ Standards.Rfc9106.H last (V V1 (n + 1))[n] := by
  have shift (V1 : Vector Byte 64) (n i : Nat) (h : i < n) :
      (V V1 (n + 1))[i + 1] = (V (Standards.Rfc9106.H 64 V1) n)[i] := by
    induction i with
    | zero => rw [getElem_V_succ, getElem_V_zero, getElem_V_zero]
    | succ i ih => rw [getElem_V_succ, ih (by omega), getElem_V_succ]
  induction n generalizing V1 with
  | zero => simp [Argon2.longHash, V, ← H]
  | succ n ih =>
    have : (V V1 (n + 2)).toList = V1 :: (V (Standards.Rfc9106.H 64 V1) (n + 1)).toList :=
      List.ext_getElem (by simp) fun
        | 0, _, _ => getElem_V_zero _ _ (by omega)
        | i + 1, h, _ => shift _ _ _ (by simpa using h)
    rw [Argon2.longHash, H _ _ (by simp), ih, this, shift, List.flatMap_cons, List.append_assoc]

/-- Outputs of 1 to `2^32 - 1` bytes, and strings within the limit of BLAKE2b. -/
theorem hPrime (T : Nat) (A : Bytes) (h) : Argon2.hPrime T A = (H' T A h).toList := by
  rw [Argon2.hPrime, le32 T h.1.2]
  split
  · rw [H'_short T A ⟨⟨h.1.1, ‹_›⟩, h.2⟩, ← H]
  · obtain ⟨r, hr, e⟩ := H'_long T A ⟨⟨by omega, h.1.2⟩, h.2⟩
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    simp only [show (T + 31) / 32 - 2 = n + 1 by omega]
    rw [e, H _ _ (by simp; omega), longHash _ _ _ (by omega)]; rfl

/-! ## The compression function -/

/-- Every pair of words. -/
theorem addMul (a b : BitVec 64) : Argon2.addMul a b = a + b + 2 * trunc a * trunc b := rfl

/-- Every sixteen words and every four different places among them. -/
theorem GB (v : Vector (BitVec 64) 16) (a b c d : Fin 16) (h : [a, b, c, d].Nodup) : Argon2.GB v a b c d =
    let x := Standards.Rfc9106.GB v[a] v[b] v[c] v[d]
    (((v.set a x.1).set b x.2.1).set c x.2.2.1).set d x.2.2.2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Fin.ext_iff, not_or] at h
  simp only [Standards.Rfc9106.GB, rotr_eq_rotateRight, ← addMul, Id.run_pure, Argon2.GB, Fin.getElem_fin]
  simp (disch := omega) only [Vector.getElem_set_self, Vector.getElem_set_ne]
  ext i : 1
  simp only [Vector.getElem_set]
  repeat' split
  all_goals first | rfl | omega

/-- The words `v_0, v_1, …` of 3.6, two for each register. -/
def words {n : Nat} (S : Vector Register n) : Vector (BitVec 64) (2 * n) :=
  .ofFn fun j => if j.val % 2 = 0 then (halves S[j.val / 2]).1 else (halves S[j.val / 2]).2

private theorem val_ofNat (n : Nat) : (no_index (OfNat.ofNat n) : Fin 16).val = n % 16 := rfl

/-- Every eight registers. -/
theorem permute (S : Vector Register 8) : Argon2.permute (words S) = words (P S) := by
  have list (S : Vector Register 8) : words S = #v[(halves S[0]).1, (halves S[0]).2, (halves S[1]).1, (halves S[1]).2,
      (halves S[2]).1, (halves S[2]).2, (halves S[3]).1, (halves S[3]).2, (halves S[4]).1, (halves S[4]).2,
      (halves S[5]).1, (halves S[5]).2, (halves S[6]).1, (halves S[6]).2, (halves S[7]).1, (halves S[7]).2] := rfl
  rewrite [list, list, P_eq_words]
  simp (disch := decide) only [Argon2.permute, GB, halves_append, Fin.getElem_fin, val_ofNat, Nat.reduceMod,
    Vector.set_mk, List.set_toArray, List.set_cons_zero, List.set_cons_succ, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ]

/-- A loop over eight sets of sixteen places, where place `k` is number `g k` of set `f k`. -/
private theorem permuteAt (index : Fin 8 → Fin 16 → Fin 128) (f : Fin 128 → Fin 8) (g : Fin 128 → Fin 16)
    (h : ∀ i j k, index i j = k ↔ i = f k ∧ j = g k) (x : Argon2.Block) :
    (List.finRange 8).foldl (fun x i => Argon2.permuteAt (index i) x) x =
      .ofFn fun k => (Argon2.permute (.ofFn fun j => x[index (f k) j]))[g k] := by
  have set (i k) (v : Vector (BitVec 64) 16) (l : List (Fin 16)) (x : Argon2.Block) :
      (l.foldl (fun x j => x.set (index i j) v[j]) x)[k] = if i = f k ∧ g k ∈ l then v[g k] else x[k] := by
    induction l generalizing x with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons, ih]
      simp only [Fin.getElem_fin, Vector.getElem_set, Fin.val_inj, h, List.mem_cons]; grind
  have one (i k) (x : Argon2.Block) : (Argon2.permuteAt (index i) x)[k] =
      if i = f k then (Argon2.permute (.ofFn fun j => x[index i j]))[g k] else x[k] := by
    rw [Argon2.permuteAt, set]; simp only [List.mem_finRange, and_true]
  have all (l : List (Fin 8)) (hl : l.Nodup) (x : Argon2.Block) (k : Fin 128) :
      (l.foldl (fun x i => Argon2.permuteAt (index i) x) x)[k] =
        if f k ∈ l then (Argon2.permute (.ofFn fun j => x[index (f k) j]))[g k] else x[k] := by
    induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldl_cons, ih hl.2]
      simp only [one, ← ((h _ _ _).1 rfl).1, List.mem_cons]
      by_cases e : i = f k
      · simp [← e, hl.1]
      · simp [e, Ne.symm e]
  exact Vector.ext fun k hk => (all _ (List.nodup_finRange 8) x ⟨k, hk⟩).trans (by simp)

/-- Every block: its words are those of its registers. -/
theorem words_registers (X : Block) : Argon2.parseBlock X = words (registers X) :=
  Vector.ext fun j hj => BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [getLsbD_parseBlock _ _ _ hj hi, words, Vector.getElem_ofFn]
    dsimp only
    split <;> simp only [halves, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] <;>
      rw [getLsbD_registers _ _ _ _ (by omega)]
    all_goals exact congr (congrArg _ (by congr 1; omega)) (by omega)

/-- Every pair of blocks. -/
theorem compress (X Y : Block) :
    Argon2.compress (Argon2.parseBlock X) (Argon2.parseBlock Y) = Argon2.parseBlock (G X Y) := by
  have row (R : Vector Register 64) (i : Fin 8) : (Vector.ofFn fun j => (words R)[Argon2.rowIndex i j]) =
      words (.ofFn fun j : Fin 8 => R[8 * i.val + j]) := by
    ext j hj : 1
    simp [words, Argon2.rowIndex, show (16 * i.val + j) % 2 = j % 2 by omega,
      show (16 * i.val + j) / 2 = 8 * i + j / 2 by omega]
  have column (R : Vector Register 64) (i : Fin 8) : (Vector.ofFn fun j => (words R)[Argon2.colIndex i j]) =
      words (.ofFn fun j : Fin 8 => R[8 * j.val + i]) := by
    ext j hj : 1
    simp [words, Argon2.colIndex, show (16 * (j / 2) + 2 * i.val + j) % 2 = j % 2 by omega,
      show (16 * (j / 2) + 2 * i.val + j % 2) / 2 = 8 * (j / 2) + i by omega]
  rw [Argon2.compress, G, xorBlock, ← xorBlock (ofRegisters _), words_registers (ofRegisters _), registers_ofRegisters,
    permuteAt Argon2.rowIndex (fun k => ⟨k / 16, by omega⟩) (fun k => ⟨k % 16, by omega⟩)
      (by simp only [Argon2.rowIndex, Fin.ext_iff]; omega),
    permuteAt Argon2.colIndex (fun k => ⟨k % 16 / 2, by omega⟩) (fun k => ⟨2 * (k / 16) + k % 2, by omega⟩)
      (by simp only [Argon2.colIndex, Fin.ext_iff]; omega), words_registers]
  unfold core
  extract_lets rows Q columns
  have : (Vector.ofFn fun k : Fin 128 => (Argon2.permute (.ofFn fun j =>
      (words (registers (X ^^^ Y)))[Argon2.rowIndex ⟨k / 16, by omega⟩ j]))[(⟨k % 16, by omega⟩ : Fin 16)]) = words Q := by
    ext k hk : 1
    simp only [row, permute]
    simp [words, Q, rows, show k / 2 / 8 = k / 16 by omega, show k % 16 / 2 = k / 2 % 8 by omega]
  rw [this]
  refine congrFun (congrArg Argon2.xorBlock (Vector.ext fun k hk => ?_)) _
  simp only [column, permute]
  simp [words, columns, show k % 16 / 2 = k / 2 % 8 by omega,
    show (2 * (k / 16) + k % 2) / 2 = k / 2 / 8 by omega]

/-! ## Parameters -/

/-- The types `y`. -/
def variant : Fin 3 → Argon2.Variant
  | 0 => .d
  | 1 => .i
  | 2 => .id

theorem code (y : Fin 3) : (variant y).code = y := match y with | 0 | 1 | 2 => rfl

/-- The inputs that are numbers, in the outside form. -/
def params (I : Inputs) : Argon2.Params := ⟨variant I.y, I.t, I.m, I.p, I.T⟩

/-- The outside condition on the inputs is that of 3.1. -/
theorem valid (π : Argon2.Params) (P S K X : Bytes) : Argon2.valid π P.length S.length K.length X.length ↔
    ∃ I : Inputs, params I = π ∧ I.P = P ∧ I.S = S ∧ I.K = K ∧ I.X = X := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ : ∃ y, variant y = π.variant :=
      match π.variant with | .d => ⟨0, rfl⟩ | .i => ⟨1, rfl⟩ | .id => ⟨2, rfl⟩
    refine ⟨{ P, S, K, X, y, p := π.lanes, T := π.tagLen, m := π.memory, t := π.passes, range := ?_ },
      ?_, rfl, rfl, rfl, rfl⟩
    · simp only [Argon2.valid] at h; simp only [true_and]; omega
    · simp only [params, hy]
  · rintro ⟨I, rfl, rfl, rfl, rfl, rfl⟩
    have := I.range; simp only [Argon2.valid, params]; omega

variable [I : Inputs]

/-- All inputs that 3.1 admits, here and below. -/
theorem sizes : (params I).blocks = m' ∧ (params I).laneLen = q ∧ (params I).segmentLen = q / SL := ⟨rfl, rfl, rfl⟩

theorem initialHash : Argon2.initialHash (params I) I.P I.S I.K I.X = H0.toList := by
  have := I.range
  rw [H0, ← H, Argon2.initialHash]
  simp only [← le32, params, code, this.2.2.2.2.2.2.1, show (0x13 : Byte).toNat = 0x13 from rfl]

/-! ## Indexing -/

/-- `J_1` and `J_2` are the halves of one word outside. -/
def pair (x : BitVec 64) : Nat × Nat := ((x &&& 0xffffffff).toNat, (x >>> 32).toNat)

omit I in
private theorem pair_int64 (X : Vector Byte 8) : pair (.ofNat 64 (int64 X)) = Argon2i.J X := by
  refine Prod.ext (Nat.eq_of_testBit_eq fun n => ?_) (Nat.eq_of_testBit_eq fun n => ?_)
  · rw [pair, show (_ &&& _ : BitVec 64).toNat = _ from toNat_trunc _, Nat.testBit_mod_two_pow]
    by_cases h : n < 32
    · simp [BitVec.testBit_toNat, BitVec.getLsbD_ofNat, -BitVec.toNat_ofNat, -BitVec.getLsbD_eq_getElem,
        Argon2i.J, int32, int64, extract, testBit_natOfBytesLE, h, show n < 64 by omega,
        show n / 8 < 4 by omega, show n / 8 < 8 by omega]
    · simp [Argon2i.J, int32, testBit_natOfBytesLE, h, show 4 ≤ n / 8 by omega]
  · rw [pair, BitVec.testBit_toNat, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
    by_cases h : n < 32
    · simp [Argon2i.J, int32, int64, extract, testBit_natOfBytesLE, show 32 + n < 64 by omega, show n / 8 < 4 by omega,
        show (32 + n) / 8 = 4 + n / 8 by omega, show (32 + n) % 8 = n % 8 by omega, show 4 + n / 8 < 8 by omega]
    · simp [Argon2i.J, int32, testBit_natOfBytesLE, show ¬32 + n < 64 by omega, show 4 ≤ n / 8 by omega]

/-- Every pass, lane, slice and place in the segment. -/
theorem addressBlock (r : Fin t) (l : Fin p) (sl : Fin SL) (k : Fin (q / SL)) :
    (Argon2.addressBlock (params I) r l sl (k / 128 + 1))[k.val % 128]'(Nat.mod_lt _ (by decide)) =
      .ofNat 64 (int64 (Argon2i.X r l sl)[k]) := by
  have input (a b c d e f g : BitVec 64) : Argon2.serialize (Argon2.zeroBlock |>.set 0 a |>.set 1 b |>.set 2 c
      |>.set 3 d |>.set 4 e |>.set 5 f |>.set 6 g) =
      [a, b, c, d, e, f, g].flatMap Blake2.wordBytes ++ .replicate 968 0 := by
    rw [← show (List.replicate 121 0).flatMap (Blake2.wordBytes (w := 64)) = .replicate 968 0 by decide +kernel,
      ← List.flatMap_append]; rfl
  have le64 (a h) : Blake2.wordBytes (.ofNat 64 a) = (LE64 a h).toList := wordBytes (n := 8) a h
  rw [Fin.getElem_fin, getElem_X, ← parseBlock, ← compress, ← compress, ← zeroBlock, Argon2.addressBlock]
  refine congrArg (fun x => (Argon2.compress _ (Argon2.compress _ x))[k.val % 128]'_) ?_
  refine (parseBlock_serialize _).2.symm.trans (congrArg _ ((input ..).trans ?_))
  simp only [Argon2i.Z, Vector.toList_append, ← le64, params, code, Vector.toList_replicate]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl

/-- Every pass and slice, and all values from which the two numbers may come. -/
theorem independent (r : Fin t) (sl : Fin SL) (previous : Block) (X : Vector Byte 8) :
    pair (if Argon2.independent (params I) r sl then .ofNat 64 (int64 X) else (Argon2.parseBlock previous)[0]) =
      J r sl previous X := by
  have : pair (Argon2.parseBlock previous)[0] = Argon2d.J previous := by
    rw [parseBlock, pair_int64]
    simp [Argon2i.J, Argon2d.J, int32, extract, List.take_take, List.drop_take]
  have type : ∀ y, (variant y == .i) = decide (y = 1) ∧ (variant y == .id) = decide (y = 2) := by decide
  rw [apply_ite pair, this, pair_int64]
  simp only [J, Argon2.independent, params, type]
  grind

/-- Every block and every lane of the reference block. -/
theorem referenceCount (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (l : Fin p) :
    Argon2.referenceCount (params I) r sl k (l.val == i.val) = (W r i sl k l).length := by
  have := Standards.Rfc9106.sizes
  have : sl.val < 4 := sl.isLt
  simp only [W_eq, run, List.length_map, List.length_range', size, Argon2.referenceCount, sizes, beq_iff_eq, Fin.val_inj,
    SL, Nat.mul_comm sl.val]
  by_cases r0 : r.val = 0
  · rw [show min 3 (4 * r.val + sl) = sl by omega]; grind
  · rw [show min 3 (4 * r.val + sl) = 3 by omega]; grind

/-- Every block that steps 5 and 6 compute, and every word. -/
theorem reference (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (x : BitVec 64) (h) :
    Argon2.reference (params I) r i sl k x = (reference r i sl k (pair x) h).map (·.val) (·.val) := by
  obtain ⟨_, e⟩ := reference_eq r i sl k (pair x) h
  have l : (if r.val = 0 ∧ sl.val = 0 then i.val else (x >>> 32).toNat % (params I).lanes) = lane r i sl (pair x).2 := by
    simp only [lane, Fin.ext_iff (b := 0), apply_ite Fin.val]; rfl
  have : sl.val < 4 := sl.isLt
  rw [e]
  simp only [Argon2.reference, l, referenceCount, W_eq, run, List.length_map, List.length_range', Prod.map, zz,
    Fin.val_ofNat, sizes, Nat.pow_two, pair, SL]
  congr 1
  split
  · rw [show 4 * r.val + sl - 3 = 0 by omega, Nat.mul_zero]
  · rw [show 4 * r.val + sl - 3 = 4 * (r - 1) + (sl + 1) by omega, q_mul, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_add_mod,
      Nat.mul_comm]

/-! ## The memory and the passes -/

/-- The matrix `B` in the outside form: one array, lane after lane. -/
def memory (B : Memory) : Array Argon2.Block := (B.flatten.map fun X : Block => Argon2.parseBlock X).toArray

private theorem place (i : Fin p) (j : Fin q) : i * q + j < p * q ∧ (i * q + j) / q = i ∧ (i * q + j) % q = j := by
  have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt i.isLt)
  have := j.isLt
  refine ⟨by rw [Nat.succ_mul] at *; omega, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this]; rfl
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt this]

private theorem memory_get (B : Memory) (i : Fin p) (j : Fin q) :
    (memory B)[i * q + j]? = some (Argon2.parseBlock B[i][j]) := by
  simp [memory, place, Nat.mod_eq_of_lt j.isLt]

private theorem memory_ext (B : Memory) (M : Array Argon2.Block) (h : M.size = p * q)
    (e : ∀ (i : Fin p) (j : Fin q), M[i * q + j]? = some (Argon2.parseBlock B[i][j])) : M = memory B := by
  refine Array.ext_getElem? fun n => ?_
  by_cases c : n < p * q
  · have hq := Nat.pos_of_neZero q
    have := (e ⟨n / q, Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ c)⟩ ⟨n % q, Nat.mod_lt _ hq⟩).trans (memory_get ..).symm
    simpa only [Nat.div_add_mod'] using this
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by simp [memory]; omega)]

private theorem memory_put (B : Memory) (i : Fin p) (j : Fin q) (X : Block) :
    (memory B).set! (i * q + j) (Argon2.parseBlock X) = memory (B.put i j X) := by
  refine memory_ext _ _ (by simp [memory]) fun l z => ?_
  have : i * q + j = l * q + z ↔ l = i ∧ z = j := by have := place i j; have := place l z; grind
  rw [getElem_put, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, memory_get]
  simp only [this]; split <;> simp [memory, place]

/-- Every value of `H_0`. -/
theorem initMemory (H0 : Vector Byte 64) : (Argon2.initMemory (params I) H0).memory = memory (start H0) := by
  have := I.range
  refine memory_ext _ _ (by simp [Argon2.initMemory, sizes, m'_spec]) fun i j => ?_
  simp only [Argon2.initMemory, sizes, getElem_start, ← m'_spec.2.2.2]
  rw [Array.getElem?_map, List.getElem?_toArray, List.getElem?_range (place i j).1]
  simp only [Option.map_some, place, zeroBlock]
  split
  · rw [← hPrime, le32 _ (by omega), le32 _ (by omega)]
  · rfl

variable {s : Argon2.FillState} {B : Memory}

private abbrev Holds (s : Argon2.FillState) (B : Memory) : Prop := s.memory = memory B

private theorem fillBlock (r : Fin t) (sl : Fin SL) (i : Fin p) (k : Fin (q / SL)) (h : s.memory = memory B) :
    (Argon2.fillBlock (params I) r sl i k s).memory = memory (fillBlock r sl i (Argon2i.X r i sl) B k) := by
  have := Standards.Rfc9106.sizes
  have j : sl * (q / SL) + k = (column sl k).val := by rw [Nat.mul_comm]; rfl
  have prev : ((column sl k).val + q - 1) % q = previous (column sl k) := by
    have := (column sl k).isLt
    rw [val_previous]; split
    · rw [Nat.mod_eq_of_lt] <;> omega
    · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega
  have skip : (r.val = 0 ∧ sl.val = 0 ∧ k.val < 2) ↔ ¬(r.val = 0 → 2 ≤ (column sl k).val) := by
    rw [← j]; cases sl.val <;> simp [Nat.succ_mul] <;> omega
  simp only [Argon2.fillBlock, Standards.Rfc9106.fillBlock, skip, ite_not]
  split
  · next c =>
    simp only [sizes, j, prev, h, memory_get, Option.getD_some, addressBlock, reference _ _ _ _ _ c, independent, Prod.map,
      compress, xorBlock, ← apply_ite fun X : Block => Argon2.parseBlock X, memory_put, Memory.at]
  · exact h

/-- Every memory, here and below. The outside state also records the references, which the text does not. -/
theorem fillSegment (r : Fin t) (sl : Fin SL) (i : Fin p) (h : s.memory = memory B) :
    ((List.range (params I).segmentLen).foldl (fun s k => Argon2.fillBlock (params I) r sl i k s) s).memory =
      memory (fillSegment B r sl i) := by
  rw [fillSegment_eq, sizes.2.2, range_eq, List.foldl_map]
  exact List.foldl_rel (r := Holds) h fun k _ _ _ => fillBlock r sl i k

theorem fillPass (r : Fin t) (h : s.memory = memory B) :
    (Argon2.fillPass (params I) s r).memory = memory (pass B r) := by
  rw [pass_eq, Argon2.fillPass, range_eq 4, List.foldl_map, range_eq (params I).lanes]
  simp only [List.foldl_map]
  exact List.foldl_rel (r := Holds) h fun sl _ _ _ h =>
    List.foldl_rel (r := Holds) h fun i _ _ _ => fillSegment r sl i

theorem finish (B : Memory) :
    Argon2.finish (params I) (memory B) = (H' T (C B) (by have := I.range; bound)).toList := by
  have last (i : Fin p) : (i + 1) * q - 1 = i * q + previous 0 := by
    have := Standards.Rfc9106.sizes; rw [val_previous, Nat.succ_mul]; simp; omega
  rw [Argon2.finish, C_eq, ← hPrime, ← serialize, range_eq, List.foldl_map, zeroBlock]
  refine congrArg (Argon2.hPrime T <| Argon2.serialize ·)
    (List.foldl_hom (fun X : Block => Argon2.parseBlock X) fun C i => ?_)
  rw [sizes.2.1, last i, memory_get B i, Option.getD_some, xorBlock]

omit I in
/-- The tag, for all inputs that 3.1 admits. By `valid`, these are the inputs that the outside file calls valid. -/
theorem derive (I : Inputs) : Argon2.derive (params I) I.P I.S I.K I.X = (Argon2 I).toList := by
  rw [Argon2_eq, ← finish, Argon2.derive, Argon2.fill, initialHash, range_eq, List.foldl_map]
  exact congrArg _ (List.foldl_rel (r := Holds) (initMemory _) fun r _ _ _ => fillPass r)

end Agree.Rfc9106
