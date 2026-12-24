import Standards.Sp800232.Lemmas
import Standards.Sp800232Second

/-! The two texts of SP 800-232 are equal, definition by definition. The left sides are those of the second. -/
namespace Standards.Sp800232Second

/-! ## 2 Preliminaries -/

theorem sub_eq {n : Nat} (X : Bits) (i : Nat) (j : Int) (h) : sub (n := n) X i j h = Sp800232.slice X i j h.symm := rfl

theorem int64_eq : @int64 = @Sp800232.int64 := rfl

theorem parse_eq : @parse = @Sp800232.parse := by
  funext X r _
  simp only [parse, Sp800232.parse, sub, block, Nat.mul_comm r]; rfl

theorem pad_eq {n : Nat} (X : Bits) (r : Nat) [NeZero r] (h : r * (X.length / r + 1) = n) :
    (pad X r).cast h = Sp800232.pad X r h.symm := by
  subst h
  refine Vector.toList_inj.1 ?_
  simp only [pad, Sp800232.pad, Vector.toList_cast, Vector.toList_append, toList_first, List.take_length]
  exact (List.take_of_length_le (by simp [← length_pad]; omega)).symm

theorem assign_eq {n : Nat} (S : State) (i : Nat) (j : Int) (Y : Vector Bool n) (h h') :
    assign S i j Y h = Sp800232.assign S i j Y h' := rfl

/-! ## 3 Ascon permutations -/

theorem word_eq : word = Sp800232.word := rfl
theorem toState_eq : toState = Sp800232.state := rfl
theorem toWords_eq : toWords = Sp800232.words := rfl
theorem const_eq : const = Sp800232.const := rfl
theorem c_eq : @c = @Sp800232.c := rfl
theorem p_C_eq : p_C = Sp800232.p_C := rfl
theorem SBOX_eq : SBOX = Sp800232.SBOX := Sp800232.Table6.SBOX_eq
theorem p_S_eq : p_S = Sp800232.p_S := by unfold p_S; rw [SBOX_eq]; rfl
theorem Sigma_eq : [Sigma0, Sigma1, Sigma2, Sigma3, Sigma4] =
    [Sp800232.Sigma0, Sp800232.Sigma1, Sp800232.Sigma2, Sp800232.Sigma3, Sp800232.Sigma4] := rfl
theorem p_L_eq : p_L = Sp800232.p_L := rfl
theorem p_eq : p = Sp800232.p := by unfold p; rw [p_S_eq]; rfl
theorem Ascon_p_eq : @Ascon_p = @Sp800232.Ascon_p := by unfold Ascon_p; rw [p_eq]; rfl

/-! ## 4 Ascon-AEAD128 -/

theorem enc_eq : Ascon_AEAD128.enc = Sp800232.Ascon_AEAD128.enc := by
  funext K N A P
  simp only [Ascon_AEAD128.enc, parse_eq, pad_eq, Ascon_p_eq]; rfl

theorem isTagLength_iff (lam : Nat) : IsTagLength lam ↔ Sp800232.TagLength lam := ⟨fun h => ⟨h⟩, fun h => h.1⟩

theorem truncate_eq (T : Vector Bool 128) (lam : Nat) [h : Sp800232.TagLength lam] :
    truncate T lam h.1 = Sp800232.truncate lam T := rfl

theorem dec_eq {lam : Nat} [h : Sp800232.TagLength lam] (K N : Vector Bool 128) (A C : Bits) (T : Vector Bool lam) :
    Ascon_AEAD128.dec K N A C T h.1 = Sp800232.Ascon_AEAD128.dec K N A C T := by
  simp only [Ascon_AEAD128.dec, parse_eq, pad_eq, Ascon_p_eq]; rfl

theorem E_eq : E = Sp800232.E := by
  funext KK' N A P
  simp only [E, enc_eq]; rfl

theorem D_eq {lam : Nat} [h : Sp800232.TagLength lam] (KK' : Vector Bool 256) (N : Vector Bool 128) (A C : Bits)
    (T : Vector Bool lam) : D KK' N A C T h.1 = Sp800232.D KK' N A C T :=
  dec_eq ..

/-! ## 5 Hash and extendable output functions -/

theorem Ascon_Hash256_eq : Ascon_Hash256 = Sp800232.Ascon_Hash256 := by
  funext M
  simp only [Ascon_Hash256, parse_eq, pad_eq, Ascon_p_eq]; rfl

theorem Ascon_XOF128_eq : @Ascon_XOF128 = @Sp800232.Ascon_XOF128 := by
  funext M L h
  simp only [Ascon_XOF128, parse_eq, pad_eq, Ascon_p_eq]; rfl

theorem Ascon_CXOF128_eq : @Ascon_CXOF128 = @Sp800232.Ascon_CXOF128 := by
  funext M L Z h
  have push {α : Type} {n : Nat} (x y : α) (X : Vector α n) (i : Fin (n + 1 + 1)) (h) :
      ((#v[x] ++ X).push y)[i]'h = ((#v[x] ++ X.push y).cast (m := n + 1 + 1) (by omega))[i] := by
    simp [Vector.getElem_push, Vector.getElem_append]
  simp only [Ascon_CXOF128, parse_eq, pad_eq, Ascon_p_eq, push]; rfl

/-! ## A and B -/

theorem IV_eq : IV = Sp800232.initialValue := rfl

theorem IVs_eq : [Ascon_AEAD128.IV, Ascon_Hash256.IV, Ascon_XOF128.IV, Ascon_CXOF128.IV] =
    [Sp800232.Ascon_AEAD128.IV, Sp800232.Ascon_Hash256.IV, Sp800232.Ascon_XOF128.IV, Sp800232.Ascon_CXOF128.IV] := by
  decide +kernel

/-! The first text has no definitions for A.1 and A.2. These are the operations on strings that they implement. -/

theorem getElem_congr {m n i i' j j' : Nat} (S : Vector (BitVec n) m) (e : i = i') (e' : j = j') (hi hi' hj hj') :
    (S[i]'hi)[j]'hj = (S[i']'hi')[j']'hj' := by subst e e'; rfl

theorem getElem_toState (S : Words) (k : Nat) (h : k < 320) : (toState S)[k] = S[k / 64][k % 64] := by
  show (_ : Vector Bool (64 + 64 + 64 + 64 + 64))[k] = _
  simp only [toState, Vector.getElem_append, getElem_bitsLsb]
  repeat' split
  all_goals apply getElem_congr <;> omega

theorem getElem_word (X : Vector Bool 64) (j : Nat) (h : j < 64) : (word X)[j] = X[j] := by
  simp [word, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, h]

theorem getElem_toWords (S : State) (i j : Nat) (hi : i < 5) (hj : j < 64) : (toWords S)[i][j] = S[64 * i + j] := by
  simp [toWords, getElem_word, sub]

theorem write_eq (S : Words) : write S = bytesOfBitsLsb (n := 40) (Sp800232.state S) := by
  ext k hk j hj
  have get (x : Word) (i : Nat) (hi : i < 8) : (bytesLE (n := 8) x)[i][j] = x[8 * i + j] := by
    simp [bytesLE, BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (show 8 * i + j < 64 by omega)]
  have : (bytesOfBitsLsb (n := 40) (toState S))[k][j] = (toState S)[8 * k + j] := by
    simp [bytesOfBitsLsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hj]
  rw [← toState_eq, this, getElem_toState]
  show (_ : Vector Byte (8 + 8 + 8 + 8 + 8))[k][j] = _
  simp only [write, Vector.getElem_append]
  repeat' split
  all_goals rw [get]; apply getElem_congr <;> omega

theorem natOfBytesLE_eq (X : Bytes) : natOfBytesLE X = natOfBitsLsb (bitsOfBytesLsb X) := by
  induction X with
  | nil => rfl
  | cons b X ih =>
    rw [show bitsOfBytesLsb (b :: X) = (bitsLsb b).toList ++ bitsOfBytesLsb X from rfl, natOfBitsLsb_append, ← ih]
    simp [natOfBitsLsb_bitsLsb, natOfBytesLE]

theorem getElem_bitsOfBytesLsb (Y : Bytes) (k : Nat) (h) :
    (bitsOfBytesLsb Y)[k]'h = (Y[k / 8]'(by simp at h; omega))[k % 8] := by
  induction Y generalizing k with
  | nil => simp at h
  | cons b Y ih =>
    simp only [show bitsOfBytesLsb (b :: Y) = (bitsLsb b).toList ++ bitsOfBytesLsb Y from rfl,
      List.getElem_append, Vector.length_toList]
    split
    · simp [show k / 8 = 0 by omega, show k % 8 = k by omega]
    · rw [ih]; simp [show k / 8 = (k - 8) / 8 + 1 by omega, show (k - 8) % 8 = k % 8 by omega]

theorem load_eq (X : Vector Byte 40) : load X = Sp800232.words (first 320 (bitsOfBytesLsb X)) := by
  ext i hi j hj
  rw [← toWords_eq, getElem_toWords _ _ _ hi hj]
  simp [load, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, natOfBytesLE_eq, testBit_natOfBitsLsb, hj,
    getElem_bitsOfBytesLsb]
  simp only [BitVec.getLsbD_eq_getElem (Nat.mod_lt _ (by omega : 0 < 8))]
  apply getElem_congr <;> omega

theorem padWord_eq (X : Bits) (n : Fin 8) (h : X.length = 8 * n) :
    padWord (.ofNat 64 (natOfBitsLsb X)) n = Sp800232.word (Sp800232.pad X 64) := by
  ext j hj
  rw [← word_eq, getElem_word]
  simp [padWord, Sp800232.pad, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hj,
    List.getElem_append, List.getElem_cons]
  grind [Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem separate_eq (S : Words) :
    separate S = Sp800232.words (Sp800232.state S ^^^ (zeros 319 ++ #v[(1 : Bool)])) := by
  ext i hi j hj
  have top : ∀ j : Fin 64, (0x8000000000000000 : Word).getLsbD j = decide (j.val = 63) := by decide
  have last : (zeros 319 ++ #v[(1 : Bool)])[64 * i + j] = decide (64 * i + j = 319) := by
    rw [Vector.getElem_append]; split <;> simp <;> omega
  rw [← toWords_eq, getElem_toWords _ _ _ hi hj, ← toState_eq, getElem_xor, last, getElem_toState,
    getElem_congr S (i' := i) (j' := j) (by omega) (by omega) _ hi _ hj]
  simp only [separate, Vector.getElem_set]
  split
  · subst i; rw [BitVec.getElem_xor, ← BitVec.getLsbD_eq_getElem (x := 0x8000000000000000), top ⟨j, hj⟩]
    congr 1; exact decide_eq_decide.2 (by simp only; omega)
  · rw [decide_eq_false (by omega), Bool.xor_false]

end Standards.Sp800232Second
