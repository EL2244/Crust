import Theorems.Rfc9605.Header
import Theorems.Sp80038a

/-! Section 4.5.1: the counter blocks, the input of HMAC, and decryption. -/
namespace Standards.Rfc9605.Compound
open Sp80038a
variable {Nka : ℕ} (AES : Fips197.Block → Vector Byte Nka → Fips197.Block) (Hash : Hash) (Nt : ℕ)

theorem subkeys_append (key : Vector Byte (Nka + Hash.L)) :
    (derive_subkeys Hash key).1 ++ (derive_subkeys Hash key).2 = key := by
  simp [derive_subkeys, ← Vector.toList_inj, List.take_of_length_le]

private theorem int_append (X Y : Bits) : int (X ++ Y) = int X * 2 ^ len(Y) + int Y := by
  simp [int, natOfBitsMsb, natOfBitsLsb_append]; ring

private theorem int_increment {b m : ℕ} (X : Block b) (h) (lt : int X % 2 ^ m + 1 < 2 ^ m) :
    int (incrementLSB m X h) = int X + 1 := by
  have e : int X = int (MSB (b - m) X) * 2 ^ m + int (LSB m X) := by
    conv_lhs => rw [← List.take_append_drop (b - m) X.toList, int_append]
    simp [MSB, LSB, List.take_of_length_le, show b - (b - m) = m by omega]
  have : int (LSB m X) < 2 ^ m := by simpa using int_lt (LSB m X)
  rw [e, Nat.mul_add_mod_of_lt this] at lt
  rw [incrementLSB, Vector.toList_cast, Vector.toList_append, int_append, Sp80038a.int_increment, Nat.mod_eq_of_lt lt, e,
    Vector.length_toList, Nat.add_assoc]

private theorem int_counters (T₁ : Block 128) {N m n : ℕ} (e : int T₁ = N * 2 ^ 32) (hm : 32 ≤ m ∧ m ≤ 128)
    (hn : 1 ≤ n ∧ n ≤ 2 ^ 32) (j hj) : int (term (counters (incrementLSB m ·) T₁ n) j hj).toList = N * 2 ^ 32 + (j - 1) := by
  rw [term_counters]
  have : j - 1 < 2 ^ 32 := by omega
  generalize j - 1 = i at *
  induction i with
  | zero => rw [Nat.repeat, e, Nat.add_zero]
  | succ i ih =>
    rw [Nat.repeat, int_increment _ _ _, ih (by omega), Nat.add_assoc]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm.1
    have := Nat.mod_lt N (Nat.two_pow_pos k)
    rw [ih (by omega), pow_add, Nat.mod_mul, Nat.mul_add_mod_of_lt (by omega), Nat.add_comm _ i,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    omega

section
variable (nonce : Vector Byte 12) {l : ℕ} (h : 1 ≤ l) (hl : l ≤ 128 * 2 ^ 32)
include h hl

private theorem initial : int (first 128 (bitsOfBytesMsb (nonce ++ bytesBE (n := 4) 0).toList)) =
    natOfBytesBE nonce * 2 ^ 32 ∧ 1 ≤ count l 128 ∧ count l 128 ≤ 2 ^ 32 := by
  refine ⟨?_, (count_rest 128 h).2.1, ceilDiv_le (by omega)⟩
  rw [toList_first, List.take_of_length_le (by simp), Vector.toList_append, bitsOfBytesMsb_append,
    int_append, int, natOfBitsMsb_bitsOfBytesMsb, int, natOfBitsMsb_bitsOfBytesMsb, natOfBytesBE_bytesBE]
  simp

/-- Block `j` is the nonce followed by `j - 1` in four bytes. -/
theorem counterBlocks_eq (j hj) : int (term (counterBlocks (nonce ++ bytesBE (n := 4) 0) l h) j hj).toList =
    natOfBytesBE nonce * 2 ^ 32 + (j - 1) :=
  int_counters _ (initial nonce h hl).1 (by decide) (initial nonce h hl).2 j hj

/-- A wider counter gives the same blocks. -/
theorem counterBlocks_increment {m : ℕ} (hm : 32 ≤ m ∧ m ≤ 128) :
    let T := counterBlocks (nonce ++ bytesBE (n := 4) 0) l h
    have := (count_rest 128 h).2.1
    T = counters (incrementLSB m ·) T⟦1⟧ _ := by
  refine term_ext fun j hj => (bitsMsb_natOfBitsMsb _).symm.trans (.trans (congrArg _ (congrArg _ ?_)) (bitsMsb_natOfBitsMsb _))
  exact (counterBlocks_eq nonce h hl j hj).trans
    (int_counters _ ((counterBlocks_eq nonce h hl 1 _).trans (Nat.add_zero _)) hm (initial nonce h hl).2 j hj).symm

end

theorem AES_CTR.Decrypt_Encrypt (key counter) (X : Bytes) (h h') :
    (Decrypt AES key counter (Encrypt AES key counter X h) h').toList = X ∧
    (Encrypt AES key counter (Decrypt AES key counter X h) h').toList = X := by
  have bits (Y : Bytes) (h) : bitsOfBytesMsb (Encrypt AES key counter Y h) = Sp80038d.GCTR (onBits (AES · key))
      (first 128 (bitsOfBytesMsb counter)) (bitsOfBytesMsb Y) := by
    simp only [Encrypt]
    split
    · rw [bitsOfBytesMsb_bytesOfBitsMsb, GCTR_eq_CTR]; rfl
    · obtain rfl : Y = [] := List.length_eq_zero_iff.1 (by simp_all)
      rfl
  refine and_self_iff.2 (bitsOfBytesMsb_inj ?_)
  exact (bits _ h').trans (by rw [bits, Sp80038d.GCTR_GCTR])

def auth_data (Nt : ℕ) (nonce : Vector Byte 12) (aad ct : Bytes) (h : aad.length < 2 ^ 64 ∧ ct.length < 2 ^ 64 ∧ Nt < 2 ^ 64) :
    Bytes :=
  (encode_big_endian aad.length 8 ++ encode_big_endian ct.length 8 ++ encode_big_endian Nt 8 ++ nonce).toList ++ aad ++ ct

theorem compute_tag_eq (auth_key nonce aad ct h) : ∃ h₁ h₂ h₃, compute_tag Hash Nt auth_key nonce aad ct h =
    first Nt (Rfc2104.HMAC Hash auth_key (auth_data Nt nonce aad ct h₁) h₂) h₃ :=
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, _, by simpa using h.2.2.2.2, rfl⟩

/-- The input of HMAC determines the nonce, the associated data, the ciphertext and the length of the tag. -/
theorem auth_data_inj {Nt Nt' nonce nonce' aad aad' ct ct' h h'}
    (e : auth_data Nt nonce aad ct h = auth_data Nt' nonce' aad' ct' h') :
    Nt = Nt' ∧ nonce = nonce' ∧ aad = aad' ∧ ct = ct' := by
  unfold auth_data at e
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨fixed, e⟩ := List.append_inj e (by simp)
  obtain ⟨lengths, e₄⟩ := Vector.append_inj (Vector.toList_inj.1 fixed)
  obtain ⟨lengths, e₃⟩ := Vector.append_inj lengths
  have e₁ := congrArg (natOfBytesBE ·.toList) (Vector.append_inj lengths).1
  have e₃ := congrArg (natOfBytesBE ·.toList) e₃
  simp only [natOfBytesBE_encode] at e₁ e₃
  exact ⟨e₃, e₄, List.append_inj e e₁⟩

theorem split_ct_eq_some {ct inner : Bytes} {n : ℕ} {tag : Vector Byte n} :
    split_ct ct n = some (inner, tag) ↔ ct = inner ++ tag := by
  unfold split_ct
  constructor
  · split <;> rintro ⟨⟩
    simp [List.take_of_length_le, show ct.length - (ct.length - n) ≤ n by omega]
  · rintro rfl
    simp [← Vector.toList_inj, List.take_of_length_le]

theorem Decrypt_eq_some (key nonce aad ct pt) : Decrypt AES Hash Nt key nonce aad ct = some pt ↔
    (Encrypt AES Hash Nt key nonce aad pt).map Vector.toList = some ct := by
  simp only [Decrypt, Encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, split_ct_eq_some]
  constructor
  · rintro ⟨inner, tag, rfl, h⟩
    split_ifs at h with lengths same <;> cases h
    rw [dif_yes (by simpa using lengths), Option.map_some, Vector.toList_append, not_not.1 same]
    simp only [(AES_CTR.Decrypt_Encrypt AES _ _ _ lengths.1 (by simpa using lengths.1)).2]
  · split_ifs with lengths <;> rintro ⟨⟩
    exact ⟨_, _, Vector.toList_append, by
      simp [lengths.1, lengths.2, fun k c X h h' => (AES_CTR.Decrypt_Encrypt AES k c X h h').1]⟩

end Standards.Rfc9605.Compound
