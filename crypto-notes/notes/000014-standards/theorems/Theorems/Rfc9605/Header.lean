import Mathlib.Order.Bounds.Basic
import Standards.Modes.Lemmas
import Standards.Rfc9605
import Theorems.Basic

/-! Sections 4.2 and 4.3: the header is as short as it can be, and is read back. -/
namespace Standards.Rfc9605
variable (x KID CTR : BitVec 64) (rest : Bytes)

theorem natOfBytesBE_encode (x n : ℕ) (h) : natOfBytesBE (encode_big_endian x n h) = x := natOfBytesBE_bytesBE _

theorem minimum_isLeast (h : x ≠ 0) : IsLeast {n | x.toNat < 2 ^ (8 * n)} (minimum x) :=
  ⟨(minimum_bounds x).1, fun n (hn : x.toNat < 2 ^ (8 * n)) => by
    have := (Nat.log2_lt (mt (BitVec.eq_of_toNat_eq (y := 0)) h)).2 hn
    unfold minimum; omega⟩

/-- A value is read from any number of bytes that holds it. -/
theorem parse_longer (field : BitVec 3) (h) :
    parse_compact 1 field (encode_big_endian x.toNat (field.toNat + 1) h ++ rest) = some (x, rest) := by
  simp [parse_compact, natOfBytesBE_encode]

theorem parse_compact_compact :
    parse_compact (compact x).1 (compact x).2.1 ((compact x).2.2 ++ rest) = some (x, rest) := by
  have := minimum_bounds x
  unfold compact
  split
  · simp [parse_compact, ← BitVec.toNat_inj, x.isLt]
  · have e : minimum x = (BitVec.ofNatLT (w := 3) (minimum x - 1) (by omega)).toNat + 1 := by simp [minimum]
    convert parse_longer x rest _ (e ▸ this.1)

/-- What is read is a prefix, and is not shorter than the encoding of its value. -/
theorem parse_compact_some {flag field rest x rest'} (h : parse_compact flag field rest = some (x, rest')) :
    ∃ read, rest = read ++ rest' ∧ (compact x).2.2.length ≤ read.length ∧ read.length ≤ 8 := by
  have := field.isLt
  simp only [parse_compact] at h
  split_ifs at h with _ le <;> cases h
  · exact ⟨[], rfl, by rw [compact, dif_yes (by simp; omega)], by simp⟩
  · refine ⟨_, (List.take_append_drop ..).symm, ?_, by simp; omega⟩
    have lt := int_lt (bitsOfBytesMsb (rest.take (field.toNat + 1)))
    rw [int, natOfBitsMsb_bitsOfBytesMsb, length_bitsOfBytesMsb] at lt
    unfold compact
    split
    · simp
    · next large =>
      exact (Vector.length_toList.trans_le ((minimum_isLeast _ fun e => large (by rw [e]; decide)).2
        (lt_of_le_of_lt (Nat.mod_le ..) lt)))

theorem parse_encode (ct : Bytes) :
    parse_ciphertext (encode_sframe_header CTR KID ++ ct) = some (KID, CTR, encode_sframe_header CTR KID, ct) := by
  have fields : ∀ (X : BitVec 1) (K : BitVec 3) (Y : BitVec 1) (C : BitVec 3), let config : Byte := X ++ K ++ Y ++ C
      config.extractLsb' 7 1 = X ∧ config.extractLsb' 4 3 = K ∧ config.extractLsb' 3 1 = Y ∧
        config.extractLsb' 0 3 = C := by decide
  simp only [encode_sframe_header, List.cons_append, List.append_assoc, parse_ciphertext, fields, parse_compact_compact,
    Option.bind_eq_bind, Option.bind_some]
  simp [← List.append_assoc]

/-- A ciphertext begins with its header, which has at most 17 bytes and is not shorter than the encoding of its values. -/
theorem parse_some {c KID CTR header ct} (h : parse_ciphertext c = some (KID, CTR, header, ct)) :
    c = header ++ ct ∧ (encode_sframe_header CTR KID).length ≤ header.length ∧ header.length ≤ 17 := by
  cases c with
  | nil => cases h
  | cons config rest =>
    simp only [parse_ciphertext, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, h₁, _, h₂, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, rfl, le₁, _⟩ := parse_compact_some h₁
    obtain ⟨_, e, le₂, _⟩ := parse_compact_some h₂
    simp [e, encode_sframe_header, ← List.append_assoc, Nat.add_le_add le₁ le₂]; omega

/-- No header is a prefix of another. -/
theorem encode_sframe_header_inj {KID' CTR' ct ct'}
    (h : encode_sframe_header CTR KID ++ ct = encode_sframe_header CTR' KID' ++ ct') :
    KID = KID' ∧ CTR = CTR' ∧ ct = ct' := by
  have := parse_encode KID CTR ct
  simp only [h, parse_encode, Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.1.symm, this.2.2.2.symm⟩

theorem header_forms :
    let (KLEN, CLEN) := (minimum KID - 1, minimum CTR - 1)
    let kid := encode_big_endian KID.toNat _ (minimum_bounds KID).1
    let ctr := encode_big_endian CTR.toNat _ (minimum_bounds CTR).1
    let config (X K Y C : ℕ) : Byte := .ofNat 8 (128 * X + 16 * K + 8 * Y + C)
    encode_sframe_header CTR KID =
      if KID < 8 then if CTR < 8 then [config 0 KID.toNat 0 CTR.toNat] else config 0 KID.toNat 1 CLEN :: ctr
      else if CTR < 8 then config 1 KLEN 0 CTR.toNat :: kid else config 1 KLEN 1 CLEN :: kid ++ ctr := by
  have config : ∀ (X : BitVec 1) (K : BitVec 3) (Y : BitVec 1) (C : BitVec 3),
      X ++ K ++ Y ++ C = BitVec.ofNat 8 (128 * X.toNat + 16 * K.toNat + 8 * Y.toNat + C.toNat) := by decide
  simp only [encode_sframe_header, compact, config, BitVec.lt_def, Nat.lt_succ_iff, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  split_ifs <;> simp

end Standards.Rfc9605
