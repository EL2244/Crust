import Mathlib.Tactic
import Standards.Pkix.Lemmas
import Standards.Rfc9578Second
import Standards.Rfc9846.Lemmas
import Theorems.X690

/-! Each reader of the second text accepts the encodings of its structure and nothing else, and the encoding of a key is DER. -/
namespace Standards.Rfc9578Second.Mathematics
open Rfc9497Second Rfc9846 X690
variable {X Y : Bytes} {t : TokenType}

theorem all_eq_some {α} {r : Reader α} {a} : r.all X = some a ↔ r X = some (a, []) := by
  unfold Reader.all; split <;> simp_all

theorem bytes_eq_some {n x} : bytes n X = some (x, Y) ↔ X = x.toList ++ Y := fixed_eq_some

theorem uint16_eq_some {i} : uint16 X = some (i, Y) ↔ X = (twoBytes i).val ++ Y := by
  simp only [uint16, map_eq_pure_bind, bind_eq_some, pure_eq_some, bytes_eq_some]
  constructor
  · rintro ⟨⟨⟨b⟩, hb⟩, _, rfl, rfl, rfl⟩
    match b, hb with
    | [x, y], _ =>
      have := y.isLt
      simp [twoBytes, exactly, ← BitVec.toNat_inj]; omega
  · rintro rfl
    exact ⟨#v[.ofNatLT (i / 256) (by omega), .ofNatLT (i % 256) (by omega)], _, rfl, Fin.ext (by simp; omega), rfl⟩

theorem expect_eq_some {u} : t.expect X = some (u, Y) ↔ X = t.bytes.val ++ Y := by
  simp only [TokenType.expect, bind_eq_some, uint16_eq_some, guard]
  constructor
  · rintro ⟨i, _, rfl, h⟩
    split at h
    · cases h; simp only [TokenType.bytes, *]
    · cases h
  · rintro rfl
    exact ⟨⟨t.value, by cases t <;> decide⟩, _, rfl, by rw [if_yes rfl]; rfl⟩

theorem input_eq_some {x} : input X = some (x, Y) ↔ X = (framed x).val ++ Y := by
  simp only [input, bind_eq_some, pure_eq_some, uint16_eq_some, bytes_eq_some]
  constructor
  · rintro ⟨i, _, rfl, b, _, rfl, rfl, rfl⟩
    exact (List.append_assoc ..).symm.trans (by simp [framed, exactly, Upto.within, HAppend.hAppend])
  · rintro rfl
    exact ⟨⟨_, Nat.lt_succ_of_le x.property⟩, _, List.append_assoc .., ⟨x.val.toArray, rfl⟩, _, rfl, rfl, rfl⟩

theorem challenge_eq_some {c} : TokenChallenge.read X = some (c, Y) ↔ X = c.encode.val ++ Y := by
  have encode (c : TokenChallenge) : c.encode.val ++ Y = (twoBytes c.tokenType).val ++ ((framed c.issuerName).val ++
      (c.redemptionContext.elim [0] (32 :: ·.toList) ++ ((framed c.originInfo).val ++ Y))) := by
    obtain ⟨_, _, _ | _, _⟩ := c <;> simp only [← List.append_assoc] <;> rfl
  simp only [TokenChallenge.read, bind_eq_some, uint16_eq_some, input_eq_some, bytes_eq_some, encode]
  constructor
  · rintro ⟨i, _, rfl, name, _, rfl, ⟨⟨size⟩, hs⟩, _, rfl, h⟩
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hs
    split at h
    on_goal 2 => split at h
    all_goals simp only [bind_eq_some, pure_eq_some, map_eq_pure_bind, input_eq_some, bytes_eq_some] at h
    · obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, h⟩ := h
      split at h <;> cases h; simp_all
    · obtain ⟨_, _, ⟨_, _, rfl, rfl, rfl⟩, _, _, rfl, h⟩ := h
      split at h <;> cases h; simp_all
    · obtain ⟨_, _, h, -⟩ := h; cases h
  · rintro rfl
    obtain ⟨i, ⟨name, h⟩, _ | context, origin⟩ := c
    · refine ⟨_, _, rfl, _, _, rfl, #v[0], _, rfl, ?_⟩
      simp only [bind_eq_some, pure_eq_some, input_eq_some, if_yes (show #v[(0 : Byte)][0] = 0 from rfl)]
      exact ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, by rw [dif_yes h]; rfl⟩
    · refine ⟨_, _, rfl, _, _, rfl, #v[32], _, rfl, ?_⟩
      simp only [bind_eq_some, pure_eq_some, input_eq_some, if_no (show ¬#v[(32 : Byte)][0] = 0 from (by decide : ¬(32 : Byte) = 0)),
        if_yes (show #v[(32 : Byte)][0] = 32 from rfl), map_eq_pure_bind, bytes_eq_some]
      exact ⟨_, _, ⟨_, _, rfl, rfl, rfl⟩, _, _, rfl, by rw [dif_yes h]; rfl⟩

theorem token_eq_some {τ} : Token.read t X = some (τ, Y) ↔ X = τ.encode ++ Y := by
  have : τ.encode ++ Y = t.bytes.val ++ (τ.nonce.toList ++ (τ.challengeDigest.toList ++ (τ.tokenKeyId.toList ++
    (τ.authenticator.toList ++ Y)))) := by simp only [← List.append_assoc]; rfl
  simp only [Token.read, bind_eq_some, pure_eq_some, expect_eq_some, bytes_eq_some, this]
  exact ⟨by rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩; rfl,
    by rintro rfl; exact ⟨(), _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩⟩

theorem request_eq_some {r} : (TokenRequest.read t).all X = some r ↔ X = r.encode t := by
  simp only [all_eq_some, TokenRequest.read, bind_eq_some, pure_eq_some, expect_eq_some, bytes_eq_some, rest]
  constructor
  · rintro ⟨_, _, rfl, ⟨⟨b⟩, hb⟩, _, rfl, _, _, ⟨⟩, rfl, -⟩
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hb; rfl
  · rintro rfl
    exact ⟨(), _, rfl, #v[_], _, rfl, _, _, rfl, rfl, rfl⟩

/-- 5.1: the least significant byte is the last one. -/
theorem truncate_eq (x : Vector Byte 32) : truncate x = x[31] := by
  have : x.toList = x.toList.take 31 ++ [x[31]] := by
    rw [← Vector.getElem_toList (by simp), ← List.take_succ_eq_append_getElem, List.take_of_length_le (by simp)]
  rw [truncate, this, natOfBytesBE_concat]
  have := x[31].isLt
  exact BitVec.eq_of_toNat_eq (by simp; omega)

/-! ## 6.5 -/

open Public Rfc8017 Pkix

theorem encoding_eq (tag) {C : Bytes} (h : C.length < 2 ^ 16) : encoding tag C = some (tlv tag C) := by
  simp only [encoding, lengthOctets, tlv]
  by_cases C.length < 128; · simp [*, show C.length ≤ 127 by omega]
  by_cases C.length < 256
  · rw [unsigned]; simp [*, show ¬C.length ≤ 127 by omega]
  · rw [unsigned, if_no ‹¬C.length < 256›, unsigned, if_yes (show C.length / 256 < 256 by omega)]
    simp [*, show ¬C.length ≤ 127 by omega]

theorem twosComplement_eq (x : ℕ) : twosComplement x = bytesBE (.ofNat (8 * (modBits x / 8 + 1)) x) := by
  have succ (n x : ℕ) : (bytesBE (.ofNat (8 * (n + 1)) x)).toList =
      (bytesBE (.ofNat (8 * n) (x / 256))).toList ++ [.ofNat 8 x] := by
    refine Eq.trans ?_ (congrArg Vector.toList (bytesBE_ofNat (n := n + 1)
      ⟨((bytesBE (.ofNat (8 * n) (x / 256))).toList ++ [BitVec.ofNat 8 x]).toArray, by simp⟩))
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [Vector.toList_mk, natOfBytesBE_concat, natOfBytesBE_bytesBE, BitVec.toNat_ofNat]
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm, Nat.mod_mul (x := x), show 2 ^ 8 = 256 from rfl]
    have := Nat.mod_lt (x / 256) (Nat.two_pow_pos (8 * n))
    rw [Nat.mod_eq_of_lt (a := _ + _) (by omega), Nat.add_comm]
  induction x using Nat.strongRecOn with | _ x ih =>
  rw [twosComplement, succ]
  split
  · have : modBits x / 8 = 0 := by
      by_cases x = 0; · simp [*, modBits]
      have := (Nat.log2_lt ‹_› (k := 7)).2 (by omega); unfold modBits; omega
    simp [this]
  · have : modBits x / 8 = modBits (x / 256) / 8 + 1 := by
      unfold modBits
      by_cases h : x / 256 = 0
      · have := (Nat.log2_lt (n := x) (by omega) (k := 8)).2 (by omega)
        have := (Nat.le_log2 (n := x) (by omega) (k := 7)).2 (by omega)
        simp [h]; omega
      · have := Nat.log2_self_le h; have := Nat.lt_log2_self (n := x / 256)
        have := (Nat.log2_lt (n := x) (by omega) (k := (x / 256).log2 + 1 + 8)).2 (by rw [pow_add]; omega)
        have := (Nat.le_log2 (n := x) (by omega) (k := (x / 256).log2 + 8)).2 (by rw [pow_add]; omega)
        omega
    rw [this, ← ih _ (by omega)]; simp

/-- The algorithm identifier in the syntax of RFC 8017. -/
def algorithm (null : Bool × Bool) : AlgorithmIdentifier :=
  let sha384 (null : Bool) : AlgorithmIdentifier := ⟨id_sha384, if null then some .null else none⟩
  ⟨id_RSASSA_PSS, some (value (α := RSASSA_PSS_params)
    { hashAlgorithm := sha384 null.1, maskGenAlgorithm := ⟨id_mgf1, some (value (sha384 null.2))⟩, saltLength := 48 })⟩

theorem encode_eq (K : Key) : ∃ key, encode K.pkI = some key ∧
    encode (α := SubjectPublicKeyInfo) ⟨algorithm K.null, bitsOfBytesMsb key⟩ = some K.encode := by
  have bound := K.length_encode
  have short (tag C) : C.length ≤ (tlv tag C).length := by simp [tlv]; omega
  have := short 0x30 _ |>.trans bound
  have a : ∀ x y, (value (algorithm (x, y))).encode = some (tlv 0x30 (pkcs1 10 ++ tlv 0x30 (tlv 0xa0 (sha384 x) ++
    tlv 0xa1 (tlv 0x30 (pkcs1 8 ++ sha384 y)) ++ tlv 0xa2 (integer 48)))) := by decide +kernel
  have := short 0x03 (0 :: tlv 0x30 (integer K.pkI.n ++ integer K.pkI.e))
  have := short 0x30 (integer K.pkI.n ++ integer K.pkI.e)
  have i (x : ℕ) (h : (integer x).length < 2 ^ 16) : (Value.integer x).encode = some (integer x) :=
    (encoding_eq _ (by rw [twosComplement_eq]; exact (short ..).trans_lt h)).trans (by rw [twosComplement_eq]; rfl)
  have b (X : Bytes) : bitStringContents (bitsOfBytesMsb X) = 0 :: X := bitStringContents_eq_iff.2 ⟨_, _, rfl, by simp, by simp⟩
  simp only [List.length_append, List.length_cons] at *
  refine ⟨tlv 0x30 (integer K.pkI.n ++ integer K.pkI.e), ?_, ?_⟩
  · change (encodeAll [.integer K.pkI.n.val, .integer K.pkI.e.val]).bind (encoding 0x30) = _
    simp only [encodeAll_cons, i _ (show (integer K.pkI.n).length < _ by omega), i _ (show (integer K.pkI.e).length < _ by omega)]
    simpa [encodeAll] using encoding_eq _ (by simp; omega)
  · change (encodeAll [value (algorithm (K.null.1, K.null.2)), .bitString _]).bind (encoding 0x30) = _
    have : (Value.bitString (bitsOfBytesMsb (tlv 0x30 (integer K.pkI.n ++ integer K.pkI.e)))).encode = some (tlv 0x03 _) :=
      (congrArg (encoding 0x03) (b _)).trans (encoding_eq _ (by simp only [List.length_cons]; omega))
    simp only [encodeAll_cons, a, this]
    simp only [encodeAll, Option.bind_eq_bind, Option.pure_def, Option.bind_some, List.append_nil, Key.encode]
    exact encoding_eq _ (by simp only [List.length_append]; omega)

theorem encode_injective : Function.Injective Key.encode := fun K K' e => by
  obtain ⟨x, hx, h⟩ := encode_eq K; obtain ⟨x', hx', h'⟩ := encode_eq K'
  have ⟨a, b⟩ := SubjectPublicKeyInfo.mk.inj (encode_inj h (h'.trans (congrArg some e.symm)))
  have : ∀ x y x' y', algorithm (x, y) = algorithm (x', y') → (x, y) = (x', y') := by decide +kernel
  have := this _ _ _ _ a
  have := encode_inj hx (hx'.trans (congrArg some (bitsOfBytesMsb_inj b).symm))
  cases K; cases K'; simp_all

theorem key_eq_some {K} : Key.decode X = some K ↔ K.encode = X := by
  constructor
  · simp only [Key.decode, Option.bind_eq_bind, Option.bind_eq_some_iff]
    rintro ⟨_, -, _, -, _, -, h⟩
    split at h
    · simpa using List.find?_some h
    · cases h
  · rintro rfl
    obtain ⟨x, hx, h⟩ := encode_eq K
    obtain ⟨y, hy, e⟩ := octets_div x
    simp only [Key.decode, X690.decode_eq_some.2 h, hy, e, X690.decode_eq_some.2 hx, Option.bind_eq_bind, Option.bind_some,
      dif_yes (And.intro K.bits K.small)]
    obtain ⟨K', e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := (·.encode = K.encode))
      (xs := [(false, false), (false, true), (true, false), (true, true)].map (Key.mk K.pkI K.bits K.small))).2
      ⟨K, List.mem_map.2 ⟨K.null, by rcases K.null with ⟨_ | _, _ | _⟩ <;> simp, rfl⟩, by simp⟩)
    rw [e, encode_injective (by simpa using List.find?_some e : K'.encode = K.encode)]

end Standards.Rfc9578Second.Mathematics
