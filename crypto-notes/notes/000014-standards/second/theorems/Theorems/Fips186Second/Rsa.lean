import Theorems.Fips186.Rsa
import Theorems.Fips186Second.Basics

/-! # The second text of FIPS 186-5: PKCS #1 -/
namespace Standards.Fips186Second
open Rfc8017 Fips186

theorem shake_agrees : shake128 (2 ^ 168 / 8) (by norm_num) = SHAKE128.bytes ∧
    shake256 (2 ^ 136 / 8) (by norm_num) = SHAKE256.bytes :=
  ⟨(HashFunction.bytes_ofFips202 ..).symm, (HashFunction.bytes_ofFips202 ..).symm⟩

theorem mask_agrees : mask128 = MGF_SHAKE128 ∧ mask256 = MGF_SHAKE256 := ⟨rfl, rfl⟩

section
variable (H : HashFunction) (mgf : MGF) (K : PrivateKey) (P : PublicKey) (M S : Bytes)

theorem pssSign_agrees (sLen : SaltLength H.bytes) (salt h h') :
    pssSign H.bytes mgf sLen K M salt h = Fips186.RSASSA_PSS_SIGN H mgf sLen K M salt h' := rfl

theorem pssVerify_agrees (sLen : SaltLength H.bytes) (h h') :
    pssVerify H.bytes mgf sLen P M S h = Fips186.RSASSA_PSS_VERIFY H mgf sLen P M S h' := by
  rw [Bool.eq_iff_iff, Fips186.RSASSA_PSS_VERIFY_iff, and_iff_left (Nat.le_of_lt_succ sLen.2)]; rfl

/-- The first text takes any expected length, and refuses those that `SaltLength` excludes. -/
theorem pssVerifyAny_agrees (h) :
    pssVerifyAny H.bytes mgf P M S h ↔ ∃ sLen h', Fips186.RSASSA_PSS_VERIFY H mgf sLen P M S h' := by
  simp only [pssVerifyAny, List.any_eq_true, List.mem_finRange, true_and, Fips186.RSASSA_PSS_VERIFY_iff]
  exact ⟨fun ⟨s, v⟩ => ⟨s, by have := s.2; bound, v, Nat.le_of_lt_succ s.2⟩, fun ⟨s, _, v, le⟩ => ⟨⟨s, Nat.lt_succ_of_le le⟩, v⟩⟩

end

variable {id : X690.OID} {EM rest : Bytes}

theorem extract_eq_some {H : Standards.Hash} {digest : Vector Byte H.L} :
    extract H id EM = some (digest, rest) ↔ ∃ T ∈ digestInfo H id digest, EM = rest ++ T := by
  have suffix {T} (e : digestInfo H id digest = some T) : digest.toList <:+ T := by
    simp only [digestInfo, X690.encode, X690.Syntax.value, X690.Value.encode, X690.Value.contents, X690.encodeAll,
      X690.encoding, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨_, ⟨_, -, a, -, _, ⟨_, rfl, _, ⟨l, -, rfl⟩, _, rfl, rfl⟩, rfl⟩, l', -, rfl⟩ := e
    rw [List.append_nil, ← List.append_assoc, ← List.append_assoc]
    exact List.suffix_append ..
  unfold extract
  constructor
  · intro e
    split at e <;> simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
      List.isSuffixOf_iff_suffix, reduceCtorEq] at e
    obtain ⟨T, e, ⟨X, rfl⟩, rfl, rfl⟩ := e
    exact ⟨T, e, by simp⟩
  · rintro ⟨T, e, rfl⟩
    obtain ⟨X, rfl⟩ := suffix e
    have : first H.L ((rest ++ (X ++ digest.toList)).drop ((rest ++ (X ++ digest.toList)).length - H.L)) (by simp; omega) =
        digest := Vector.toList_inj.1 (by simp [first, ← List.append_assoc, List.take_of_length_le])
    rw [dif_yes (by simp; omega), this]
    simp [show digestInfo H id digest = _ from e]

variable (H : HashFunction)

/-- The first way of 5.4 (h). -/
theorem extract_agrees : (extract H.bytes id EM).map (·.1.toList) = recoveredHash H extractRightmost id EM := by
  ext digest
  rw [recoveredHash_rightmost, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨d, rest⟩, e, rfl⟩
    obtain ⟨T, e', rfl⟩ := extract_eq_some.1 e
    exact ⟨by simp, T, e', List.suffix_append ..⟩
  · rintro ⟨l, T, e, rest, rfl⟩
    exact ⟨(⟨digest.toArray, l⟩, rest), extract_eq_some.2 ⟨T, e, rfl⟩, rfl⟩

/-- The second way of 5.4 (h), which in the first text takes padding of any length. -/
theorem extract_agrees_afterPadding (digest : Vector Byte H.L) :
    recoveredHash H extractAfterPadding id EM = some digest.toList ↔
      ∃ j, extract H.bytes id EM = some (digest, [0x00, 0x01] ++ .replicate j 0xff ++ [0x00]) := by
  simp only [recoveredHash_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, extractAfterPadding_eq_some,
    extract_eq_some (H := H.bytes) (digest := digest)]
  exact ⟨fun ⟨_, T, ⟨_, _, _, j, e'⟩, e⟩ => ⟨j, T, e, e'⟩,
    fun ⟨j, T, e, e'⟩ => ⟨by simp, T, ⟨_, expectedLength_eq H (by simp) e, rfl, j, e'⟩, e⟩⟩

theorem padding_iff {X : Bytes} : padding X ↔ ∃ j ≥ 8, X = [0x00, 0x01] ++ .replicate j 0xff ++ [0x00] := by
  simp only [padding, decide_eq_true_eq]
  exact ⟨fun ⟨l, e⟩ => ⟨_, by omega, e⟩, by rintro ⟨j, hj, rfl⟩; simp; omega⟩

/-- 5.4 (h), footnote 7: decoding accepts what the comparison of encoded messages accepts. -/
theorem pkcsVerify_iff (H : Standards.Hash) (P : PublicKey) (M S : Bytes) (h) :
    pkcsVerify H id P M S h ↔ RSASSA_PKCS1_V1_5_VERIFY H id P M S = some true := by
  have (EM : Vector Byte (k P.n)) : ((extract H id EM).any fun (digest, rest) => padding rest ∧ digest = H M h) ↔
      EMSA_PKCS1_v1_5_ENCODE H id M (k P.n) = some EM := by
    simp only [Option.any_eq_true, Prod.exists, extract_eq_some, decide_eq_true_eq, padding_iff,
      EMSA_PKCS1_v1_5_ENCODE_eq_some]
    constructor
    · rintro ⟨_, _, ⟨T, e, e'⟩, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨h, T, j, e, hj, e'⟩
    · rintro ⟨_, T, j, e, hj, e'⟩
      exact ⟨_, _, ⟨T, e, e'⟩, ⟨j, hj, rfl⟩, rfl⟩
  unfold pkcsVerify RSASSA_PKCS1_V1_5_VERIFY
  dsimp only [OS2IP]
  generalize RSAVP1 P (natOfBytesBE S) = m
  by_cases l : S.length = k P.n
  swap; · simp [l]
  rw [if_no (not_not.2 l), decide_eq_true l, Bool.true_and]
  rcases m with _ | m
  · simp
  rcases e : I2OSP m (k P.n) with _ | EM
  · simp [e]
  simp only [Option.bind_some, e, Option.bind_eq_bind, pure]
  refine (this EM).trans ?_
  cases EMSA_PKCS1_v1_5_ENCODE H id M (k P.n) <;> simp [eq_comm (a := EM)]

end Standards.Fips186Second
