import Standards.Rfc5116.Lemmas
import Standards.Rfc5869.Lemmas
import Theorems.Rfc7748.Functions
import Theorems.Rfc9180Second.Nist

/-! # RFC 9180, second text: the algorithms of section 7, their tables, and the documents that they cite -/
namespace Standards.Rfc9180Second
open Rfc8032 (ascii)
variable {w : ℕ}

/-! ## Tables -/

theorem table2 : (kems.map fun K => (K.id.val, K.Nsecret, K.Nenc, K.Npk, K.Nsk, K.Auth)) = [
    (0x0010, 32, 65, 65, 32, true), (0x0011, 48, 97, 97, 48, true), (0x0012, 64, 133, 133, 66, true),
    (0x0020, 32, 32, 32, 32, true), (0x0021, 64, 56, 56, 56, true)] := by decide +kernel

theorem Ndh : (dhkems.map fun (_, G, _) => G.Ndh) = [32, 48, 66, 32, 56] := by decide +kernel

theorem table3 : (kdfs.map fun F => (F.id.val, F.Nh)) = [(0x0001, 32), (0x0002, 48), (0x0003, 64)] := rfl

/-- The rows are psk, psk_id, info, exporter_context and ikm. -/
theorem table4 (a b c : Code) :
    ([Fips180.SHA256.bytes, Fips180.SHA384.bytes, Fips180.SHA512.bytes].map fun H =>
      [maxIkm H (.hpke a b c) "secret", maxIkm H (.hpke a b c) "psk_id_hash", maxIkm H (.hpke a b c) "info_hash",
        maxInfo H (.hpke a b c) "sec", maxIkm H (.kem a) "dkp_prk"]) = [
    [2 ^ 61 - 88, 2 ^ 61 - 93, 2 ^ 61 - 91, 2 ^ 61 - 120, 2 ^ 61 - 84],
    [2 ^ 125 - 152, 2 ^ 125 - 157, 2 ^ 125 - 155, 2 ^ 125 - 200, 2 ^ 125 - 148],
    [2 ^ 125 - 152, 2 ^ 125 - 157, 2 ^ 125 - 155, 2 ^ 125 - 216, 2 ^ 125 - 148]] := by
  simp only [maxInfo, maxIkm, (length_suite_id a b c).1, (length_suite_id a b c).2, List.map]
  decide +kernel

theorem table5 : (aeads.map (·.map fun A => (A.id.val, A.Nk, A.Nn, A.Nt))) =
    [some (0x0001, 16, 12, 16), some (0x0002, 32, 12, 16), some (0x0003, 32, 12, 16), none] := rfl

/-! ## 7.2 The limits are exact -/

theorem toBool_dite {α} {c : Prop} [Decidable c] (f : c → Result α) (e) :
    (if h : c then f h else .error e).toBool ↔ ∃ h, (f h).toBool := by
  split <;> simp [Except.toBool, *]

section
variable (id : Code) (H : Hash) (s : Scope)

theorem LabeledExtract_ok (salt label ikm : Bytes) : ((HKDF id H).LabeledExtract s salt label ikm).toBool ↔
    salt.length < H.max ∧ ikm.length ≤ maxIkm H s label := by
  refine (toBool_dite ..).trans ?_
  simp [maxIkm, Scope.header, Except.toBool]; omega

theorem LabeledExpand_ok (prk) (label info : Bytes) (L : ℕ) : ((HKDF id H).LabeledExpand s prk label info L).toBool ↔
    L < 2 ^ 16 ∧ L ≤ 255 * H.L ∧ info.length ≤ maxInfo H s label := by
  simp only [KDF.LabeledExpand, maxInfo, maxIkm, Scope.header, toBool_dite, List.length_append]
  simp [Except.toBool]; grind

/-- The empty salt can be read as a salt that is not provided. -/
theorem Extract_empty (ikm : Bytes) : (HKDF id H).Extract [] ikm = (HKDF id H).Extract (.replicate H.L 0) ikm := by
  have := H.sizes
  by_cases h : H.B + ikm.length < H.max
  · simp only; rw [dif_yes (by simp; omega), dif_yes (by simp; omega), Rfc5869.HKDF_Extract_default]
  · simp [h]
end

/-! ## 7.1 X25519 and X448 -/

open Rfc7748 hiding X25519 X448

theorem natOfBytesLE_clamp (top cofactor : ℕ) (k : Vector Byte w) (h) : natOfBytesLE (clamp top cofactor k h) =
    2 ^ top + natOfBytesLE k % 2 ^ top / cofactor * cofactor := by
  have (x : Vector Byte w) : natOfBytesLE x = OS2IP x.reverse := by simp [OS2IP, natOfBytesBE]
  rw [clamp, this, this, Vector.reverse_reverse, OS2IP_I2OSP]

/-- Clamping is what the decoding of scalars does before it reads the number. -/
theorem clamp_eq : (∀ k, natOfBytesLE (X25519.SerializePrivateKey k) = decodeScalar25519 k) ∧
    ∀ k, natOfBytesLE (X448.SerializePrivateKey k) = decodeScalar448 k := by
  constructor <;> intro k <;>
    simp only [natOfBytesLE_clamp, decodeScalar25519_eq, decodeScalar448_eq, curve25519.cofactor, curve448.cofactor] <;>
    omega

/-- A key and its clamped form give the same public key and the same secrets. -/
theorem X_clamp : (∀ k, Rfc7748.X25519 (X25519.SerializePrivateKey k) = Rfc7748.X25519 k) ∧
    ∀ k, Rfc7748.X448 (X448.SerializePrivateKey k) = Rfc7748.X448 k := by
  have h (k) : decodeScalar25519 (X25519.SerializePrivateKey k) = decodeScalar25519 k := by
    rw [decodeScalar25519_eq, clamp_eq.1, decodeScalar25519_eq]; omega
  have h' (k) : decodeScalar448 (X448.SerializePrivateKey k) = decodeScalar448 k := by
    rw [decodeScalar448_eq, clamp_eq.2, decodeScalar448_eq]; omega
  constructor <;> intro k <;> funext u <;> simp only [Rfc7748.X25519, Rfc7748.X448, h, h']

set_option exponentiation.threshold 448 in
/-- No clamped value of X25519 is zero modulo the order, and one of X448 is. -/
theorem clamped_ne_zero : (∀ k, ¬curve25519.order ∣ decodeScalar25519 k) ∧
    (∀ k, curve448.order ∣ decodeScalar448 k ↔ decodeScalar448 k = 4 * curve448.order) ∧
    ∃ k, decodeScalar448 k = 4 * curve448.order := by
  refine ⟨fun k => ?_, fun k => ?_, bytesLE (n := 56) (.ofNat _ (4 * curve448.order)), ?_⟩
  · rintro ⟨m, e⟩
    have lt := Nat.mod_lt (natOfBytesLE k / 8) (Nat.two_pow_pos 251)
    rw [decodeScalar25519_eq] at e
    generalize _ % 2 ^ 251 = y at lt e
    obtain ⟨_ | m, rfl⟩ : 8 ∣ m :=
      Nat.Coprime.dvd_of_dvd_mul_left (m := curve25519.order) (by decide +kernel) ⟨2 ^ 251 + y, by rw [← e]; ring⟩
    all_goals unfold curve25519.order at e; omega
  · refine ⟨fun ⟨m, e⟩ => ?_, fun e => ⟨4, by rw [e, mul_comm]⟩⟩
    have lt := Nat.mod_lt (natOfBytesLE k / 4) (Nat.two_pow_pos 445)
    rw [decodeScalar448_eq] at e ⊢
    generalize _ % 2 ^ 445 = y at lt e ⊢
    obtain ⟨_ | _ | m, rfl⟩ : 4 ∣ m :=
      Nat.Coprime.dvd_of_dvd_mul_left (m := curve448.order) (by decide +kernel) ⟨2 ^ 445 + y, by omega⟩
    all_goals unfold curve448.order at e ⊢; omega
  · rw [decodeScalar448_eq, natOfBytesLE_bytesLE]; decide +kernel

/-- The key `skEm` of A.1.1 is no output of `SerializePrivateKey`. -/
theorem skEm_not_clamped (k) : X25519.SerializePrivateKey k ≠
    I2OSP 32 0x52c4a758a802cd8b936eceea314432798d5baf2d7e9235dc084ab1b9cfa2f736 := fun e => by
  have := clamp_eq.1 k
  rw [e, decodeScalar25519_eq, show natOfBytesLE _ = 0x36f7a2cfb9b14a08dc35927e2daf5b8d79324431eace6e938bcd02a858a7c452
    by decide +kernel] at this
  omega

theorem OS2IP_eq_zero (x : Vector Byte w) : (OS2IP x).val = 0 ↔ isAllZero x := by
  have (x : Bytes) : natOfBytesLE x = 0 ↔ ∀ b ∈ x, b = 0 := by
    induction x <;> simp_all [natOfBytesLE, or_imp, forall_and, ← BitVec.toNat_inj (y := 0#8)]
  simp [OS2IP, natOfBytesBE, isAllZero_iff, this]

theorem DH_eq : (∀ k u, X25519.DH k u = Error.ValidationError.unless (sharedSecret25519 k u)) ∧
    ∀ k u, X448.DH k u = Error.ValidationError.unless (sharedSecret448 k u) := by
  constructor <;> intro k u <;> simp only [OS2IP_eq_zero, sharedSecret25519, sharedSecret448] <;> split <;> rfl

/-! ## Every algorithm in the tables is correct -/

theorem kems_correct : ∀ K ∈ kems, K.Correct := by
  have : X25519.Correct := ⟨fun a b => by simp only [X25519_comm a b], fun _ => rfl⟩
  have : X448.Correct := ⟨fun a b => by simp only [X448_comm a b], fun _ => rfl⟩
  have : P256.Correct := Nist.correct
  have : P384.Correct := Nist.correct
  have : P521.Correct := Nist.correct
  simp only [kems, dhkems, List.map, List.forall_mem_cons]
  exact ⟨DHKEM.correct .., DHKEM.correct .., DHKEM.correct .., DHKEM.correct .., DHKEM.correct .., nofun⟩

theorem AEAD.of_correct (id) (X : Rfc5116.AEAD) (Nt h) [X.Correct] : (AEAD.of id X Nt h).Correct where
  Open_Seal {key nonce aad pt _} e := by
    obtain ⟨ct, e', rfl⟩ := map_eq_ok.1 e
    replace e := unless_eq_ok.1 e'
    have := (X.isSome_tryEncrypt ..).1 (Option.isSome_of_eq_some e)
    have := X.le_C_MAX pt.length (by omega)
    exact (if_yes (by simp [← h]; omega) ..).trans (unless_eq_ok.2 (X.tryDecrypt_tryEncrypt _ _ _ _ e))

theorem aeads_correct : ∀ A, some A ∈ aeads → A.Correct := by
  simp only [aeads, List.mem_cons, Option.some.injEq]
  rintro _ (rfl | rfl | rfl | h)
  exacts [AEAD.of_correct .., AEAD.of_correct .., AEAD.of_correct .., by simp at h]

end Standards.Rfc9180Second
