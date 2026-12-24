import Standards.Rfc5116.Lemmas
import Standards.Rfc8439.Lemmas
import Theorems.Rfc7748.Functions
import Theorems.Rfc9180.Protocol
import Theorems.Sec1.Conversions
import Theorems.Sec1.Schemes
import Theorems.Sp800186.Curves

/-! Section 7: the printed numbers, and that the algorithms do what section 4 asks of them. -/
namespace Standards.Rfc9180
open Rfc8017 (OS2IP)
open Rfc8032 (ascii)
open Sp800186 (P256 P384 P521)

/-! ## Tables -/

theorem table2 : ([DHKEM_P256, DHKEM_P384, DHKEM_P521, DHKEM_X25519, DHKEM_X448].map fun D =>
    (D.toKEM.kem_id, D.toKEM.Nsecret, D.toKEM.Nenc, D.toKEM.Npk, D.toKEM.Nsk, D.Ndh)) =
    [(0x0010, 32, 65, 65, 32, 32), (0x0011, 48, 97, 97, 48, 48), (0x0012, 64, 133, 133, 66, 66),
     (0x0020, 32, 32, 32, 32, 32), (0x0021, 64, 56, 56, 56, 56)] := by decide +kernel

theorem table3 : ([HKDF_SHA256, HKDF_SHA384, HKDF_SHA512].map fun K => (K.kdf_id, K.Nh, K.max_L)) =
    [(0x0001, 32, 255 * 32), (0x0002, 48, 255 * 48), (0x0003, 64, 255 * 64)] := by decide

theorem table5 : ([AES_128_GCM, AES_256_GCM, ChaCha20Poly1305].map fun A => (A.aead_id, A.Nk, A.Nn, A.Nt)) =
    [(0x0001, 16, 12, 16), (0x0002, 32, 12, 16), (0x0003, 32, 12, 16)] ∧ ExportOnly.aead_id = 0xFFFF := by decide

/-- Every choice from the tables is a ciphersuite. -/
theorem ciphersuites : ∀ D ∈ [DHKEM_P256, DHKEM_P384, DHKEM_P521, DHKEM_X25519, DHKEM_X448],
    ∀ K ∈ [HKDF_SHA256, HKDF_SHA384, HKDF_SHA512], ∀ A ∈ [AES_128_GCM, AES_256_GCM, ChaCha20Poly1305, ExportOnly],
      ∃ C : Ciphersuite, C.KEM = D.toKEM ∧ C.KDF = K ∧ C.AEAD = A := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> exact ⟨{ KEM := _, KDF := _, AEAD := _ }, rfl, rfl, rfl⟩

/-- The two expressions of 7.2.1 are the preconditions of `LabeledExtract` and `LabeledExpand` for HKDF. -/
theorem limits (kdf_id Hash h) (size_suite_id size_input_label length : ℕ) :
    let K := HKDF kdf_id Hash h
    let (max_size_hash_input, Nb, Nh, size_version_label) : ℤ × ℤ × ℤ × ℤ := (Hash.max - 1, Hash.B, Hash.L, 7)
    (7 + size_suite_id + size_input_label + length ≤ K.max_ikm ↔
      length ≤ max_size_hash_input - Nb - size_version_label - size_suite_id - size_input_label) ∧
    (2 + 7 + size_suite_id + size_input_label + length ≤ K.max_info ↔
      length ≤ max_size_hash_input - Nb - Nh - size_version_label - size_suite_id - size_input_label - 2 - 1) := by
  simp only; omega

/-- The limits on psk, psk_id, info, exporter_context and ikm for a KDF. -/
def Limits (K : KDF) (psk psk_id info exporter_context ikm : ℕ) : Prop :=
  (∀ C : Ciphersuite, C.KDF = K → (∀ x y z, Lengths C x y z ↔ x.length ≤ info ∧ y.length ≤ psk ∧ z.length ≤ psk_id) ∧
    ∀ x L, ExportLengths C x L ↔ x.length ≤ exporter_context ∧ L ≤ 255 * K.Nh) ∧
  ∀ D : DHKEM, D.KDF = K → D.toKEM.max_ikm = ikm

theorem table4 :
    Limits HKDF_SHA256 (2 ^ 61 - 88) (2 ^ 61 - 93) (2 ^ 61 - 91) (2 ^ 61 - 120) (2 ^ 61 - 84) ∧
    Limits HKDF_SHA384 (2 ^ 125 - 152) (2 ^ 125 - 157) (2 ^ 125 - 155) (2 ^ 125 - 200) (2 ^ 125 - 148) ∧
    Limits HKDF_SHA512 (2 ^ 125 - 152) (2 ^ 125 - 157) (2 ^ 125 - 155) (2 ^ 125 - 216) (2 ^ 125 - 148) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine ⟨fun C e => ⟨fun _ _ _ => ?_, fun _ _ => ?_⟩, fun D e => ?_⟩ <;> simp only [Lengths, ExportLengths, e] <;> omega

theorem order :
    P256.n = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551 ∧
    P384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 ∧
    P521.n = 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409 :=
  ⟨rfl, rfl, rfl⟩

private theorem guard_eq_some {c : Prop} [Decidable c] {u} : (guard c : Option Unit) = some u ↔ c := by simp [guard]

/-! ## P-256, P-384 and P-521 -/

namespace NIST
open Curve.Point

/-- The candidate with the given counter. -/
def candidate (K : KDF) (suite_id : Vector Byte 5) (Nsk : ℕ) (bitmask : Byte) (dkp_prk : Vector Byte K.Nh)
    (h : 2 + 7 + 5 + 9 + 1 ≤ K.max_info ∧ 0 < Nsk ∧ Nsk ≤ K.max_L) (counter : Fin 256) : ℕ :=
  let bytes := LabeledExpand K suite_id dkp_prk (ascii "candidate") (I2OSP counter 1) Nsk
  OS2IP (bytes.set 0 (bytes[0] &&& bitmask))

/-- The loop gives the first of the 256 candidates that lies in `[1, order - 1]`, and fails if there is none. -/
theorem rejectionSampling_eq (K suite_id order Nsk bitmask dkp_prk h) :
    rejectionSampling K suite_id order Nsk bitmask dkp_prk 0 0 h =
      ((List.finRange 256).map (candidate K suite_id Nsk bitmask dkp_prk h)).find? fun sk => 0 < sk ∧ sk < order := by
  suffices ∀ sk counter, rejectionSampling K suite_id order Nsk bitmask dkp_prk sk counter h =
      (sk :: ((List.finRange 256).drop counter).map (candidate K suite_id Nsk bitmask dkp_prk h)).find?
        fun sk => 0 < sk ∧ sk < order by simpa using this 0 0
  intro sk counter
  fun_induction rejectionSampling K suite_id order Nsk bitmask dkp_prk sk counter h with
  | case1 => rw [List.drop_of_length_le (by simp; omega), List.find?_cons_of_neg (by simp; omega)]; rfl
  | case2 sk counter _ _ _ _ _ _ ih =>
    rw [ih, List.drop_eq_getElem_cons (i := counter) (by simp; omega), List.find?_cons_of_neg (a := sk) (by simp; omega),
      List.getElem_finRange]
    rfl
  | case3 => rw [List.find?_cons_of_pos (by simp; omega)]

variable {p : ℕ} [NeZero p] (T : Domain (.prime p))

private theorem validation (pkY : GF p × GF p) : Sp80056a.ECC.partialValidation T (Point.val (K := .prime p) pkY) =
    if T.OnCurve (some pkY) then some pkY else none := by
  split <;> simp [Sp80056a.ECC.partialValidation, Point.val, Fq.ofNat?_val, guard, *]

/-- The validation that 7.1.4 asks for: the public key is on the curve. -/
theorem DH_validates {skX pkY dh} (h : DH T skX pkY = some dh) : T.OnCurve (some pkY) := by
  by_contra n
  simp [DH, validation, n] at h

theorem DH_of_onCurve (skX) {pkY} (h : T.OnCurve (some pkY)) :
    DH T skX pkY = (T.mul skX pkY).map fun P => Sec1.elementToOctets (K := .prime p) P.1 := by
  simp only [DH, validation, h, ite_true, Option.bind_eq_bind, Option.bind_some]
  cases T.mul skX pkY <;> rfl

/-- On valid keys, DH is the primitive of SEC 1, 3.3.1. -/
theorem DH_eq (skX : Sec1.Interval T.n) {pkY} (h : T.OnCurve (some pkY)) :
    DH T skX pkY = (Sec1.DH T skX pkY).map Sec1.elementToOctets := by
  rw [DH_of_onCurve T _ h, Sec1.DH]; cases T.mul skX pkY <;> rfl

theorem DeserializePrivateKey_Serialize (skX : ℕ) :
    DeserializePrivateKey T (SerializePrivateKey T skX) = if T.n ∣ skX then none else some (skX % T.n) := by
  have e : GF.val (p := T.n) ((skX : ℤ) mod T.n) = skX % T.n := (val_mod ..).trans (by omega)
  have z : (((skX : ℤ) mod T.n : Fin _) : GF T.n) = 0 ↔ T.n ∣ skX := by
    rw [Nat.dvd_iff_mod_eq_zero, ← e]; exact Fin.ext_iff.trans (by simp [GF.val])
  rw [SerializePrivateKey, ← e, ← if_congr z rfl rfl]
  refine (fun a : GF T.n => (?_ : DeserializePrivateKey T (Sec1.elementToOctets (K := .prime T.n) a) =
    if a = 0 then none else some a.val)) _
  rw [DeserializePrivateKey, Sec1.octetsToElement_elementToOctets (K := .prime T.n)]
  split <;> simp [guard, *]

/-- The strings that are accepted are those of the numbers in `[1, order - 1]`. -/
theorem DeserializePrivateKey_eq_some {skXm skX} : DeserializePrivateKey T skXm = some skX ↔
    0 < skX ∧ skX < T.n ∧ skXm = SerializePrivateKey T skX := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [DeserializePrivateKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Sec1.octetsToElement_eq_some_iff (K := .prime T.n), guard_eq_some] at h
    obtain ⟨a, rfl, _, h, rfl⟩ := h
    refine ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), a.isLt, congrArg _ (Fin.ext ?_)⟩
    exact ((val_mod ..).trans (by rw [← Int.natCast_mod, Nat.mod_eq_of_lt a.val_lt]; rfl)).symm
  · rintro ⟨h, h', rfl⟩
    rw [DeserializePrivateKey_Serialize, ite_eq_right (Nat.not_dvd_of_pos_of_lt h h'), Nat.mod_eq_of_lt h']

theorem nonzero_iff (skX : ℕ) : (group T).Nonzero skX ↔ ¬T.n ∣ skX := by
  show (DeserializePrivateKey T (SerializePrivateKey T skX)).isSome ↔ _
  rw [DeserializePrivateKey_Serialize]; split <;> simp [*]

/-- The domain of a ciphersuite is not used. -/
theorem separated_from_HPKE (C : Ciphersuite) (K : KDF) (E X kem_id bitmask ikm h sizes) :
    DeriveKeyPair T (K.altered C.suite_id E X) (KEM.suite_id kem_id) bitmask ikm h sizes =
      DeriveKeyPair T K (KEM.suite_id kem_id) bitmask ikm h sizes := by
  obtain ⟨a, b⟩ := altered_other K E X (suite_id_prefix_free (C := C) kem_id).symm
  simp only [DeriveKeyPair, rejectionSampling_eq, a]
  unfold candidate
  simp only [b]

variable [GF.OddPrime p]

theorem Deserialize_eq_some {pkXm pkX} :
    DeserializePublicKey T pkXm = some pkX ↔ T.OnCurve (some pkX) ∧ pkXm = SerializePublicKey pkX := by
  have := Sec1.mlen_pos (K := .prime p)
  have e : (SerializePublicKey pkX).toList = Sec1.pointToOctets (K := .prime p) false pkX :=
    List.take_of_length_le (by simp [Sec1.length_pointToOctets])
  rw [DeserializePublicKey, Option.join_eq_some_iff, Sec1.octetsToPoint_eq_some_iff, ← Vector.toList_inj, e]
  refine and_congr_right fun _ => ⟨?_, fun h => .inr (.inl h)⟩
  rintro (h | h | ⟨_, _, -, -, h | h⟩)
  · have := congrArg List.length h; simp [Sec1.length_pointToOctets] at this; omega
  · exact h
  all_goals have := congrArg List.length h; simp at this; omega

variable [v : T.Valid]

theorem pk_eq (skX : ℕ) : pk T skX = (skX • T.base).1 := (val_nsmul skX T.base).symm

/-- A private key has a public key unless it is equivalent to 0. -/
theorem pk_eq_none_iff (skX : ℕ) : pk T skX = none ↔ T.n ∣ skX := by
  rw [pk_eq, ← T.nsmul_base_eq_zero_iff]; exact val_eq_none

/-- On a curve of prime order, DH fails on a valid public key only with a private key that is equivalent to 0. -/
theorem DH_eq_none_iff (one : T.h = 1) (skX) {pkY} (h : T.OnCurve (some pkY)) : DH T skX pkY = none ↔ T.n ∣ skX := by
  have := Fact.mk v.prime
  have o : addOrderOf (⟨_, h⟩ : T.Point) = T.n :=
    addOrderOf_eq_prime (by rw [← one_mul T.n, ← one, ← v.card, card_nsmul_eq_zero']) (mt val_eq_none.2 nofun)
  rw [DH_of_onCurve T _ h, Option.map_eq_none_iff, ← val_nsmul skX ⟨_, h⟩, val_eq_none, ← addOrderOf_dvd_iff_nsmul_eq_zero, o]

theorem correct : (group T).Correct := by
  have on {a A} (h : pk T a = some A) : T.OnCurve (some A) := h ▸ pk_eq T a ▸ (a • T.base).2
  refine ⟨fun {a A b B} hA hB => ?_, fun h => (Deserialize_eq_some T).2 ⟨on h, rfl⟩⟩
  show DH T a B = DH T b A
  rw [DH_of_onCurve T _ (on hA), DH_of_onCurve T _ (on hB), hA.symm.trans (pk_eq T a), hB.symm.trans (pk_eq T b),
    ← val_nsmul, ← val_nsmul, smul_comm]

theorem keysCorrect (one : T.h = 1) : (group T).KeysCorrect := by
  have reduce (k : ℕ) (P : T.Point) : (k % T.n) • P = k • P :=
    (nsmul_eq_mod_nsmul k (by rw [← one_mul T.n, ← one, ← v.card, card_nsmul_eq_zero'])).symm
  refine ⟨fun {a b} (e : DeserializePrivateKey T (SerializePrivateKey T a) = _) => ?_,
    fun {_ a} (e : DeserializePrivateKey T _ = _) => ?_, fun {a} h => ?_, fun {a b B} h _ (e : pk T b = _) => ?_⟩
  · obtain rfl : a % T.n = b := by rw [DeserializePrivateKey_Serialize] at e; split at e <;> simp_all
    refine ⟨(pk_eq ..).trans ((congrArg (·.1) (reduce ..)).trans (pk_eq ..).symm), funext fun B => ?_⟩
    show DH T _ B = DH T _ B
    by_cases h : T.OnCurve (some B)
    · rw [DH_of_onCurve T _ h, DH_of_onCurve T _ h, ← val_nsmul _ ⟨_, h⟩, ← val_nsmul _ ⟨_, h⟩, reduce]
    · simp [DH, validation, h]
  · rwa [((DeserializePrivateKey_eq_some T).1 e).2.2] at e
  · exact Option.isSome_iff_ne_none.2 (mt (pk_eq_none_iff T a).1 ((nonzero_iff ..).1 h))
  · exact Option.isSome_iff_ne_none.2
      (mt (DH_eq_none_iff T one a (e ▸ pk_eq T b ▸ (b • T.base).2)).1 ((nonzero_iff ..).1 h))

/-- The key pair is the result of the loop with its public key, which exists. -/
theorem DeriveKeyPair_eq (K suite_id bitmask ikm h sizes) :
    (DeriveKeyPair T K suite_id bitmask ikm h sizes).map (fun (sk, pkX) => (sk, some pkX)) =
      (rejectionSampling K suite_id T.n _ bitmask (LabeledExtract K suite_id [] (ascii "dkp_prk") ikm) 0 0 sizes).map
        fun sk => (sk, pk T sk) := by
  simp only [DeriveKeyPair]
  rcases e : rejectionSampling .. with _ | sk
  · rfl
  have := List.find?_some (rejectionSampling_eq .. ▸ e)
  rcases e : pk T sk with _ | _
  · have := Nat.le_of_dvd (by simp at this; omega) ((pk_eq_none_iff T sk).1 e); simp at *; omega
  · simp [e]

omit [GF.OddPrime p] v in
theorem nonzero_DeriveKeyPair {K suite_id bitmask ikm h sizes skX pkX}
    (e : DeriveKeyPair T K suite_id bitmask ikm h sizes = some (skX, pkX)) : (group T).Nonzero skX := by
  simp only [DeriveKeyPair, rejectionSampling_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, e, -, -, rfl, -⟩ := e
  have := List.find?_some e
  exact (nonzero_iff ..).2 (Nat.not_dvd_of_pos_of_lt (by simp_all) (by simp_all))

end NIST

/-! ## X25519 and X448 -/

namespace XDH
open Rfc7748
set_option exponentiation.threshold 448

theorem clamp25519_eq (k : Vector Byte 32) : natOfBytesLE (clamp25519 k) = decodeScalar25519 k := rfl
theorem clamp448_eq (k : Vector Byte 56) : natOfBytesLE (clamp448 k) = decodeScalar448 k := rfl

/-- Clamping does not change the scalar. -/
theorem decodeScalar_clamp (a : Vector Byte 32) (b : Vector Byte 56) :
    decodeScalar25519 (clamp25519 a) = decodeScalar25519 a ∧ decodeScalar448 (clamp448 b) = decodeScalar448 b := by
  rw [decodeScalar25519_eq, decodeScalar448_eq, clamp25519_eq, clamp448_eq, decodeScalar25519_eq, decodeScalar448_eq]
  omega

theorem clamped25519_ne_zero (k : Vector Byte 32) : ¬curve25519.order ∣ natOfBytesLE (clamp25519 k) := by
  rw [clamp25519_eq, decodeScalar25519_eq]
  have := Nat.mod_lt (natOfBytesLE k / 8) (Nat.two_pow_pos 251)
  generalize natOfBytesLE k / 8 % 2 ^ 251 = m at *
  rintro ⟨c, h⟩
  obtain ⟨_ | d, rfl⟩ : 8 ∣ c :=
    Nat.Coprime.dvd_of_dvd_mul_left (m := curve25519.order) (by decide +kernel) (by omega)
  · omega
  have := h ▸ Nat.mul_le_mul_left curve25519.order (show 8 ≤ 8 * (d + 1) by omega)
  have : 2 ^ 255 < curve25519.order * 8 := by decide +kernel
  omega

/-- One clamped value is equivalent to 0, and its public key is zero. -/
theorem clamped448_eq_zero (k : Vector Byte 56) :
    (curve448.order ∣ natOfBytesLE (clamp448 k) ↔ natOfBytesLE (clamp448 k) = 4 * curve448.order) ∧
    let k₀ := bytesLE (n := 56) (.ofNat _ (4 * curve448.order))
    natOfBytesLE (clamp448 k₀) = 4 * curve448.order ∧ publicKey448 k₀ = .replicate 56 0 := by
  refine ⟨⟨?_, fun h => h ▸ dvd_mul_left ..⟩, by decide +kernel⟩
  rw [clamp448_eq, decodeScalar448_eq]
  have := Nat.mod_lt (natOfBytesLE k / 4) (Nat.two_pow_pos 445)
  generalize natOfBytesLE k / 4 % 2 ^ 445 = m at *
  rintro ⟨c, h⟩
  obtain ⟨_ | _ | d, rfl⟩ : 4 ∣ c :=
    Nat.Coprime.dvd_of_dvd_mul_left (m := curve448.order) (by decide +kernel) (by omega)
  iterate 2 omega
  have := h ▸ Nat.mul_le_mul_left curve448.order (show 8 ≤ 4 * (d + 2) by omega)
  have : 2 ^ 448 < curve448.order * 8 := by decide +kernel
  omega

/-- The check refuses no key for X25519, and for X448 those that clamp to four times the order. -/
theorem DeserializePrivateKey_eq (a : Vector Byte 32) (b : Vector Byte 56) :
    DHKEM_X25519.DeserializePrivateKey a = some (clamp25519 a) ∧
    DHKEM_X448.DeserializePrivateKey b = if decodeScalar448 b = 4 * curve448.order then none else some (clamp448 b) := by
  refine ⟨by simp [DeserializePrivateKey, clamped25519_ne_zero, guard], ?_⟩
  simp only [DeserializePrivateKey, (clamped448_eq_zero b).1]
  split <;> simp [guard, clamp448_eq, *]

theorem nonzero_iff (a : Vector Byte 32) (b : Vector Byte 56) :
    DHKEM_X25519.Nonzero a ∧ (DHKEM_X448.Nonzero b ↔ decodeScalar448 b ≠ 4 * curve448.order) := by
  obtain ⟨h, h'⟩ := DeserializePrivateKey_eq (clamp25519 a) (clamp448 b)
  refine ⟨Option.isSome_iff_exists.2 ⟨_, h⟩, ?_⟩
  show (DHKEM_X448.DeserializePrivateKey (clamp448 b)).isSome ↔ _
  rw [h', (decodeScalar_clamp a b).2]; split <;> simp [*]

/-- The validation that 7.1.4 asks for: the shared secret is not the all-zero value. -/
theorem DH_eq (a u : Vector Byte 32) (b w : Vector Byte 56) :
    DHKEM_X25519.DH a u = (if X25519 a u = .replicate 32 0 then none else some (X25519 a u)) ∧
    DHKEM_X448.DH b w = if X448 b w = .replicate 56 0 then none else some (X448 b w) := by
  have {n} (x : Vector Byte n) : isAllZero x ↔ x = .replicate n 0 := by simp [isAllZero_iff, Vector.eq_replicate_iff]
  simp only [sharedSecret25519, sharedSecret448, this, and_self]

theorem separated_from_HPKE {n} (pk) (C : Ciphersuite) (K : KDF) (E X kem_id ikm h sizes) :
    DeriveKeyPair (n := n) pk (K.altered C.suite_id E X) (KEM.suite_id kem_id) ikm h sizes =
      DeriveKeyPair pk K (KEM.suite_id kem_id) ikm h sizes := by
  obtain ⟨a, b⟩ := altered_other K E X (suite_id_prefix_free (C := C) kem_id).symm
  simp only [DeriveKeyPair, a, b]

private theorem correct {n pk DH clamp order} (h : ∀ a b, DH a (pk b) = DH b (pk a)) :
    (group (n := n) pk DH clamp order).Correct :=
  ⟨by rintro _ _ _ _ ⟨⟩ ⟨⟩; exact h .., fun _ => rfl⟩

theorem correct25519 : DHKEM_X25519.toGroup.Correct := correct sharedSecret25519_comm
theorem correct448 : DHKEM_X448.toGroup.Correct := correct sharedSecret448_comm

private theorem keysCorrect {n pk DH clamp order} (again : ∀ a, clamp (clamp a) = clamp a)
    (same : ∀ a, pk (clamp a) = pk a ∧ DH (clamp a) = DH a)
    (h : ∀ a b, ¬order ∣ natOfBytesLE (clamp a) → ¬order ∣ natOfBytesLE (clamp b) → DH a (pk b) ≠ none) :
    (group (n := n) pk DH clamp order).KeysCorrect := by
  have e {a b} : DeserializePrivateKey clamp order a = some b ↔ ¬order ∣ natOfBytesLE (clamp a) ∧ clamp a = b := by
    simp [DeserializePrivateKey, Option.bind_eq_some_iff]
  have z {a} (n : (group pk DH clamp order).Nonzero a) : ¬order ∣ natOfBytesLE (clamp a) :=
    let ⟨_, n⟩ := Option.isSome_iff_exists.1 n; again a ▸ (e.1 n).1
  refine ⟨fun {a _} d => ?_, fun d => ?_, fun _ => rfl, ?_⟩
  · obtain ⟨-, rfl⟩ := e.1 d
    exact (again a).symm ▸ ⟨congrArg some (same a).1, (same a).2⟩
  · obtain ⟨n, rfl⟩ := e.1 d
    exact e.2 (by simp only [again]; exact ⟨n, trivial⟩)
  · rintro _ _ _ ha hb ⟨⟩
    exact Option.isSome_iff_ne_none.2 (h _ _ (z ha) (z hb))

private theorem affine {p} [NeZero p] [GF.OddPrime p] {M : Montgomery (GF p)} [M.Smooth] (G : M.Point) :
    ∃ P, uCoordinate M P = Montgomery.u₀ G.1 ∧ addOrderOf P = addOrderOf G :=
  have u (P) : uCoordinate M P = Montgomery.u₀ (Montgomery.Point.equivAffine P).1 := by cases P <;> rfl
  ⟨_, by rw [u, AddEquiv.apply_symm_apply], Montgomery.Point.equivAffine.symm.addOrderOf_eq G⟩

theorem keysCorrect25519 : DHKEM_X25519.toGroup.KeysCorrect := by
  have e (a) := (decodeScalar_clamp a (.replicate _ 0)).1
  refine keysCorrect (fun a => Vector.toList_inj.1 (natOfBytesLE_injective (by simp) (e a)))
    (fun a => ⟨?_, funext fun _ => ?_⟩) fun a b _ hb h => hb ?_
  · simp only [publicKey25519, X25519, e]
  · rw [sharedSecret25519, sharedSecret25519, X25519, X25519, e]
  have : (Montgomery.mk curve25519.A 1).Smooth := inferInstanceAs curve25519.Smooth
  obtain ⟨P, u, o⟩ := affine (M := ⟨curve25519.A, 1⟩) curve25519.base
  rw [sharedSecret25519_eq_none one_ne_zero a _ (decodeScalar25519 b • P)
    (by rw [publicKey25519, X25519_eq one_ne_zero b _ P (u.trans decode_base.1.symm), decode_bytesLE25519]), ← mul_nsmul',
    ← addOrderOf_dvd_iff_nsmul_eq_zero] at h
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide +kernel) (o.trans order_curve25519.1 ▸ h)

theorem keysCorrect448 : DHKEM_X448.toGroup.KeysCorrect := by
  have e (a) := (decodeScalar_clamp (.replicate _ 0) a).2
  refine keysCorrect (fun a => Vector.toList_inj.1 (natOfBytesLE_injective (by simp) (e a)))
    (fun a => ⟨?_, funext fun _ => ?_⟩) fun a b ha hb h => hb ?_
  · simp only [publicKey448, X448, e]
  · rw [sharedSecret448, sharedSecret448, X448, X448, e]
  have : (Montgomery.mk curve448.A 1).Smooth := inferInstanceAs curve448.Smooth
  obtain ⟨P, u, o⟩ := affine (M := ⟨curve448.A, 1⟩) curve448.base
  rw [sharedSecret448_eq_none one_ne_zero a _ (decodeScalar448 b • P)
    (by rw [publicKey448, X448_eq one_ne_zero b _ P (u.trans decode_base.2.symm), decode_bytesLE448])
    (mt (clamped448_eq_zero a).1.2 ha), ← mul_nsmul', ← addOrderOf_dvd_iff_nsmul_eq_zero] at h
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide +kernel) (o.trans order_curve448.1 ▸ h)

end XDH

/-! ## The algorithms of the tables are correct -/

private theorem correct_variant {kem_id} {G : Group} {K f sizes} (c : G.Correct)
    (h : ∀ {s ikm h sk pkX}, f s ikm h = some (sk, pkX) → G.pk sk = some pkX) : (variant kem_id G K f sizes).Correct :=
  { c with pk_GenerateKeyPair e := let ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; h e, pk_DeriveKeyPair := h }

theorem correct_KEMs : DHKEM_P256.Correct ∧ DHKEM_P384.Correct ∧ DHKEM_P521.Correct ∧ DHKEM_X25519.Correct ∧
    DHKEM_X448.Correct := by
  have nist {p} [NeZero p] {T : Domain (.prime p)} {K s b ikm h z sk pkX}
      (e : NIST.DeriveKeyPair T K s b ikm h z = some (sk, pkX)) : NIST.pk T sk = some pkX := by
    simp only [NIST.DeriveKeyPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at e
    obtain ⟨_, -, _, e, rfl, rfl⟩ := e
    exact e
  have xdh {n pk K s ikm h z sk pkX} (e : some (XDH.DeriveKeyPair (n := n) pk K s ikm h z) = some (sk, pkX)) :
      some (pk sk) = some pkX := by cases e; rfl
  exact ⟨correct_variant (NIST.correct _) nist, correct_variant (NIST.correct _) nist, correct_variant (NIST.correct _) nist,
    correct_variant XDH.correct25519 xdh, correct_variant XDH.correct448 xdh⟩

theorem keysCorrect_KEMs : DHKEM_P256.KeysCorrect ∧ DHKEM_P384.KeysCorrect ∧ DHKEM_P521.KeysCorrect ∧
    DHKEM_X25519.KeysCorrect ∧ DHKEM_X448.KeysCorrect :=
  ⟨NIST.keysCorrect _ rfl, NIST.keysCorrect _ rfl, NIST.keysCorrect _ rfl, XDH.keysCorrect25519, XDH.keysCorrect448⟩

theorem AEAD.correct_ofRfc5116 (aead_id) (X : Rfc5116.AEAD) (Nn Nt h) [X.Correct] : (AEAD.ofRfc5116 aead_id X Nn Nt h).Correct := ⟨fun e => by
  obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact Rfc5116.AEAD.tryDecrypt_tryEncrypt _ _ _ _ _ e'⟩

theorem correct_AEADs : AES_128_GCM.Correct ∧ AES_256_GCM.Correct ∧ ChaCha20Poly1305.Correct :=
  ⟨AEAD.correct_ofRfc5116 .., AEAD.correct_ofRfc5116 .., AEAD.correct_ofRfc5116 ..⟩

/-- `Seal` refuses only what is too long, and Export-only refuses everything. -/
theorem Seal_eq_none (aad pt : Bytes) :
    (∀ key nonce, AES_128_GCM.Seal key nonce aad pt = none ↔ 2 ^ 36 - 32 < pt.length ∨ 2 ^ 61 - 1 < aad.length) ∧
    (∀ key nonce, AES_256_GCM.Seal key nonce aad pt = none ↔ 2 ^ 36 - 32 < pt.length ∨ 2 ^ 61 - 1 < aad.length) ∧
    (∀ key nonce, ChaCha20Poly1305.Seal key nonce aad pt = none ↔ 2 ^ 38 - 64 < pt.length ∨ 2 ^ 64 - 1 < aad.length) ∧
    ∀ key nonce, ExportOnly.Seal key nonce aad pt = none ∧ ExportOnly.Open key nonce aad pt = none := by
  refine ⟨?_, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩⟩ <;> simp [Rfc5116.AEAD.tryEncrypt, Rfc8439.P_MAX, Rfc8439.A_MAX] <;> omega

/-- With algorithms of the tables, in the mode that uses every input, sealing succeeds on keys that pass the check of
7.1.2, a PSK and inputs within the limits. -/
theorem Seal_succeeds {D : DHKEM} (hD : D ∈ [DHKEM_P256, DHKEM_P384, DHKEM_P521, DHKEM_X25519, DHKEM_X448])
    {A : AEAD} (hA : A ∈ [AES_128_GCM, AES_256_GCM, ChaCha20Poly1305]) {K sizes skR pkR skS random skE pkE}
    (hR : D.pk skR = some pkR) (hE : D.GenerateKeyPair random = some (skE, pkE))
    (nonzero : D.Nonzero skR ∧ D.Nonzero skS ∧ D.Nonzero skE) {info aad pt psk psk_id h} (got : psk ≠ [] ∧ psk_id ≠ [])
    (short : pt.length ≤ 2 ^ 36 - 32 ∧ aad.length ≤ 2 ^ 61 - 1) :
    (SealAuthPSK ⟨D.toKEM, K, A, sizes⟩ pkR info aad pt psk psk_id skS random h).isSome := by
  have : D.KeysCorrect := List.forall_iff_forall_mem.1
    (show List.Forall (fun D : DHKEM => D.KeysCorrect) [_, _, _, _, _] from keysCorrect_KEMs) D hD
  obtain ⟨⟨ss, enc⟩, e⟩ :=
    Option.isSome_iff_exists.1 ((D.Encap_succeeds hR nonzero.1 hE nonzero.2.2).2 skS nonzero.2.1)
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 <|
    mt (KeySchedule_eq_none_iff (C := ⟨D.toKEM, K, A, sizes⟩) (ROLE := .S) mode_auth_psk ss info psk psk_id h).1
      (by simp [((VerifyPSKInputs_iff psk psk_id).2 mode_auth_psk (by simp)).2 got])
  have : ContextS.Seal x aad pt ≠ none := by
    obtain ⟨a, b, c, -⟩ := Seal_eq_none aad pt
    rw [Ne, ContextS.Seal_eq_none, (KeySchedule_serialize hx).2.2.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    obtain rfl | rfl | rfl := hA <;> simp only [a, b, c] <;> simp <;> omega
  obtain ⟨_, hs⟩ := Option.ne_none_iff_exists'.1 this
  simp [SealAuthPSK, SetupAuthPSKS, show AuthEncap (K := D.toKEM) pkR skS random = _ from e, hx, hs]

/-- With a KEM of Table 2, the two sides agree in each mode. -/
theorem agree_tables {D : DHKEM} (hD : D ∈ [DHKEM_P256, DHKEM_P384, DHKEM_P521, DHKEM_X25519, DHKEM_X448])
    {K A sizes skR pkR skS pkS} (hR : D.pk skR = some pkR) (hS : D.pk skS = some pkS) (info psk psk_id random h h') :
    let C : Ciphersuite := ⟨D.toKEM, K, A, sizes⟩
    Agree (SetupBaseS C pkR info random h) (SetupBaseR C · skR info h) ∧
    Agree (SetupPSKS C pkR info psk psk_id random h') (SetupPSKR C · skR info psk psk_id h') ∧
    Agree (SetupAuthS C pkR info skS random h) (SetupAuthR C · skR info pkS h) ∧
    Agree (SetupAuthPSKS C pkR info psk psk_id skS random h') (SetupAuthPSKR C · skR info psk psk_id pkS h') :=
  have : D.Correct := List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _] from correct_KEMs) D hD
  ⟨SetupBase_agree hR h, SetupPSK_agree hR h', SetupAuth_agree hR hS h, SetupAuthPSK_agree hR hS h'⟩

/-- With a KEM and an AEAD algorithm of the tables, in the mode that uses every input, what is sealed opens. -/
theorem Open_Seal_tables {D : DHKEM} (hD : D ∈ [DHKEM_P256, DHKEM_P384, DHKEM_P521, DHKEM_X25519, DHKEM_X448])
    {A : AEAD} (hA : A ∈ [AES_128_GCM, AES_256_GCM, ChaCha20Poly1305]) {K sizes skR pkR skS pkS}
    (hR : D.pk skR = some pkR) (hS : D.pk skS = some pkS) {info aad pt psk psk_id random h enc ct}
    (e : SealAuthPSK ⟨D.toKEM, K, A, sizes⟩ pkR info aad pt psk psk_id skS random h = some (enc, ct)) :
    OpenAuthPSK ⟨D.toKEM, K, A, sizes⟩ enc skR info aad ct psk psk_id pkS h = some pt := by
  have : D.Correct := List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _, _, _] from correct_KEMs) D hD
  have : A.Correct := List.forall_iff_forall_mem.1 (show List.Forall _ [_, _, _] from correct_AEADs) A hA
  exact Open_Seal (SetupAuthPSK_agree hR hS h) e

end Standards.Rfc9180
