import Theorems.Rfc9846Second.Agree

/-! The two texts of RFC 9846 agree on signature algorithms and CertificateVerify. -/
namespace Standards.Rfc9846Second.Agree
open Rfc9846 hiding Handshake
variable (H : Hash) [SuiteHash H]

open Rfc8017 in
/-- The algorithm of the first text for a scheme, where `D` is the curve that ecdsa_sha1 does not name. -/
def family (e : Rfc8032.Equation) {K} (D : Domain K) (v : BitVec 16) : Scheme → Rfc9846.SignatureScheme
  | .pkcs1 d => rsa_pkcs1 v d.function.bytes
    (match d with | .sha1 => id_sha1 | .sha256 => id_sha256 | .sha384 => id_sha384 | .sha512 => id_sha512)
  | .ecdsa (some E) d => ecdsa v true E.domain d.function (by cases d <;> decide)
  | .ecdsa none d => ecdsa v false D d.function (by cases d <;> decide)
  | .pss _ d => rsa_pss v d.function.bytes (by cases d <;> decide)
  | .ed25519 => ed25519 e
  | .ed448 => ed448 e

theorem scheme (e) {K} (D : Domain K) : ∀ A ∈ [rsa_pkcs1_sha256, rsa_pkcs1_sha384, rsa_pkcs1_sha512,
    ecdsa_secp256r1_sha256, ecdsa_secp384r1_sha384, ecdsa_secp521r1_sha512, rsa_pss_rsae_sha256, rsa_pss_rsae_sha384,
    rsa_pss_rsae_sha512, ed25519 e, ed448 e, rsa_pss_pss_sha256, rsa_pss_pss_sha384, rsa_pss_pss_sha512,
    rsa_pkcs1_sha1, ecdsa_sha1 D], ∃ s ∈ scheme A.value.toNat, A = family e D A.value s := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨_, rfl, rfl⟩

theorem scheme_isSome (c) : (Rfc9846Second.scheme c).isSome ↔ c ∈ [0x0401, 0x0501, 0x0601, 0x0403, 0x0503, 0x0603,
    0x0804, 0x0805, 0x0806, 0x0807, 0x0808, 0x0809, 0x080a, 0x080b, 0x0201, 0x0203] := by
  unfold Rfc9846Second.scheme; split <;> simp_all

/-- `key` under `s` verifies as `pk` under `A`, and `signer` signs as `sk` with `r`. -/
def Verifies (e : Rfc8032.Equation) (s : Scheme) (key : PublicKey) (A : Rfc9846.SignatureScheme) (pk : A.PublicKey) : Prop :=
  ∀ M σ h, verifies e s key M σ = if A.handshake then some (A.verify pk M σ h) else none

def Signs (s : Scheme) (signer : Signer) (A : Rfc9846.SignatureScheme) (sk : A.PrivateKey) (r : A.Randomness) : Prop :=
  ∀ M h, sign s signer M = if A.handshake then A.sign sk r M h else some none

variable (e : Rfc8032.Equation) {K} (D : Domain K) (v : BitVec 16)

theorem verifies_rsa (rsae d P) : Verifies e (.pkcs1 d) (.rsa rsae P) (family e D v (.pkcs1 d)) P ∧
    (d ≠ .sha1 → Verifies e (.pss rsae d) (.rsa rsae P) (family e D v (.pss rsae d)) P) :=
  ⟨fun _ _ _ => rfl, fun h _ _ _ => dif_yes ⟨rfl, h, by cases d <;> decide⟩ ..⟩

theorem signs_rsa (rsae d P salt) : Signs (.pkcs1 d) (.rsa rsae P salt) (family e D v (.pkcs1 d)) P () ∧
    (d ≠ .sha1 → Signs (.pss rsae d) (.rsa rsae P salt) (family e D v (.pss rsae d)) P (salt _)) :=
  ⟨fun _ _ => rfl, fun h _ _ => congrArg some (dif_yes ⟨rfl, h, by cases d <;> decide⟩ ..)⟩

/-- The first text does not read the OID of the key. -/
theorem verifies_oid (rsae d P M σ) : verifies e (.pss rsae d) (.rsa (!rsae) P) M σ = none :=
  dif_no (by simp) ..

private theorem short (d : Digest) {M : Bytes} (h : M.length < 2 ^ 61) : (bitsOfBytesMsb M).length < 2 ^ d.function.B := by
  have : 2 ^ 64 ≤ 2 ^ d.function.B := by cases d <;> decide
  simp; omega

theorem verifies_ec (E d Q) (h : d ≠ .sha1) :
    Verifies e (.ecdsa (some E) d) (.ec E Q) (family e D v (.ecdsa (some E) d)) (some Q) := fun M σ hM => by
  refine (dif_yes ⟨rfl, h, short d hM⟩ ..).trans (congrArg some ?_)
  simp only [family, X690.decode, X690.ofValue]
  split
  · simp [*, X690.Syntax.guess, X690.value]
  · cases e : X690.Value.decode σ <;> simp [X690.Syntax.guess]
    split <;> simp_all

theorem signs_ec (E d x k) (h : d ≠ .sha1) :
    Signs (.ecdsa (some E) d) (.ec E x k) (family e D v (.ecdsa (some E) d)) x k := fun M hM => by
  refine (dif_yes ⟨rfl, h, short d hM⟩ ..).trans ?_
  simp only [family]
  rcases Fips186.ECDSA.sign _ _ _ _ _ (short d hM) with _ | _ | _ <;> rfl

theorem verifies_ed (A B) : Verifies e .ed25519 (.ed25519 A) (ed25519 e) A ∧ Verifies e .ed448 (.ed448 B) (ed448 e) B := by
  refine ⟨fun M σ h => (dif_yes (by omega) ..).trans ?_, fun M σ h => ?_⟩ <;> simp only [verifies] <;> split <;> simp [*]

theorem signs_ed (a b) : Signs .ed25519 (.ed25519 a) (ed25519 e) a () ∧ Signs .ed448 (.ed448 b) (ed448 e) b () :=
  ⟨fun _ _ => congrArg some (dif_yes (by omega) ..), fun _ _ => rfl⟩

variable {A : Rfc9846.SignatureScheme} {s : Scheme} (named : Rfc9846Second.scheme A.value.toNat = some s)
include named

theorem certificateVerify {signer sk r} (signs : Signs s signer A sk r) (sender context certificate h) :
    certificateVerify A.value.toNat signer (Rfc9846.covered H sender (Transcript_Hash H _ h.1)) =
      (CertificateVerify.sign H A sender context certificate sk r h).map
        (·.bind fun m => Ty.write Handshake (15, m.encode)) := by
  have short := (length_covered H sender (Transcript_Hash H _ h.1)).trans_lt
    (show _ < 2 ^ 61 by have := SuiteHash.sizes (Hash := H); omega)
  simp only [Rfc9846Second.certificateVerify, named, signs _ short, h.2, CertificateVerify.sign, ↓reduceIte]
  rcases A.sign _ _ _ short with _ | _ | σ
  iterate 2 rfl
  by_cases l : σ.length ≤ 2 ^ 16 - 1
  · simp [message, show σ.length ≤ 65535 from l, show Ty.write Rfc9846Second.CertificateVerify (A.value.toNat, σ) = _ from
      CertificateVerify.write ⟨A.value, σ, by omega⟩]
  · simp [message, Ty.write, Rfc9846Second.prefixed, show ¬σ.length ≤ 65535 from l]

/-- The first text leaves the list of offered algorithms to the negotiation. -/
theorem checkCertificateVerify {key pk} (verifies : Verifies e s key A pk) (offered sender context certificate h M)
    (m) (read : Handshake.select .certificate_verify Rfc9846.CertificateVerify.read M = some m)
    (algorithm : m.algorithm = A.value) :
    checkCertificateVerify e offered key (Rfc9846.covered H sender (Transcript_Hash H _ h)) M = .ok () ↔
      A.value.toNat ∈ offered ∧ CertificateVerify.verify H A sender context certificate pk m h := by
  have short := (length_covered H sender (Transcript_Hash H _ h)).trans_lt
    (show _ < 2 ^ 61 by have := SuiteHash.sizes (Hash := H); omega)
  have e := opened CertificateVerify.read .certificate_verify M
  rw [read] at e
  simp only [Rfc9846Second.checkCertificateVerify, show Rfc9846Second.opened 15 _ M = _ from e, bind_eq_ok,
    orAbort_eq_ok, forbid_eq_ok, CertificateVerify.verify]
  cases h : A.handshake <;> simp [signature, algorithm, named, verifies _ _ short, h]

end Standards.Rfc9846Second.Agree
