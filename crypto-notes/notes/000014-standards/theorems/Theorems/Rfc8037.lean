import Standards.Rfc8037
import Theorems.Rfc7518
import Theorems.Rfc7748
import Theorems.Rfc8032

/-! Keys are read as they were written, signatures validate, and both parties determine the same CEK. -/
namespace Standards.Rfc8037
open Rfc4648 Rfc7515 Rfc7516 Rfc7518

private theorem size {n} (X : Vector Byte n) : sized n X.toList = some X := sized_eq_some.2 rfl

private theorem readPublic_append (key : Public) (more : Object) : readPublic (key.toJWK ++ more) = some key := by
  obtain ⟨crv, x⟩ := key
  cases crv <;> simp [readPublic, Public.toJWK, kty, Object.required, List.lookup, Json.string?, Json.octets?, Crv.name,
    guard, BASE64URL.decode_eq_some.2 rfl, size]

theorem Public.ofJWK_toJWK (key : Public) : ofJWK key.toJWK = some key := by
  simpa [ofJWK, guard, toJWK, Object.names] using readPublic_append key []

theorem Private.ofJWK_toJWK (key : Private) : ofJWK key.toJWK = some key ∧ Public.ofJWK key.toJWK = none := by
  constructor
  · rw [ofJWK, toJWK, readPublic_append]
    simp [Public.toJWK, Object.required, List.lookup, Json.string?, Json.octets?, BASE64URL.decode_eq_some.2 rfl,
      size]
  · simp [Public.ofJWK, toJWK, guard, Object.names]

/-- 2: the names are in lexicographic order. -/
theorem lexicographic : "crv" < "kty" ∧ "kty" < "x" := by decide +kernel

theorem validate_sign {key alg M σ} (h : sign key alg M = some σ) (e) : validate e key.toPublic alg M σ := by
  have any {n} (X : Vector Byte n) (p) : (sized n X.toList).any p = p X := by rw [size, Option.any_some]
  obtain ⟨⟨crv, x⟩, d : crv.Octets⟩ := key
  cases crv <;> simp only [sign, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, exists_const,
    Option.pure_def, Option.dite_none_right_eq_some, Option.some.injEq, reduceCtorEq, and_false] at h
  · obtain ⟨rfl, rfl, s, rfl⟩ := h
    exact Bool.and_eq_true_iff.2 ⟨rfl, (any ..).trans ((dif_yes s ..).trans (Rfc8032.Ed25519.verify_sign d))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact Bool.and_eq_true_iff.2 ⟨rfl, (any ..).trans (Rfc8032.Ed448.verify_sign d)⟩

theorem short_of_validate {e x alg M σ} (h : validate e ⟨.Ed25519, x⟩ alg M σ) : Rfc8032.Ed25519.Short M := by
  by_contra n; simp [validate, n] at h

/-- 3.1 and 3.2: a subtype serves for signatures or for ECDH-ES, and not for both. -/
theorem subtypes (key : Private) :
    (key.crv ∈ [Crv.Ed25519, .Ed448] → ∀ checks header alg n random X,
      (∀ ephemeral, encryptKey checks key.toPublic ephemeral header alg n >>= Rfc7516.encryptKey random = none) ∧
      decryptKey checks key header alg n >>= Rfc7516.decryptKey random X = none) ∧
    (key.crv ∈ [Crv.X25519, .X448] → ∀ alg M, sign key alg M = none ∧ ∀ e σ, ¬validate e key.toPublic alg M σ) := by
  obtain ⟨⟨crv, x⟩, d : crv.Octets⟩ := key
  refine ⟨fun h checks header alg n random X => ?_, by cases crv <;> simp [sign, validate]⟩
  have none {a : ECDH_ES.Agreement} (h : ∀ epk L KDF, a epk (L := L) KDF = none) (id n) :
      ECDH_ES.agreedKey a header id n = none := by simp [ECDH_ES.agreedKey, h]
  have Z (s u) : Z checks crv s u = .none := by cases crv <;> simp_all [Rfc8037.Z, ECDH]
  have p (e) := none (a := producer checks ⟨crv, x⟩ e) (by simp [producer, Z])
  have r := none (a := recipient checks ⟨⟨crv, x⟩, d⟩) (by simp [recipient, Z])
  unfold encryptKey decryptKey
  rcases JWE.algorithms.lookup alg with _ | _ | _ | _ | _ | (_ | _) | _ | _ <;>
    simp [ECDH_ES.mode, Rfc7516.encryptKey, Rfc7516.decryptKey, p, r]

/-- The hypothesis of `Rfc7515.validate_create`. -/
theorem accepted (key : Private) {I : Implementation} {p o} (e)
    (u : ∀ members, I.members p = some members → I.Understands (members ++ o)) :
    Operation.Accepted ⟨p, o, fun alg M => pure (sign key alg M)⟩ I fun _ => validate e key.toPublic := by
  intro m header hm hj
  obtain rfl : m ++ o = header := by simp_all [JOSE_Header, Json.object?]
  exact ⟨u m hm, fun _ _ _ _ h => validate_sign (Option.some.inj h) e⟩

/-- The public key belongs to the private key. -/
def Private.Valid (key : Private) : Prop := ephemeralPublic key.crv key.d = some key.toPublic

theorem Private.Valid.witness : ∀ crv ∈ [Crv.X25519, .X448], ∀ d : crv.Octets, ∃ x, Valid ⟨⟨crv, x⟩, d⟩ := by
  simp only [List.forall_mem_cons]
  exact ⟨fun d => ⟨Rfc7748.publicKey25519 d, rfl⟩, fun d => ⟨Rfc7748.publicKey448 d, rfl⟩, nofun⟩

/-- 3.2.1: the receiver computes the Z value of the sender. -/
theorem agree {key : Private} (h : key.Valid) (checks ephemeral) :
    ECDH_ES.Agree (recipient checks key) (producer checks key.toPublic ephemeral) := by
  intro epk L KDF k e
  obtain ⟨⟨crv, x⟩, d : crv.Octets⟩ := key
  unfold producer at e; unfold recipient Private.Valid at *
  cases crv <;> simp [ephemeralPublic, Z, ECDH, base, Option.bind_eq_some_iff] at h e ⊢ <;> subst h
  · exact ⟨_, e.1, rfl, Rfc7748.X25519_comm .. ▸ e.2⟩
  · exact ⟨_, e.1, rfl, Rfc7748.X448_comm .. ▸ e.2⟩

/-- 3.2.1 and 4: with the check, Z is the shared secret of RFC 7748, section 6. -/
theorem Z_eq : Z true .X25519 = Rfc7748.sharedSecret25519 ∧ Z true .X448 = Rfc7748.sharedSecret448 ∧ Z false = ECDH := by
  have {n} (K : Vector Byte n) : (some K).filter (fun Z : Vector Byte n => true → ¬Rfc7748.isAllZero Z) =
      if Rfc7748.isAllZero K then none else some K := by cases e : Rfc7748.isAllZero K <;> simp [Option.filter, e]
  exact ⟨funext₂ fun a u => this (Rfc7748.X25519 a u), funext₂ fun a u => this (Rfc7748.X448 a u), by funext c a u; unfold Z; cases ECDH c a u <;> rfl⟩

theorem recovers {key : Private} (h : key.Valid) (checks ephemeral header) :
    Recovers (decryptKey checks key) (encryptKey checks key.toPublic ephemeral) header := by
  intro a n m random CEK X hm e
  simp only [encryptKey, decryptKey, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm ⊢
  obtain ⟨alg, ha, hm⟩ := hm
  cases alg <;> simp only [reduceCtorEq, Option.pure_def, Option.some.injEq] at hm
  subst hm
  exact ⟨_, ⟨_, ha, rfl⟩, ECDH_ES.decryptKey_mode (agree h _ _) e⟩

/-- A.3. -/
theorem example_thumbprint : ∃ h, BASE64URL
    ((Public.mk .Ed25519 (bytesBE 0xd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a)).thumbprint
      Fips180.SHA256.bytes h) = "kPrK_qmxVWaYVA9wwBF6Iuo3vVzz7TxHCTwXBygrS4k" := by
  rw [Fips180.Fast.SHA256.bytes_eq]; decide +kernel

theorem example_canonical :
    (Public.mk .Ed25519 (bytesBE 0xd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a)).canonical =
      "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo\"}" := by
  decide +kernel

end Standards.Rfc8037
