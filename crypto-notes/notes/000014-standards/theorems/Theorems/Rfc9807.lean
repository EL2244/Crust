import Standards.Rfc9807.Kernel
import Standards.Rfc9807.Lemmas
import Theorems.Rfc9180.Algorithms
import Theorems.Rfc9497

/-! RFC 9807: a login with the registered password gives both parties the same key, and when a step can fail. -/
namespace Standards.Rfc9807
open Rfc8032 (ascii)
open Rfc9497 (Ciphersuite PrivateInput)

/-! ## The groups -/

/-- What 6.4.1 and 10.7 ask of a group. `Pair k B` says that `B` is the public key of `k`. -/
structure Group.Correct (E : Group) (Pair : E.PrivateKey → Vector Byte E.Npk → Prop) : Prop where
  derive {seed k B} : E.DeriveDiffieHellmanKeyPair seed = some (k, B) → Pair k B
  valid {k B} : Pair k B → E.valid B
  refuse {k B K} : E.DiffieHellman k B = some K → E.valid B
  shared {a A b B} : Pair a A → Pair b B → ∃ K, E.DiffieHellman a B = some K ∧ E.DiffieHellman b A = some K

section
variable {G : Ciphersuite} [GF.OddPrime G.Order] {Log : G.Element → G.Scalar → Prop} (h : G.toGroup.Lawful Log)
include h

/-- The only errors are those of 10.7. -/
theorem primeOrderGroup.DiffieHellman_eq_none {k : G.Scalar} {B} :
    (primeOrderGroup G).DiffieHellman k B = none ↔ ¬(primeOrderGroup G).valid B ∨ k = 0 := by
  rcases e : G.DeserializeElement B with _ | A
  · simp [DiffieHellman, valid, e]
  obtain ⟨⟨a, n, l⟩, -⟩ := h.deserialize e
  have := h.equal (h.mul k l) h.identity
  by_cases z : k = 0
  · refine iff_of_true ?_ (.inr z)
    simp [DiffieHellman, e, this.2 (by simp [z]), failure]
  · have s := h.serialize (h.mul k l) (mul_ne_zero z n)
    simp [DiffieHellman, valid, e, mt this.1 (mul_ne_zero z n), z, Option.isSome_iff_ne_none.1 s]

theorem primeOrderGroup.correct :
    (primeOrderGroup G).Correct fun (k : G.Scalar) B => k ≠ 0 ∧ G.SerializeElement (G.ScalarMultGen k) = some B := by
  have read {k : G.Scalar} {B} (p : k ≠ 0 ∧ G.SerializeElement (G.ScalarMultGen k) = some B) :=
    h.deserialize_serialize (h.multGen k) p.1 p.2
  refine ⟨fun e => ?_, fun p => ?_, fun e => ?_, fun {a : G.Scalar} {A} {b : G.Scalar} {B} p q => ?_⟩
  · simp only [DeriveDiffieHellmanKeyPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at e
    obtain ⟨_, _, e, _, s, rfl, rfl⟩ := e
    obtain ⟨n, l⟩ := Rfc9497.deriveKeyPair_spec h e
    exact ⟨n, ((h.canonical (h.multGen _) l).2 rfl).trans s⟩
  · obtain ⟨_, e, -⟩ := read p; simp [valid, e]
  · exact by_contra fun n => nomatch e.symm.trans ((DiffieHellman_eq_none h).2 (.inl n))
  · obtain ⟨⟨_, eA, lA⟩, _, eB, lB⟩ := And.intro (read p) (read q)
    have n := mul_ne_zero p.1 q.1
    obtain ⟨K, e⟩ := Option.isSome_iff_exists.1 (h.serialize (h.mul a lB) n)
    have e' := ((h.canonical (h.mul b lA) (h.mul a lB)).2 (mul_comm ..)).trans e
    exact ⟨K, by simp [DiffieHellman, eB, mt (h.equal (h.mul a lB) h.identity).1 n, e],
      by simp [DiffieHellman, eA, mt (h.equal (h.mul b lA) h.identity).1 (mul_comm a b ▸ n), e']⟩

end

open Rfc9496.ristretto255 renaming identity → I in
open Rfc9496.ristretto255 (Decode Encode Equals mul) in
/-- In the terms of RFC 9496. -/
theorem ristretto255.DiffieHellman_eq (k B) : ristretto255.DiffieHellman k B = (Decode B).bind fun A =>
    if Equals A I ∨ Equals (mul k A) I then none else some (Encode (mul k A)) := by
  change ((Decode B.toList).bind fun A => (guard (¬Equals A I) : Option Unit).bind fun _ => some A).bind (fun A =>
    if Equals (mul k A) I then _ else some (Encode (mul k A))) = _
  rw [Option.bind_assoc]; congr; funext A
  by_cases Equals A I <;> simp [guard, failure, *]; rfl

open Rfc9496.ristretto255 renaming identity → I in
open Rfc9496.ristretto255 (Decode Equals) in
theorem ristretto255.valid_iff {B} : ristretto255.valid B ↔ ∃ A ∈ Decode B, ¬Equals A I := by
  change ((Decode B.toList).bind fun A => (guard (¬Equals A I) : Option Unit).bind fun _ => some A).isSome ↔ _
  rcases Decode B.toList with _ | A; · simp
  by_cases Equals A I <;> simp [guard, failure, *]

/-- In the terms of SEC 1, 2.3.3 and 2.3.4, and of SP 800-56A, 5.6.2.3.4. -/
theorem P256.DiffieHellman_eq (k B) : (P256.DiffieHellman k B).map (·.toList) = do
    let A ← Sp80056a.ECC.partialValidation Sp800186.P256 (← Sec1.octetsToPoint Sp800186.P256.toCurve B).val
    return Sec1.pointToOctets true (some (← Sp800186.P256.mul k.val A)) := by
  change Option.map _ (((Sec1.octetsToPoint Sp800186.P256.toCurve B.toList).bind fun A =>
    (Sp80056a.ECC.partialValidation Sp800186.P256 A.val).bind fun A => some (some A)).bind fun A =>
      if decide (Sp800186.P256.mul k.val A = none) then _ else Rfc9497.P256.suite.SerializeElement (Sp800186.P256.mul k.val A)) = _
  simp only [Option.bind_assoc, Option.map_bind, Option.bind_eq_bind, Option.bind_some, Function.comp_def]
  congr; funext _; congr; funext A
  rcases Sp800186.P256.mul k.val A with _ | K
  · rfl
  · exact congrArg some (List.take_of_length_le (Sec1.length_pointToOctets true (some K)).le)

theorem P256.valid_iff {B} : P256.valid B ↔ ∃ A ∈ Sec1.octetsToPoint Sp800186.P256.toCurve B,
    (Sp80056a.ECC.partialValidation Sp800186.P256 A.val).isSome := by
  change ((Sec1.octetsToPoint Sp800186.P256.toCurve B.toList).bind fun A =>
    (Sp80056a.ECC.partialValidation Sp800186.P256 A.val).bind fun A => some (some A)).isSome ↔ _
  rcases Sec1.octetsToPoint _ B.toList with _ | A; · simp
  simp only [Option.bind_some, Option.mem_def, Option.some.injEq, exists_eq_left']
  cases Sp80056a.ECC.partialValidation _ A.val <;> simp

namespace Curve25519
open Rfc7748

private theorem scalar (seed : Vector Byte 32) :
    decodeScalar25519 (bytesLE (.ofNat (8 * 32) (decodeScalar25519 seed))) = decodeScalar25519 seed := by
  rw [decodeScalar25519_eq, natOfBytesLE_bytesLE, decodeScalar25519_eq, BitVec.toNat_ofNat]; omega

private theorem multiples : ∃ P : (Montgomery.mk curve25519.A 1).toAffine.Point,
    uCoordinate _ P = decodeUCoordinate25519 base25519 ∧ addOrderOf P = curve25519.order := by
  refine ⟨(Montgomery.Point.equivAffine (M := curve25519)).symm curve25519.base, ?_,
    (AddEquiv.addOrderOf_eq ..).trans order_curve25519.1⟩
  have this (P) : (Montgomery.Point.equivAffine (M := curve25519) P).1 = some curve25519.P → uCoordinate _ P = curve25519.P.1 := by
    cases P
    exacts [nofun, fun e => congrArg Prod.fst (Option.some.inj e)]
  exact (this _ (by rw [AddEquiv.apply_symm_apply]; rfl)).trans decode_base.1.symm

/-- The derivation does not fail, and the key computes what its seed does. -/
theorem derive_eq (seed) : ∃ k : Vector Byte 32, Curve25519.DeriveDiffieHellmanKeyPair seed = some (k, publicKey25519 seed) ∧
    natOfBytesLE k = decodeScalar25519 seed ∧ X25519 k = X25519 seed := by
  have same : X25519 (bytesLE (.ofNat (8 * 32) (decodeScalar25519 seed))) = X25519 seed := by
    funext u; rw [X25519, scalar, X25519]
  obtain ⟨P, u, o⟩ := multiples
  have := mt (sharedSecret25519_eq_none one_ne_zero seed _ P u).1 <| by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, o]; decide +kernel
  refine ⟨_, ?_, ?_, same⟩
  · simp only [sharedSecret25519, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at this
    simp [DeriveDiffieHellmanKeyPair, sharedSecret25519, same, this, publicKey25519]
  · rw [natOfBytesLE_bytesLE, decodeScalar25519_eq, BitVec.toNat_ofNat]; omega

theorem DiffieHellman_eq_some {k B K} : Curve25519.DiffieHellman k B = some K ↔ ¬isAllZero K ∧ X25519 k B = K := by
  simp +contextual [DiffieHellman, sharedSecret25519, and_comm, iff_def]

/-- The keys that are refused are the points of small order, on the curve (`B = 1`) or on its twist. -/
theorem DiffieHellman_eq_none {B : F25519} (hB : B ≠ 0) (k u) (P : (Montgomery.mk curve25519.A B).toAffine.Point)
    (h : uCoordinate _ P = decodeUCoordinate25519 u) : Curve25519.DiffieHellman k u = none ↔ 8 • P = 0 :=
  sharedSecret25519_eq_none hB k u P h

theorem correct : Curve25519.Correct fun k B => B = publicKey25519 k := by
  refine ⟨fun {seed k B} e => ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · obtain ⟨_, e', -, s⟩ := derive_eq seed
    cases e.symm.trans e'; rw [publicKey25519, publicKey25519, s]
  · rintro a _ b _ rfl rfl
    obtain ⟨P, u, o⟩ := multiples
    have := mt (sharedSecret25519_eq_none one_ne_zero a (publicKey25519 b) (decodeScalar25519 b • P) (by
      rw [publicKey25519, X25519_eq one_ne_zero b _ P u, decode_bytesLE25519])).1 <| by
        rw [← mul_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, o, primes25519.2.1.dvd_mul]
        exact not_or.2 ⟨Rfc9180.XDH.clamped25519_ne_zero b, by decide +kernel⟩
    obtain ⟨K, e⟩ := Option.ne_none_iff_exists'.1 this
    exact ⟨K, e, (sharedSecret25519_comm ..).trans e⟩

end Curve25519

/-! ## The protocol -/

section
variable [C : Configuration] [GF.OddPrime OPRF.Order] {Log : OPRF.Element → OPRF.Scalar → Prop}
  {Pair : PrivateKey → Vector Byte Npk → Prop} (h : OPRF.toGroup.Lawful Log) (g : C.Group.Correct Pair)
  {password : PrivateInput} {id : Bytes} {oprf_seed : Vector Byte Nh} {skS : PrivateKey} {pkS : Vector Byte Npk}
  {idS idU : Option Identity} {record : RegistrationRecord} {export_key : Vector Byte Nh}
include h

/-- The first step fails only in `Blind`, and then with every blind. -/
theorem CreateRegistrationRequest_eq_none {blind blind'} :
    CreateRegistrationRequest password blind = none ↔ Blind password blind' = none := by
  refine .trans (b := Blind password blind = none) ?_ (by simp [Rfc9497.OPRF.Blind_eq])
  rcases e : Blind password blind with _ | ⟨_, A⟩
  · simp [CreateRegistrationRequest, e]
  obtain ⟨_, n, l⟩ := Rfc9497.OPRF.Blind_log h e
  obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 (h.serialize l n)
  simp [CreateRegistrationRequest, e, s]

/-- So it does not fail after a registration. -/
theorem CreateCredentialRequest_eq_none {blind blind'} : CreateCredentialRequest password blind = none ↔
    CreateRegistrationRequest password blind' = none := by
  simp [CreateCredentialRequest_eq, CreateRegistrationRequest_eq_none h (blind' := blind)]

/-- The value that the password, the credential identifier and `oprf_seed` determine. -/
def randomized (password : PrivateInput) (id : Bytes) (oprf_seed : Vector Byte Nh) : Option (Vector Byte Nx) := do
  let seed ← Expand oprf_seed (id ++ ascii "OprfKey") Nok
  let (oprf_key, _) ← DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair")
  let oprf_output : Bytes ← Rfc9497.OPRF.Evaluate OPRF (contextString OPRF) oprf_key password
  Extract [] (oprf_output ++ (← Stretch oprf_output))

/-- `randomized_password` does not depend on the blind. -/
theorem randomize_eq {blind blind' request response} (e₁ : CreateRegistrationRequest password blind = some (request, blind'))
    (e₂ : CreateRegistrationResponse request pkS id oprf_seed = some response) :
    randomize password blind' response.evaluated_message = randomized password id oprf_seed := by
  simp only [CreateRegistrationRequest, CreateRegistrationResponse, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, Prod.exists] at e₁ e₂
  obtain ⟨_, A, hA, _, sA, rfl, rfl⟩ := e₁
  obtain ⟨_, hs, k, _, hk, A', hA', _, sB, rfl⟩ := e₂
  obtain ⟨a, n, l⟩ := Rfc9497.OPRF.Blind_log h hA
  obtain ⟨_, e, l'⟩ := h.deserialize_serialize l n sA
  cases e.symm.trans hA'
  obtain ⟨B', hB', lB⟩ :=
    h.deserialize_serialize (h.mul k l') (mul_ne_zero (Rfc9497.deriveKeyPair_spec h hk).1 n) sB
  simp only [randomize, randomized, hs, hk, hB', Option.bind_eq_bind, Option.bind_some,
    Rfc9497.OPRF.correct h hA ⟨_, l, l'⟩ ⟨_, h.mul k l', lB⟩]

/-- The registration of section 5 ends with these outputs. -/
def Registered (password : PrivateInput) (pkS : Vector Byte Npk) (id : Bytes) (oprf_seed : Vector Byte Nh)
    (idS idU : Option Identity) (record : RegistrationRecord) (export_key : Vector Byte Nh) : Prop :=
  ∃ blind nonce, (do
    let (request, blind) ← CreateRegistrationRequest password blind
    let response ← CreateRegistrationResponse request pkS id oprf_seed
    FinalizeRegistrationRequest password blind response idS idU nonce) = some (record, export_key)

private theorem stored (r : Registered password pkS id oprf_seed idS idU record export_key) :
    ∃ rp nonce, randomized password id oprf_seed = some rp ∧
      Store rp pkS idS idU nonce = some (record.envelope, record.client_public_key, record.masking_key, export_key) := by
  simp only [Registered, FinalizeRegistrationRequest_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, Prod.exists] at r
  obtain ⟨_, nonce, _, _, e₁, response, e₂, _, -, rp, e, _, _, _, _, s, rfl, rfl⟩ := r
  exact ⟨rp, nonce, randomize_eq h e₁ e₂ ▸ e, server_public_key_eq e₂ ▸ s⟩

include g

theorem acceptRecord_registered (r : Registered password pkS id oprf_seed idS idU record export_key) :
    acceptRecord record = some record := by
  obtain ⟨_, _, -, s⟩ := stored h r
  obtain ⟨-, -, _, _, -, d, -⟩ := Store_eq_some.1 s
  simp [acceptRecord, g.valid (g.derive d), guard]

variable {ke1 : KE1} {ke2 : KE2} {client : ClientState} {server : ServerState}

omit h [GF.OddPrime OPRF.Order] in
/-- 10.7: a step that succeeds has validated every key of the other party. -/
theorem validated :
    (∀ {blind response nonce}, (FinalizeRegistrationRequest password blind response idS idU nonce).isSome →
      valid response.server_public_key) ∧
    ((acceptRecord record).isSome → valid record.client_public_key) ∧
    (∀ {r₁ r₂ r₃}, (GenerateKE2 idS skS pkS record id oprf_seed ke1 idU r₁ r₂ r₃).isSome →
      valid ke1.auth_request.client_public_keyshare ∧ valid record.client_public_key) ∧
    ((GenerateKE3 client idU idS ke2).isSome → valid ke2.auth_response.server_public_keyshare ∧
      ∀ x ∈ RecoverCredentials client.password client.blind ke2.credential_response idS idU,
        valid x.2.1.server_public_key) := by
  simp only [FinalizeRegistrationRequest, acceptRecord, GenerateKE2, AuthServerRespond, GenerateKE3, AuthClientFinalize,
    Option.isSome_iff_exists, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.mem_def, guard]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨_, _, e, -⟩; split at e <;> simp_all [failure]
  · rintro ⟨_, _, e, -⟩; split at e <;> simp_all [failure]
  · rintro _ _ _ ⟨_, _, -, _, ⟨_, -, _, -, _, -, _, -, _, a, _, -, _, b, -⟩, -⟩; exact ⟨g.refuse a, g.refuse b⟩
  · rintro ⟨_, _, e, _, ⟨_, a, _, b, -⟩, -⟩; exact ⟨g.refuse a, fun _ e' => Option.some.inj (e.symm.trans e') ▸ g.refuse b⟩

omit h [GF.OddPrime OPRF.Order] in
/-- A login from a backup succeeds for every record that `Store` makes from it, whatever the keys of the server are. -/
theorem complete_of_Store {rp nonce} (s : Store rp pkS idS idU nonce =
      some (record.envelope, record.client_public_key, record.masking_key, export_key)) (hS : Pair skS pkS)
    {blind r₁ r₂ r₃ r₄ r₅} (e₁ : GenerateKE1 password blind r₁ r₂ = some (ke1, client))
    (e₂ : GenerateKE2 idS skS pkS record id oprf_seed ke1 idU r₃ r₄ r₅ = some (ke2, server)) :
    ∃ ke3 session_key, GenerateKE3.fromBackup client rp idU idS ke2 = some (ke3, session_key, export_key) ∧
      ServerFinish server ke3 = some session_key := by
  obtain ⟨-, m, _, skU, -, dU, recover⟩ := Store_eq_some.1 s
  simp only [GenerateKE1, AuthClientStart, GenerateKE2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, Prod.exists] at e₁ e₂
  obtain ⟨_, _, -, _, _, ⟨_, -, _, -, k, _, d, rfl, rfl⟩, rfl, rfl⟩ := e₁
  obtain ⟨_, e₂, auth, state, e₃, rfl, rfl⟩ := e₂
  obtain ⟨-, -, _, p, masked⟩ := CreateCredentialResponse_eq_some.1 e₂
  have comm {a A b B} (p : Pair a A) (q : Pair b B) : DiffieHellman a B = DiffieHellman b A :=
    let ⟨_, e, e'⟩ := g.shared p q; e.trans e'.symm
  have := AuthClientFinalize_eq (skU := skU) (secret := k) e₃ (fun _ _ _ d' => ⟨comm (g.derive d) (g.derive d'),
    comm (g.derive d) hS, comm (g.derive dU) (g.derive d')⟩) auth.server_mac
  exact ⟨⟨state.expected_client_mac⟩, state.session_key, by
    simp [GenerateKE3.fromBackup, RecoverCredentials.fromBackup_eq m p masked, recover, this], ServerFinish_eq_some.2 ⟨rfl, rfl⟩⟩

/-- With the backup of 10.13, a login with any password succeeds. -/
theorem complete_fromBackup (r : Registered password pkS id oprf_seed idS idU record export_key) (hS : Pair skS pkS)
    {rp} (backup : randomized password id oprf_seed = some rp) {password' blind r₁ r₂ r₃ r₄ r₅}
    (e₁ : GenerateKE1 password' blind r₁ r₂ = some (ke1, client))
    (e₂ : GenerateKE2 idS skS pkS record id oprf_seed ke1 idU r₃ r₄ r₅ = some (ke2, server)) :
    ∃ ke3 session_key, GenerateKE3.fromBackup client rp idU idS ke2 = some (ke3, session_key, export_key) ∧
      ServerFinish server ke3 = some session_key := by
  obtain ⟨_, _, e, s⟩ := stored h r
  cases e.symm.trans backup
  exact complete_of_Store g s hS e₁ e₂

/-- Figure 2: after a registration, a login with the same inputs gives the client the export key of the
registration, and both parties the same session key. -/
theorem complete (r : Registered password pkS id oprf_seed idS idU record export_key) (hS : Pair skS pkS)
    {blind r₁ r₂ r₃ r₄ r₅} (e₁ : GenerateKE1 password blind r₁ r₂ = some (ke1, client))
    (e₂ : GenerateKE2 idS skS pkS record id oprf_seed ke1 idU r₃ r₄ r₅ = some (ke2, server)) :
    ∃ ke3 session_key, GenerateKE3 client idU idS ke2 = some (ke3, session_key, export_key) ∧
      ServerFinish server ke3 = some session_key := by
  obtain ⟨rp, -, e, -⟩ := stored h r
  refine GenerateKE3.fromBackup_eq (rp := rp) ?_ ▸ complete_fromBackup h g r hS e e₁ e₂
  simp only [GenerateKE1, AuthClientStart, GenerateKE2, CreateCredentialRequest_eq, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    Prod.exists] at e₁ e₂
  obtain ⟨_, _, ⟨_, _, e₁, rfl, rfl⟩, _, _, ⟨_, -, _, -, _, _, -, rfl, rfl⟩, rfl, rfl⟩ := e₁
  obtain ⟨_, e₂, _, _, -, rfl, rfl⟩ := e₂
  exact (randomize_eq h e₁ (CreateCredentialResponse_eq_some.1 e₂).1).trans e

end

/-! ## Errors -/

/-- The failure after which 4.1.2 has `Store` run again. -/
def Store.Fails [Configuration] (rp : Vector Byte Nx) (draw : RBG Nn) : Prop :=
  ∃ nonce ∈ draw, ∃ seed ∈ Expand rp (nonce ++ ascii "PrivateKey") Nseed, DeriveDiffieHellmanKeyPair seed = none

theorem Store.toCompletion_eq_some [Configuration] {rp pkS idS idU draws i r} :
    toCompletion rp pkS idS idU draws i = some r ↔
      ∃ j ≥ i, r = Store rp pkS idS idU (draws j) ∧ ¬Fails rp (draws j) ∧ ∀ k ∈ Set.Ico i j, Fails rp (draws k) := by
  have fails (k) : Option.map DeriveDiffieHellmanKeyPair
      (draws k >>= fun n => Expand rp (n ++ ascii "PrivateKey") Nseed) = some none ↔ Fails rp (draws k) := by
    simp [Fails, Option.bind_eq_some_iff]
  constructor
  · revert i r
    apply toCompletion.partial_correctness rp pkS idS idU draws
    intro g ih i r e
    dsimp only at e
    split at e
    · obtain ⟨j, a, b, c, d⟩ := ih _ _ e
      exact ⟨j, by omega, b, c, fun k hk => if h : k = i then h ▸ (fails i).1 ‹_› else
        d k ⟨by have := hk.1; omega, hk.2⟩⟩
    · cases e; exact ⟨i, le_rfl, rfl, mt (fails i).2 ‹_›, by simp⟩
  · rintro ⟨j, a, rfl, c, d⟩
    induction a using Nat.decreasingInduction with
    | self => rw [toCompletion]; split; exacts [absurd ((fails _).1 ‹_›) c, rfl]
    | of_succ k hk ih =>
      rw [toCompletion, (fails k).2 (d k ⟨le_rfl, hk⟩)]; exact ih fun l hl => d l ⟨by have := hl.1; omega, hl.2⟩

/-- The primitives take the strings that the protocol gives them. -/
structure Configuration.Total (C : Configuration) : Prop where
  sizes : Noe < 2 ^ 16 ∧ Nm < 2 ^ 16 ∧ C.Group.Ndh < 2 ^ 16 ∧ C.context.length < 2 ^ 16
  extract {ikm} : ikm.length < 2 ^ 32 → (Extract [] ikm).isSome
  expand {prk info L} : prk.length ∈ [Nx, Nh] → info.length < 2 ^ 32 → L ∈ [Nx, Nh, Nseed, Nok, Npk + Nn + Nm] →
    (Expand prk info L).isSome
  mac {key msg} : key.length ∈ [Nx, Nh] → msg.length < 2 ^ 32 → (C.MAC.MAC key msg).isSome
  hash {msg} : msg.length < 2 ^ 32 → (C.Hash.Hash msg).isSome
  stretch {msg} : msg.length = C.OPRF.Nh → ∃ y ∈ Stretch msg, y.length < 2 ^ 16

private theorem some_of {α : Type} {x : Option α} (h : x.isSome) : ∃ a, x = some a := Option.isSome_iff_exists.1 h

section
variable [C : Configuration] (t : C.Total) {pkS : Vector Byte Npk} {idS idU : Option Identity}
include t

theorem Store_eq_none {rp nonce} : Store rp pkS idS idU (some nonce) = none ↔
    ∃ seed ∈ Expand rp (nonce ++ ascii "PrivateKey") Nseed, DeriveDiffieHellmanKeyPair seed = none := by
  have expand (s L) (hs : s.toList.length < 99) (hL : L ∈ [Nh, Nseed]) :=
    some_of (t.expand (prk := rp) (info := nonce ++ ascii s) (L := L) (by simp) (by simp [Nn]; omega) (by grind))
  obtain ⟨⟨m, hm⟩, ⟨a, ha⟩, ⟨e, he⟩, s, hs⟩ := And.intro (some_of (t.expand (prk := rp) (info := ascii "MaskingKey")
    (L := Nh) (by simp) (by decide) (by simp))) <| And.intro (expand "AuthKey" Nh (by decide) (by simp)) <|
    And.intro (expand "ExportKey" Nh (by decide) (by simp)) (expand "PrivateKey" Nseed (by decide) (by simp))
  rcases d : DeriveDiffieHellmanKeyPair s with _ | ⟨k, pkU⟩
  · simp [Store, hm, ha, he, hs, d]
  let c := CreateCleartextCredentials pkS pkU idS idU
  obtain ⟨tag, ht⟩ := some_of (t.mac (key := a) (msg := nonce ++ c.encode) (by simp) (by
    have := C.sizes; have := c.server_identity.2; have := c.client_identity.2
    simp [CleartextCredentials.encode, Rfc9846.Opaque.length_encode, show Rfc9846.width 65535 = 2 by decide, Nn]; omega))
  have : Store rp pkS idS idU _ = some (⟨nonce, tag⟩, pkU, m, e) :=
    Store_eq_some.2 ⟨rfl, hm, s, k, hs, d, by simp [Recover, ha, he, hs, d, c, ht]⟩
  simp [this, hs, d]

/-- The repetition ends with an envelope unless the generator fails. -/
theorem Store.toCompletion_eq_none {rp draws i} (e : toCompletion rp pkS idS idU draws i = some none) :
    ∃ j, draws j = none := by
  obtain ⟨j, -, e, n, -⟩ := toCompletion_eq_some.1 e
  rcases d : draws j with _ | nonce
  exacts [⟨j, d⟩, absurd ⟨nonce, d, (Store_eq_none t).1 (d ▸ e.symm)⟩ n]

private theorem keys {ikm preamble : Bytes} (h : ikm.length < 2 ^ 32 ∧ preamble.length < 2 ^ 32) :
    (DeriveKeys ikm preamble).isSome := by
  have derive (k : Vector Byte Nx) (l c) : ∃ x, Derive_Secret k l c = some x := by
    refine some_of (t.expand (by simp) ?_ (by simp))
    have := l.2; have := c.2
    simp [CustomLabel.encode, Rfc9846.Opaque.length_encode, show Rfc9846.width 255 = 1 by decide, ascii]; omega
  obtain ⟨⟨_, e⟩, _, e'⟩ := And.intro (some_of (t.extract h.1)) (some_of (t.hash h.2))
  choose f hf using derive
  simp [DeriveKeys, e, e', hf]

theorem AuthServerRespond_eq_none {c skS pkU ke1 response nonce seed} :
    AuthServerRespond c skS pkU ke1 response (some nonce) (some seed) = none ↔
      ∀ k B, DeriveDiffieHellmanKeyPair seed = some (k, B) →
        none ∈ [DiffieHellman k ke1.auth_request.client_public_keyshare,
          DiffieHellman skS ke1.auth_request.client_public_keyshare, DiffieHellman k pkU] := by
  have := t.sizes; have := C.sizes; have := c.server_identity.2; have := c.client_identity.2
  rcases d : DeriveDiffieHellmanKeyPair seed with _ | ⟨k, B⟩
  · simp [AuthServerRespond, d]
  obtain ⟨p, hp, lp⟩ : ∃ p, Preamble c.client_identity ke1 c.server_identity response nonce B = some p ∧
      p.length < 2 ^ 31 := ⟨_, Preamble_eq (by omega) .., by
    simp [Rfc9846.Opaque.length_encode, show Rfc9846.width 65535 = 2 by decide, ascii, Nn]; omega⟩
  simp only [AuthServerRespond, d, hp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_imp,
    forall_apply_eq_imp_iff, forall_eq']
  rcases DiffieHellman k ke1.auth_request.client_public_keyshare with _ | a; · simp
  rcases DiffieHellman skS ke1.auth_request.client_public_keyshare with _ | b; · simp
  rcases DiffieHellman k pkU with _ | c; · simp
  obtain ⟨⟨Km2, Km3, _⟩, e₁⟩ := some_of (keys t (ikm := (a ++ b ++ c).toList) (preamble := p) (by simp; omega))
  obtain ⟨_, e₂⟩ := some_of (t.hash (msg := p) (by omega))
  obtain ⟨mac, e₃⟩ := some_of (t.mac (key := Km2) (by simp) (by simp; omega) : (MAC _ (Vector.toList ‹Vector Byte Nh›)).isSome)
  obtain ⟨x, e₄⟩ := some_of (t.hash (msg := p ++ mac) (by simp; omega))
  obtain ⟨_, e₅⟩ := some_of (t.mac (key := Km3) (msg := x) (by simp) (by simp; omega))
  simp only [Option.bind_some, e₁, e₂, e₃, e₄, e₅]; simp

variable [GF.OddPrime OPRF.Order] {Log : OPRF.Element → OPRF.Scalar → Prop} (h : OPRF.toGroup.Lawful Log)
  {id : Bytes} {oprf_seed : Vector Byte Nh}
include h

theorem CreateRegistrationResponse_eq_none {request} (short : id.length < 2 ^ 31) :
    CreateRegistrationResponse request pkS id oprf_seed = none ↔ DeserializeElement request.blinded_message = none ∨
      ∃ seed ∈ Expand oprf_seed (id ++ ascii "OprfKey") Nok, DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair") = none := by
  obtain ⟨s, hs⟩ := some_of
    (t.expand (prk := oprf_seed) (info := id ++ ascii "OprfKey") (L := Nok) (by simp) (by simp [ascii]; omega) (by simp))
  rcases d : DeriveKeyPair s (info "OPAQUE-DeriveKeyPair") with _ | ⟨k, _⟩
  · simp [CreateRegistrationResponse, hs, d]
  rcases e : DeserializeElement request.blinded_message with _ | A
  · simp [CreateRegistrationResponse, hs, d, e]
  obtain ⟨⟨_, n, l⟩, -⟩ := h.deserialize e
  obtain ⟨_, s⟩ := some_of (h.serialize (h.mul k l) (mul_ne_zero (Rfc9497.deriveKeyPair_spec h d).1 n))
  simp [CreateRegistrationResponse, hs, d, e, Rfc9497.OPRF.BlindEvaluate, s]

theorem randomize_eq_none (t' : OPRF.Total) {password blind message} :
    randomize password blind message = none ↔ DeserializeElement message = none := by
  rcases e : DeserializeElement message with _ | B
  · simp [randomize, e]
  obtain ⟨⟨_, n, l⟩, -⟩ := h.deserialize e
  obtain ⟨x, hx⟩ := some_of (h.serialize (h.mul blind.val⁻¹ l) (mul_ne_zero (inv_ne_zero blind.2) n))
  have length {n : ℕ} (hn : n < 2 ^ 16) := Option.ne_none_iff_exists'.1 (mt (Rfc8017.I2OSP_eq_none (xLen := 2)).1 hn.not_ge)
  have := password.2; have := t'.sizes
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (length (n := password.val.length) (by omega)) (length t'.sizes.1)
  obtain ⟨y, hy⟩ := some_of (t'.hashes (x := a.toList ++ password.val ++ (b.toList ++ x) ++ ascii "Finalize") (DST := [])
    (by simp [ascii]; omega) (by simp)).2.2
  obtain ⟨z, hz, lz⟩ := t.stretch (msg := y) (by simp)
  obtain ⟨_, hw⟩ := some_of (t.extract (ikm := y ++ z) (by simp; omega))
  have : Finalize password blind B = some y := by
    simp only [Rfc9497.OPRF.Finalize_eq, Rfc9497.OPRF.output, Rfc9497.framed, ha, hb, hx]; exact hy
  simp [randomize, e, this, Option.mem_def.1 hz, hw]

/-- A registration ends unless `Blind` or the derivation of a key fails, or the key of the server is not valid. -/
theorem exists_registered (t' : OPRF.Total) (short : id.length < 2 ^ 31) {password blind} (hS : valid pkS)
    (first : (Blind password blind).isSome) (key : ∀ seed ∈ Expand oprf_seed (id ++ ascii "OprfKey") Nok,
      (DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair")).isSome) (nonce : Vector Byte Nn)
    (pair : ∀ rp ∈ randomized password id oprf_seed, ∀ seed ∈ Expand rp (nonce ++ ascii "PrivateKey") Nseed,
      (DeriveDiffieHellmanKeyPair seed).isSome) :
    ∃ record export_key, Registered password pkS id oprf_seed idS idU record export_key := by
  obtain ⟨⟨b, A⟩, hA⟩ := some_of first
  obtain ⟨_, n, l⟩ := Rfc9497.OPRF.Blind_log h hA
  obtain ⟨x, s⟩ := some_of (h.serialize l n)
  obtain ⟨A', e, l'⟩ := h.deserialize_serialize l n s
  have e₁ : CreateRegistrationRequest password blind = some (⟨x⟩, b) := by simp [CreateRegistrationRequest, hA, s]
  obtain ⟨response, e₂⟩ := Option.ne_none_iff_exists'.1 <| mt
    (CreateRegistrationResponse_eq_none t h (request := ⟨x⟩) (pkS := pkS) (oprf_seed := oprf_seed) short).1 <| by
      rintro (z | ⟨_, m, z⟩)
      exacts [(nomatch e.symm.trans z), by simpa [z] using key _ m]
  have same := randomize_eq h e₁ e₂
  obtain ⟨rp, e₃⟩ := Option.ne_none_iff_exists'.1 <| mt (randomize_eq_none t h t' (password := password) (blind := b)
    (message := response.evaluated_message)).1 <| by
      simp only [CreateRegistrationResponse, e, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.bind_some, Option.some.injEq, Prod.exists] at e₂
      obtain ⟨_, -, k, _, hk, _, s, rfl⟩ := e₂
      obtain ⟨_, e, -⟩ := h.deserialize_serialize (h.mul k l') (mul_ne_zero (Rfc9497.deriveKeyPair_spec h hk).1 n) s
      simp [e]
  obtain ⟨⟨_, _, _, _⟩, e₄⟩ := Option.ne_none_iff_exists'.1 <|
    mt (Store_eq_none t (pkS := pkS) (idS := idS) (idU := idU) (rp := rp) (nonce := nonce)).1 fun ⟨_, m, z⟩ => by
      simpa [z] using pair rp (same ▸ e₃) _ m
  exact ⟨_, _, blind, some nonce, by
    simp [e₁, e₂, FinalizeRegistrationRequest_eq, server_public_key_eq e₂, hS, guard, e₃, e₄]; exact ⟨rfl, rfl⟩⟩

/-- The server answers an honest `KE1` for any record with a proper public key, be it real or fake, unless a draw or
the derivation of a key fails. -/
theorem GenerateKE2_isSome {Pair : PrivateKey → Vector Byte Npk → Prop} (g : C.Group.Correct Pair)
    (short : id.length < 2 ^ 31) {skS skU record password blind r₁ r₂ ke1 client r₃ r₄ r₅} (hS : Pair skS pkS)
    (hU : Pair skU record.client_public_key) (e : GenerateKE1 password blind r₁ r₂ = some (ke1, client))
    (key : ∀ seed ∈ Expand oprf_seed (id ++ ascii "OprfKey") Nok,
      (DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair")).isSome) (share : (DeriveDiffieHellmanKeyPair r₅).isSome) :
    (GenerateKE2 idS skS pkS record id oprf_seed ke1 idU (some r₃) (some r₄) (some r₅)).isSome := by
  simp only [GenerateKE1, AuthClientStart, CreateCredentialRequest, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, Prod.exists] at e
  obtain ⟨_, _, ⟨_, _, hA, x, s, rfl, rfl⟩, _, _, ⟨_, -, _, -, _, _, d, rfl, rfl⟩, rfl, rfl⟩ := e
  obtain ⟨_, n, l⟩ := Rfc9497.OPRF.Blind_log h hA
  obtain ⟨_, e, -⟩ := h.deserialize_serialize l n s
  obtain ⟨⟨y, pk⟩, e₁⟩ := Option.ne_none_iff_exists'.1 <| mt
    (CreateRegistrationResponse_eq_none t h (request := ⟨x⟩) (pkS := pkS) (oprf_seed := oprf_seed) short).1 <| by
      rintro (z | ⟨_, m, z⟩)
      exacts [(nomatch e.symm.trans z), by simpa [z] using key _ m]
  obtain rfl : pk = pkS := server_public_key_eq e₁
  obtain ⟨pad, p⟩ := some_of (t.expand (prk := record.masking_key) (info := r₃ ++ ascii "CredentialResponsePad")
    (L := Npk + Nn + Nm) (by simp) (by simp [ascii, Nn]) (by simp))
  have e₂ := (CreateCredentialResponse_eq_some (request := ⟨x⟩) (response := ⟨y, r₃, _⟩)).2
    ⟨e₁, rfl, pad, p, rfl⟩
  obtain ⟨⟨k, B⟩, d'⟩ := some_of share
  simp only [GenerateKE2, e₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_iff_ne_none, ne_eq,
    Option.bind_eq_none_iff, reduceCtorEq, imp_false, ← Option.eq_none_iff_forall_ne_some, AuthServerRespond_eq_none t]
  intro z
  obtain ⟨⟨_, e₁, -⟩, ⟨_, e₂, -⟩, _, e₃, -⟩ := And.intro (g.shared (g.derive d') (g.derive d)) <|
    And.intro (g.shared hS (g.derive d)) (g.shared (g.derive d') hU)
  simpa [e₁, e₂, e₃] using z k B d'

end

/-! ## The configurations -/

private theorem total {G : Ciphersuite} {H : Standards.Hash} {K : KeyStretching} {E : Group} {context : Bytes} {sizes}
    (hc : context.length < 2 ^ 16) (stretch : ∀ msg : Bytes, msg.length = G.Nh → ∃ y ∈ K.Stretch msg, y.length < 2 ^ 16)
    (h : G.Ne < 256 ∧ G.Ns < 256 ∧ E.Ndh < 256 ∧ E.Npk < 256 ∧ 32 ≤ H.L ∧ H.B + 2 ^ 33 < H.max := by decide) :
    Configuration.Total ⟨G, HKDF H, HMAC H, hashFunction H, K, E, context, sizes⟩ := by
  have : H.L ≤ 255 := sizes.2.2
  refine ⟨⟨by change G.Ne < _; omega, by change H.L < _; omega, by change E.Ndh < _; omega, hc⟩, fun _ => ?_,
    fun {prk _ L} (a : _ ∈ [H.L, H.L]) _ (b : _ ∈ [H.L, H.L, 32, G.Ns, E.Npk + 32 + H.L]) => ?_,
    fun (a : _ ∈ [H.L, H.L]) _ => ?_, fun _ => ?_, stretch _⟩
  all_goals simp only [Extract, Expand, MAC, Hash, Sec1.hash, List.mem_cons, List.not_mem_nil, List.length_nil,
    Option.isSome_dite, or_false] at *; omega

/-- The output lengths of the two KSFs. -/
theorem Stretch_eq_some {msg : Bytes} (h : msg.length < 2 ^ 32) :
    (∀ T, 4 ≤ T ∧ T < 2 ^ 32 → ∃ y ∈ (Argon2id T).Stretch msg, y.length = T) ∧
      ∃ y ∈ scrypt.Stretch msg, y.length = 32 :=
  ⟨fun _ hT => ⟨_, dif_yes ⟨hT, h⟩ .., Vector.length_toList⟩,
    _, dif_yes ⟨by omega, by decide⟩ .., Vector.length_toList⟩

/-- The recommended configurations meet the hypotheses of the theorems above, and their KSFs give `Nh` bytes. -/
theorem recommended {context : Bytes} (hc : context.length < 2 ^ 16) :
    ∀ C ∈ [ristretto255_SHA512_Argon2id context, P256_SHA256_Argon2id context, P256_SHA256_scrypt context],
      (∃ (_ : GF.OddPrime C.OPRF.Order) (Log : _) (Pair : _), C.OPRF.Lawful Log ∧ C.Group.Correct Pair) ∧
      C.OPRF.Total ∧ C.Total ∧ @SizesFit C ∧ C.Group = primeOrderGroup C.OPRF ∧
      ∀ msg : Bytes, msg.length = C.OPRF.Nh → ∃ y ∈ C.KSF.Stretch msg, y.length = C.Hash.Nh := by
  have argon (T) (hT : T = 32 ∨ T = 64) (msg : Bytes) (e : msg.length = T) :=
    (Stretch_eq_some (msg := msg) (by omega)).1 T (by omega)
  have short {K : KeyStretching} {T} (hT : T < 2 ^ 16) (h : ∀ msg : Bytes, msg.length = T → ∃ y ∈ K.Stretch msg, y.length = T)
    (msg) (e) : ∃ y ∈ K.Stretch msg, y.length < 2 ^ 16 := (h msg e).imp fun _ h => ⟨h.1, by omega⟩
  have scr (msg : Bytes) (e : msg.length = 32) := (Stretch_eq_some (msg := msg) (by omega)).2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  open Rfc9497 in exact
    ⟨⟨⟨inferInstanceAs (GF.OddPrime ristretto255.suite.Order), _, _, ristretto255.lawful,
      primeOrderGroup.correct ristretto255.lawful⟩, ristretto255.total,
      total hc (short (by decide) (argon 64 (.inr rfl))), (by decide : 32 ≤ 255 * 64 ∧ 32 ≤ 255 * 64), rfl,
      argon 64 (.inr rfl)⟩,
    ⟨⟨inferInstanceAs (GF.OddPrime P256.suite.Order), _, _, P256.lawful,
      primeOrderGroup.correct P256.lawful⟩, P256.total,
      total hc (short (by decide) (argon 32 (.inl rfl))), (by decide : 33 ≤ 255 * 32 ∧ 32 ≤ 255 * 32), rfl,
      argon 32 (.inl rfl)⟩,
    ⟨inferInstanceAs (GF.OddPrime P256.suite.Order), _, _, P256.lawful,
      primeOrderGroup.correct P256.lawful⟩, P256.total,
      total hc (short (by decide) scr), (by decide : 33 ≤ 255 * 32 ∧ 32 ≤ 255 * 32), rfl, scr⟩

open Fips180 in
/-- The configuration of C.1.3. -/
abbrev C13 (context : Bytes) : Configuration :=
  ⟨Rfc9497.ristretto255.suite, HKDF SHA512.bytes, HMAC SHA512.bytes, hashFunction SHA512.bytes, identity, Curve25519,
    context, by decide⟩

/-- It meets them too, and its group is as 6.4.1 asks by `Curve25519.correct`. -/
theorem total_C13 {context : Bytes} (hc : context.length < 2 ^ 16) : (C13 context).Total :=
  total hc fun msg (e : _ = 64) => ⟨msg, rfl, by omega⟩

open Kernel Rfc9497.ristretto255 in
/-- With the inputs of the OPRF in C.1.3, the hypotheses of `complete` hold for all keys, identities and draws. -/
theorem runs_C13 {context : Bytes} (hc : context.length < 2 ^ 16) (skS idS idU blind r₁ r₂ r₃ r₄ r₅) :
    let _ := C13 context
    let pkS := Rfc7748.publicKey25519 skS
    ∃ record export_key ke1 client, Registered password pkS credential_identifier oprf_seed idS idU record export_key ∧
      GenerateKE1 password blind (some r₁) (some r₂) = some (ke1, client) ∧ (GenerateKE2 idS skS pkS record
        credential_identifier oprf_seed ke1 idU (some r₃) (some r₄) (some r₅)).isSome := by
  intro C pkS
  have : GF.OddPrime OPRF.Order := inferInstanceAs (GF.OddPrime suite.Order)
  obtain ⟨⟨P, hP, nP⟩, key⟩ := And.intro (Option.map_eq_some_iff.1 example_C13.1) example_C13.2
  have first : (Blind password blind).isSome := by
    change (Rfc9497.OPRF.Blind suite (contextString suite) password blind).isSome
    simp [Rfc9497.OPRF.Blind_eq, Rfc9497.inputElement, hP, Option.filter_some, bne, nP]
  have key : ∀ seed ∈ Expand oprf_seed (credential_identifier ++ ascii "OprfKey") Nok,
      (DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair")).isSome := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at key
    obtain ⟨_, a, _, b, -⟩ := key
    exact fun _ e => Option.some.inj (a.symm.trans e) ▸ Option.isSome_of_eq_some b
  have pair (seed) : (DeriveDiffieHellmanKeyPair seed).isSome :=
    let ⟨_, e, _⟩ := Curve25519.derive_eq seed; Option.isSome_of_eq_some e
  obtain ⟨record, export_key, r⟩ := exists_registered (total_C13 hc) lawful (pkS := pkS) (idS := idS) (idU := idU)
    Rfc9497.ristretto255.total (by decide) rfl first key r₁ fun _ _ _ _ => pair _
  obtain ⟨_, _, -, s⟩ := stored lawful r
  obtain ⟨-, -, _, _, -, d, -⟩ := Store_eq_some.1 s
  obtain ⟨⟨_, _⟩, a⟩ := Option.ne_none_iff_exists'.1 <| mt (CreateCredentialRequest_eq_none lawful (blind := blind)
    (blind' := blind)).1 <| mt (CreateRegistrationRequest_eq_none lawful).1 (Option.isSome_iff_ne_none.1 first)
  obtain ⟨⟨_, _⟩, b⟩ := some_of (pair r₂)
  obtain ⟨⟨_, _⟩, e⟩ := some_of (x := GenerateKE1 password blind (some r₁) (some r₂)) <| by
    simp only [GenerateKE1, AuthClientStart, a, b, Option.bind_eq_bind, Option.bind_some]; rfl
  exact ⟨_, _, _, _, r, e, GenerateKE2_isSome (total_C13 hc) lawful Curve25519.correct (by decide) rfl
    (Curve25519.correct.derive d) e key (pair _)⟩

/-- What HKDF refuses, beyond the first consideration: a key that is shorter than `Nx`, such as `masking_key` if
`Nh < Nx`, and a long output, such as the pad of 6.3.2.2. -/
theorem HKDF.refuses (H : Standards.Hash) {prk info : Bytes} {L} (h : prk.length < H.L ∨ 255 * H.L < L) :
    (HKDF H).Expand prk info L = none := dif_no (by omega) ..

/-! ## HMQV -/

namespace HMQV
variable {G : Rfc9497.Group}

theorem L_spec : 2 ^ (L G - 1) ≤ G.Order ∧ G.Order < 2 ^ L G :=
  ⟨Nat.log2_self_le (NeZero.ne _), Nat.lt_log2_self⟩

theorem IKM_eq [GF.OddPrime G.Order] {Log} (h : G.Lawful Log) {epkU pkU epkS pkS eskU skU eskS skS}
    (hU : Log epkU eskU ∧ Log pkU skU) (hS : Log epkS eskS ∧ Log pkS skS) (u s) :
    clientIKM G u s eskU skU epkS pkS == serverIKM G u s eskS skS epkU pkU :=
  (h.equal (h.mul _ (h.add hS.1 (h.mul s hS.2))) (h.mul _ (h.add hU.1 (h.mul u hU.2)))).2 (mul_comm ..)

/-- As printed, the exponents are below the bit length of `p`. -/
theorem exponents_lt [HashFunction] {epk info x h} (e : u G epk info h = some x ∨ s G epk info h = some x) : x.val < L G := by
  rcases e with e | e <;>
  · simp only [u, s, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e
    exact (Nat.mod_le ..).trans_lt (Fin.isLt _)

end HMQV
end Standards.Rfc9807
