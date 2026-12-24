import Theorems.Rfc9807
import Theorems.Rfc9807Second

/-! The two texts of RFC 9807 agree. The first has `none` for every error, which is `toOption` here. -/
namespace Standards.Rfc9807Second.Agree
open Rfc8017 (I2OSP)
open Rfc8032 (ascii)
open Rfc9497 hiding Context
open Rfc9846 (fixed)
open Except (toOption)
variable {α β : Type} {n : ℕ}

@[simp] private theorem opt_bind (x : Result α) (f : α → Result β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl
@[simp] private theorem opt_map (x : Result α) (f : α → β) : (f <$> x).toOption = x.toOption.map f := by cases x <;> rfl
@[simp] private theorem opt_pure (a : α) : (pure a : Result α).toOption = some a := rfl
@[simp] private theorem opt_ok (a : α) : (.ok a : Result α).toOption = some a := rfl
@[simp] private theorem opt_raise (x : Option α) (e) : (orRaise x e).toOption = x := by cases x <;> rfl
@[simp] private theorem opt_lift (x : Option α) : (liftM x : Result α).toOption = x := opt_raise ..
@[simp] private theorem opt_lift' (x : Option α) : (monadLift x : Result α).toOption = x := opt_raise ..
@[simp] private theorem opt_random (x : RBG n) : (random x).toOption = x := opt_raise ..
@[simp] private theorem opt_provided (a b : Vector Byte n) (e) (x : α) :
    (provided a b e x).toOption = if a = b then some x else none := by unfold provided; split <;> rfl
private theorem opt_eq_some {x : Result α} {a} : x.toOption = some a ↔ x = .ok a := by cases x <;> simp [toOption]

private theorem refuse {p : Prop} [Decidable p] [Decidable ¬p] (f : α → Option β) (x y) :
    (if ¬p then Option.bind failure f else x) = some y ↔ p ∧ x = some y := by split <;> simp_all

/-- Both sides take the same steps in the same order. -/
local macro "same" : tactic => `(tactic| (simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def,
  Option.bind_some, opt_bind, opt_map, opt_raise, opt_lift, opt_pure, opt_random, Option.bind_eq_bind, Option.pure_def] <;> rfl))

/-- Both sides succeed with the same value if the steps of one of them succeed, whatever their order. -/
local macro "reorder" : tactic => `(tactic| (
  refine Option.ext fun _ => ?_
  constructor <;> simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq, Option.pure_def, Prod.mk.injEq, refuse, forall_exists_index, and_imp, Prod.forall] <;> intros <;> subst_vars <;> simp_all))

/-! ## Configurations -/

/-- A private key as a function that refuses. -/
def function {Npk Ndh : ℕ} (k : PrivateKey Npk Ndh) : Vector Byte Npk → Option (Vector Byte Ndh) := toOption ∘ k

/-- Private keys as strings, for a group of the first text, which leaves their type open. -/
structure Encoding (G : Rfc9807.Group) where
  derive : Vector Byte Nseed → Result (Vector Byte G.Nsk × Vector Byte G.Npk)
  DH : Vector Byte G.Nsk → PrivateKey G.Npk G.Ndh
  agree (seed) : (derive seed).toOption.map (Prod.map (function ∘ DH) id) =
    (G.DeriveDiffieHellmanKeyPair seed).map (Prod.map G.DiffieHellman id)

abbrev Encoding.group {G} (E : Encoding G) : Group := ⟨G.Nsk, G.Npk, G.Ndh, E.derive, E.DH, G.valid⟩

abbrev Encoding.second [F : Rfc9807.Configuration] (E : Encoding F.Group) : Configuration :=
  ⟨⟨F.KDF.Nx, F.KDF.Extract, F.KDF.Expand⟩, E.group, F.OPRF, F.MAC.Nm, F.Hash.Nh, F.MAC.MAC, F.Hash.Hash, F.KSF.Stretch,
    F.context⟩

/-- Every configuration with the sizes that the first text asks for is one of the first text. -/
theorem exists_first (C : Configuration) (h : (1 ≤ C.Npk ∧ C.Npk ≤ 2 ^ 16 - 1) ∧ C.Nx < 2 ^ 16 ∧ C.Nh ≤ 255) :
    ∃ (F : Rfc9807.Configuration) (E : Encoding F.Group), E.second = C :=
  ⟨⟨C.OPRF, ⟨_, C.Extract, C.Expand⟩, ⟨_, C.MAC⟩, ⟨_, C.Hash⟩, ⟨C.Stretch⟩,
    ⟨_, C.Nsk, _, _, (C.DeriveDiffieHellmanKeyPair · |>.toOption), (function <| C.DiffieHellman ·), C.valid⟩, C.Context, h⟩,
    ⟨C.DeriveDiffieHellmanKeyPair, C.DiffieHellman, fun _ => rfl⟩, rfl⟩

theorem DiffieHellman {G : Ciphersuite} (scalar : ∀ k, G.DeserializeScalar (G.SerializeScalar k) = some k) (k) :
    function ((primeOrder G G.DeserializeElement).DiffieHellman (G.SerializeScalar k)) =
      (Rfc9807.primeOrderGroup G).DiffieHellman k := by
  ext1 B
  simp only [function, primeOrder, scalar, Function.comp, opt_bind, opt_raise, Option.bind_some]
  refine congrArg (Option.bind _) (funext fun A => ?_)
  by_cases h : k * A == G.Identity <;> simp only [h] <;> first | rfl | exact opt_lift _

theorem primeOrder {G : Ciphersuite} (scalar : ∀ k, G.DeserializeScalar (G.SerializeScalar k) = some k) :
    ∃ E : Encoding (Rfc9807.primeOrderGroup G), E.group = primeOrder G G.DeserializeElement := by
  refine ⟨⟨_, _, fun seed => ?_⟩, rfl⟩
  simp only [opt_bind, opt_raise, opt_lift, opt_pure, Option.map_bind, Function.comp_def, Option.map_some]
  refine .trans (congrArg (Option.bind _) (funext fun ⟨k, A⟩ => ?_)) Option.map_bind.symm
  refine .trans (congrArg (Option.bind _) (funext fun _ => ?_)) Option.map_bind.symm
  exact congrArg (fun f => some (f, _)) (DiffieHellman scalar k)

theorem groups : (∃ E : Encoding Rfc9807.ristretto255, E.group = ristretto255) ∧
    ∃ E : Encoding Rfc9807.P256, E.group = P256 :=
  ⟨primeOrder_eq.1 ▸ primeOrder fun _ => ristretto255.lawful.scalar.2 rfl,
    primeOrder_eq.2 ▸ primeOrder fun _ => P256.lawful.scalar.2 rfl⟩

section
open Rfc7748
attribute [local irreducible] X25519

/-- The first text checks the public key for zero, which it never is. -/
theorem derive25519 (seed) : (Rfc9807Second.curve25519.DeriveDiffieHellmanKeyPair seed).toOption =
    Rfc9807.Curve25519.DeriveDiffieHellmanKeyPair seed := by
  have (k : Vector Byte 32) : sharedSecret25519 k base25519 = some (X25519 k base25519) := by
    have := mt (refusal k base25519 base25519).1 (by decide +kernel)
    simp only [sharedSecret25519] at this ⊢; split <;> simp_all
  exact (congrArg (Option.bind · fun A => some (clamped seed, A)) (this _)).symm

theorem curve25519 : ∀ k ∈ [clamped, id], ∃ E : Encoding Rfc9807.Curve25519, E.group = Rfc9807Second.curve25519 k := by
  have (k : Vector Byte 32) : function (Rfc9807Second.curve25519.DiffieHellman k) = sharedSecret25519 k := funext fun _ => opt_raise ..
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨_, _, fun seed => ?_⟩, rfl⟩, ⟨_, _, fun seed => ?_⟩, rfl⟩ <;> rw [← derive25519]
  · exact congrArg some (Prod.ext (this _) rfl)
  · refine congrArg some (Prod.ext ((this _).trans (funext fun B => ?_)) (congrFun (X25519_clamped seed).symm _))
    change _ = sharedSecret25519 (clamped seed) B
    simp only [id, sharedSecret25519, X25519_clamped]

end

theorem Argon2id (T : ℕ) : Argon2id T = (Rfc9807.Argon2id T).Stretch := by
  ext1 msg
  simp only [Rfc9807Second.Argon2id, Rfc9807.KeyStretching.Stretch]
  split <;> split <;> first | rfl | (simp at *; omega)

theorem scrypt : scrypt = Rfc9807.scrypt.Stretch := by
  ext1 msg
  have : Rfc7914.Parameters 32768 8 1 32 := by decide +kernel
  simp only [Rfc9807Second.scrypt, Rfc9807.KeyStretching.Stretch, this, true_and]

theorem configuration (OPRF H KSF G) (E : Encoding G) (context h) :
    configuration OPRF H KSF E.group context = @Encoding.second
      ⟨OPRF, Rfc9807.HKDF H, Rfc9807.HMAC H, Rfc9807.hashFunction H, ⟨KSF⟩, G, context, h⟩ E := rfl

theorem recommended : List.Forall₂ (fun C F => ∀ context, ∃ E : Encoding (F context).Group, C context = @Encoding.second (F context) E)
    recommended [Rfc9807.ristretto255_SHA512_Argon2id, Rfc9807.P256_SHA256_Argon2id, Rfc9807.P256_SHA256_scrypt] := by
  obtain ⟨⟨E, e⟩, E', e'⟩ := groups
  simp only [Rfc9807Second.recommended, ← e, ← e', Argon2id, scrypt]
  exact .cons (fun _ => ⟨E, rfl⟩) (.cons (fun _ => ⟨E', rfl⟩) (.cons (fun _ => ⟨E', rfl⟩) .nil))

theorem identity : Identity.Stretch = Rfc9807.identity.Stretch := rfl

variable [F : Rfc9807.Configuration] (E : Encoding F.Group)
local notation "C" => Encoding.second E

theorem keysFit : KeysFit C ↔ Rfc9807.SizesFit := .rfl

private theorem keyPair (seed) : (Rfc9807.DeriveDiffieHellmanKeyPair seed = none ∧ ((C).keyPair seed).toOption = none) ∨
    ∃ k k' A, Rfc9807.DeriveDiffieHellmanKeyPair seed = some (k, A) ∧ ((C).keyPair seed).toOption = some (k', A) ∧
      function k' = Rfc9807.DiffieHellman k := by
  have := E.agree seed
  simp only [Configuration.keyPair, opt_map]
  revert this
  cases (E.derive seed).toOption <;> cases Rfc9807.DeriveDiffieHellmanKeyPair seed <;> simp +contextual [Prod.ext_iff]

/-! ## Structures -/

def identities (server client : Option Identity) : Identities := ⟨server.map (·.val), client.map (·.val)⟩

def credentials (x : Rfc9807.CleartextCredentials) : CleartextCredentials C := (x.1, x.2, x.3)
def envelope (x : Rfc9807.Envelope) : Envelope C := (x.1, x.2)
def registrationResponse (x : Rfc9807.RegistrationResponse) : RegistrationResponse C := (x.1, x.2)
def record (x : Rfc9807.RegistrationRecord) : RegistrationRecord C := (x.1, x.2, envelope E x.3)
def credentialResponse (x : Rfc9807.CredentialResponse) : CredentialResponse C := (x.1, x.2, x.3.cast (Nat.add_assoc ..))
def ke1 (x : Rfc9807.KE1) : KE1 C := (x.1.1, x.2.1, x.2.2)
def authResponse (x : Rfc9807.AuthResponse) : AuthResponse C := (x.1, x.2, x.3)
def ke2 (x : Rfc9807.KE2) : KE2 C := (credentialResponse E x.1, authResponse E x.2)

open Function in
theorem bijective : Bijective (credentials E) ∧ Bijective (envelope E) ∧ Bijective (registrationResponse E) ∧
    Bijective (record E) ∧ Bijective (credentialResponse E) ∧ Bijective (ke1 E) ∧ Bijective (authResponse E) ∧
    Bijective (ke2 E) := by
  have cast := (Nat.add_assoc (C).Npk Nn (C).Nm).symm
  simp only [bijective_iff_has_inverse]
  exact ⟨⟨fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩, ⟨fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩, ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.cast cast⟩, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun x => ⟨⟨x.1⟩, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩, ⟨fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩,
    fun x => ⟨⟨x.1.1, x.1.2.1, x.1.2.2.cast cast⟩, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩

attribute [local simp] credentials envelope registrationResponse record credentialResponse ke1 authResponse ke2 function
  Wire.encode Rfc9807.Envelope.encode Rfc9807.RegistrationRequest.encode Rfc9807.RegistrationResponse.encode
  Rfc9807.RegistrationRecord.encode Rfc9807.CredentialRequest.encode Rfc9807.CredentialResponse.encode
  Rfc9807.AuthRequest.encode Rfc9807.KE1.encode Rfc9807.AuthResponse.encode Rfc9807.KE2.encode Rfc9807.KE3.encode
attribute [-simp] Vector.append_assoc

theorem encode : (∀ x, (credentials E x).encode = x.encode) ∧
    (∀ x, (encode (registrationResponse E x)).toList = x.encode) ∧ (∀ x, (encode (record E x)).toList = x.encode) ∧
    (∀ x, (encode (ke1 E x)).toList = x.encode) ∧ ∀ x, (encode (ke2 E x)).toList = x.encode :=
  ⟨fun _ => rfl, by simp; exact fun _ => rfl⟩

omit F in
private theorem fixed_eq_some {X r : Bytes} {a : Vector Byte n} : fixed n X = some (a, r) ↔ X = a.toList ++ r := by
  unfold fixed; split
  · simp only [Option.some.injEq, Prod.mk.injEq, ← Vector.toList_inj, toList_first]
    exact ⟨by rintro ⟨e, rfl⟩; rw [← e, List.take_append_drop], by rintro rfl; simp⟩
  · exact iff_of_false nofun (by rintro rfl; simp_all)

theorem receive (m : Bytes) :
    (∀ x, Rfc9846.decode Rfc9807.RegistrationRequest.read m = some x ↔ receive (RegistrationRequest C) m = .ok x.1) ∧
    (∀ x, Rfc9846.decode Rfc9807.RegistrationResponse.read m = some x ↔ receive _ m = .ok (registrationResponse E x)) ∧
    (∀ x, Rfc9846.decode Rfc9807.RegistrationRecord.read m = some x ↔ receive _ m = .ok (record E x)) ∧
    (∀ x, Rfc9846.decode Rfc9807.KE1.read m = some x ↔ receive _ m = .ok (ke1 E x)) ∧
    (∀ x, Rfc9846.decode Rfc9807.KE2.read m = some x ↔ receive _ m = .ok (ke2 E x)) ∧
    ∀ x, Rfc9846.decode Rfc9807.KE3.read m = some x ↔ receive (KE3 C) m = .ok x.1 := by
  simp only [receive_eq_ok, Rfc9846.decode, Rfc9807.RegistrationRequest.read, Rfc9807.RegistrationResponse.read,
    Rfc9807.RegistrationRecord.read, Rfc9807.Envelope.read, Rfc9807.KE1.read, Rfc9807.CredentialRequest.read,
    Rfc9807.AuthRequest.read, Rfc9807.KE2.read, Rfc9807.CredentialResponse.read, Rfc9807.AuthResponse.read,
    Rfc9807.KE3.read, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff, Prod.exists, fixed_eq_some,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> constructor <;> intro h
  all_goals first | (subst h; simp; done) | aesop

/-! ## Credentials, envelopes and registration -/

variable (s u : Option Identity)

theorem CreateCleartextCredentials (S U) : CreateCleartextCredentials C S U (identities s u) =
    .ok (credentials E (Rfc9807.CreateCleartextCredentials S U s u)) :=
  (CreateCleartextCredentials_eq_ok _).2 (by cases s <;> cases u <;> exact ⟨rfl, rfl, rfl⟩)

/-- The second text refuses all other identities. -/
theorem exists_identities {S U ids c} (e : Rfc9807Second.CreateCleartextCredentials C S U ids = .ok c) :
    ∃ s u, ids = identities s u := by
  obtain ⟨-, a, b⟩ := (CreateCleartextCredentials_eq_ok _).1 e
  refine ⟨ids.server.map fun _ => c.2.1, ids.client.map fun _ => c.2.2, ?_⟩
  obtain ⟨_ | _, _ | _⟩ := ids <;> simp_all [identities]

omit F in
private theorem explicit (x : Identity) : ∃ a, I2OSP x.val.length 2 = some a ∧ a.toList ++ x.val = x.encode := by
  simpa [prefixed] using congrArg toOption (prefixed_identity x)

theorem Store (x S nonce) : (random nonce >>= Store C x S (identities s u)).toOption =
    (Rfc9807.Store x S s u nonce).map fun (e, U, key, export_key) => ((U, key, envelope E e), export_key) := by
  rcases nonce with _ | nonce; · rfl
  simp only [Rfc9807Second.Store, contents, Rfc9807.Store, opt_bind, opt_random, opt_lift, opt_pure, Option.bind_some,
    CreateCleartextCredentials, opt_ok, masking_key, auth_key, export_key, seed, Option.bind_eq_bind]
  cases Rfc9807.Expand x.toList _ Nseed with
  | none => simp
  | some seed =>
    rcases keyPair E seed with ⟨a, b⟩ | ⟨k, k', U, a, b, -⟩ <;> simp only [Option.bind_some, a, b]; · simp
    obtain ⟨_, e₁, e₂⟩ := explicit (Rfc9807.CreateCleartextCredentials S U s u).2
    obtain ⟨_, e₃, e₄⟩ := explicit (Rfc9807.CreateCleartextCredentials S U s u).3
    simp only [e₁, e₃, Option.bind_some, List.append_assoc, ← e₂, ← e₄, CleartextCredentials.encode, credentials,
      show (Rfc9807.CreateCleartextCredentials S U s u).1 = S from rfl]
    clear e₁ e₂ e₃ e₄
    reorder

/-- The repetitions agree if the derivation of a key raises no other error. -/
theorem again (h : ∀ seed e, E.derive seed = .error e → e = .DeriveKeyPairError) (x S draws i) :
    (again (Rfc9807Second.Store C x S (identities s u)) draws i).map toOption =
      (Rfc9807.Store.toCompletion x S s u draws i).map
        (Option.map fun (e, U, key, export_key) => ((U, key, envelope E e), export_key)) := by
  have fails (d : RBG Nn) : random d >>= Rfc9807Second.Store C x S (identities s u) = .error .DeriveKeyPairError ↔
      Rfc9807.Store.Fails x d := by
    rcases d with _ | n; · exact iff_of_false nofun (by simp [Rfc9807.Store.Fails])
    have lift {α β : Type} (y : Option α) (f : α → Result β) : (liftM y >>= f : Result β) = .error .DeriveKeyPairError ↔
        ∃ a ∈ y, f a = .error .DeriveKeyPairError := by
      cases y; exacts [iff_of_false nofun nofun, by simp]
    change Rfc9807Second.Store C x S _ n = _ ↔ _
    simp only [Rfc9807Second.Store, contents, CreateCleartextCredentials, bind_assoc, lift, Rfc9807.Store.Fails,
      Option.mem_def, Option.some.injEq, exists_eq_left']
    refine exists_congr fun seed => and_congr_right fun _ => ?_
    have := E.agree seed
    change (_ <$> E.derive seed) >>= _ = _ ↔ _
    rcases d : E.derive seed with e | k <;> rw [d] at this
    · cases h _ _ d; exact iff_of_true rfl (by simpa [toOption] using this.symm)
    · refine iff_of_false (fun e => ?_) fun e => by simp [e] at this
      obtain ⟨_, -, e⟩ := (lift ..).1 e
      obtain ⟨_, -, e⟩ := (lift ..).1 e
      obtain ⟨_, -, e⟩ := (lift ..).1 e
      obtain ⟨_, -, ⟨⟩⟩ := (lift ..).1 e
  ext r
  simp only [Option.map_eq_some_iff, again_eq_some, Rfc9807.Store.toCompletion_eq_some, fails]
  constructor <;> rintro ⟨_, ⟨j, a, rfl, b, c⟩, rfl⟩
  · exact ⟨_, ⟨j, a, rfl, mt (fails _).2 b, c⟩, (Store ..).symm⟩
  · exact ⟨_, ⟨j, a, rfl, mt (fails _).1 b, c⟩, Store ..⟩

omit F in
/-- The groups of the text are of this kind. -/
theorem derive_error : ∀ G ∈ [ristretto255, P256, Rfc9807Second.curve25519], ∀ seed e,
    G.DeriveDiffieHellmanKeyPair seed = .error e → e = .DeriveKeyPairError := by
  have prime {G : Ciphersuite} [GF.OddPrime G.Order] {Log} (h : G.toGroup.Lawful Log) (Decode seed e) :
      (Rfc9807Second.primeOrder G Decode).DeriveDiffieHellmanKeyPair seed = .error e → e = .DeriveKeyPairError := by
    simp only [Rfc9807Second.primeOrder]
    rcases d : DeriveKeyPair G _ seed _ with _ | ⟨k, A⟩; · rintro ⟨⟩; rfl
    obtain ⟨n, l⟩ := deriveKeyPair_spec h d
    obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 (h.serialize l n)
    simp only [orRaise, Option.elim, bind, Except.bind, s]; nofun
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨prime ristretto255.lawful _, prime P256.lawful _, nofun⟩

/-- The outputs of `Recover` in both texts. -/
@[simp] def recovered (c : Contents C) := (function c.client.1, c.cleartext_credentials, c.export_key)
@[simp] def recovered' (c : Rfc9807.PrivateKey × Rfc9807.CleartextCredentials × Vector Byte Rfc9807.Nh) :=
  (Rfc9807.DiffieHellman c.1, credentials E c.2.1, c.2.2)

theorem Recover (x S e) : (Recover C x S (identities s u) (envelope E e)).toOption.map (recovered E) =
    (Rfc9807.Recover x S e s u).map (recovered' E) := by
  simp only [Rfc9807Second.Recover, contents, Rfc9807.Recover, opt_bind, opt_lift, opt_pure, Option.bind_some, envelope,
    CreateCleartextCredentials, opt_ok, auth_key, export_key, seed, Option.bind_eq_bind, opt_provided]
  cases Rfc9807.Expand x.toList _ Nseed with
  | none => simp
  | some seed =>
    rcases keyPair E seed with ⟨a, b⟩ | ⟨k, k', U, a, b, c⟩ <;> simp only [Option.bind_some, a, b]; · simp
    simp only [(encode E).1]
    reorder

theorem CreateRegistrationRequest (password blind) : (blinded C password blind).toOption.map (⟨·⟩, blind) =
    Rfc9807.CreateRegistrationRequest password blind := by
  simp only [blinded, Rfc9807.CreateRegistrationRequest, OPRF.Blind, opt_bind, opt_raise, opt_lift, Option.bind_eq_bind]
  change Option.map _ (Option.bind (Option.bind ?x _) _) = Option.bind (Option.bind ?x _) _
  rcases ?x with _ | P; · rfl
  simp only [Option.bind_some]; split; · rfl
  same

theorem CreateRegistrationResponse (request S id oprf_seed) :
    (oprf_key C oprf_seed id >>= (CreateRegistrationResponse C · S request.1)).toOption =
      (Rfc9807.CreateRegistrationResponse request S id oprf_seed).map (registrationResponse E) := by
  unfold oprf_key Rfc9807Second.CreateRegistrationResponse evaluated Rfc9807.CreateRegistrationResponse; same

theorem randomized_password (password blind y) :
    (randomized_password C password blind y).toOption = Rfc9807.randomize password blind y := by
  unfold Rfc9807Second.randomized_password harden Rfc9807.randomize; same

theorem validate (x) : ((C).validate x).toOption = guard (Rfc9807.valid x) := by
  change toOption (ite (Rfc9807.valid x) _ _) = _; cases Rfc9807.valid x <;> rfl

theorem FinalizeRegistrationRequest (password blind response nonce) :
    ((C).validate response.2 >>= fun _ =>
      FinalizeRegistrationRequest C password blind (identities s u) nonce (registrationResponse E response)).toOption =
    (Rfc9807.FinalizeRegistrationRequest password blind response s u nonce).map (Prod.map (record E) id) := by
  rw [opt_bind, validate, registrationResponse, Rfc9807Second.FinalizeRegistrationRequest, opt_bind, randomized_password]
  simp only [Rfc9807.FinalizeRegistrationRequest_eq, Option.map_bind, Option.bind_eq_bind, Function.comp_def]
  iterate 2 refine congrArg (Option.bind _) (funext fun _ => ?_)
  rw [Store]; same

theorem acceptRecord (r) : ((C).validate r.1 >>= fun _ => pure (record E r)).toOption =
    (Rfc9807.acceptRecord r).map (record E) := by
  rw [opt_bind, validate, Rfc9807.acceptRecord]; same

/-! ## Credential retrieval -/

theorem CreateCredentialRequest (password blind) : (blinded C password blind).toOption.map (⟨·⟩, blind) =
    Rfc9807.CreateCredentialRequest password blind := by
  have := congrArg (Option.map (Prod.map (⟨·.1⟩ : _ → Rfc9807.CredentialRequest) id)) (CreateRegistrationRequest E password blind)
  simpa [Rfc9807.CreateRegistrationRequest, Rfc9807.CreateCredentialRequest, Option.map_bind, Function.comp_def] using this

private theorem mask (key nonce x) : (mask C key nonce x).toOption =
    (Rfc9807.Expand key.toList (nonce.toList ++ ascii "CredentialResponsePad") (Rfc9807.Npk + Nn + Rfc9807.Nm)).map
      fun pad => (pad ^^^ x.cast (Nat.add_assoc ..).symm).cast (Nat.add_assoc ..) := by
  have {L L'} (h : L = L') (k i) (x : Vector Byte L') : (Rfc9807.Expand k i L').map (· ^^^ x) =
      (Rfc9807.Expand k i L).map fun pad => (pad ^^^ x.cast h.symm).cast h := by subst h; rfl
  simpa [Rfc9807Second.mask] using this ..

theorem CreateCredentialResponse (request S r id oprf_seed nonce) :
    (do CreateCredentialResponse C (← oprf_key C oprf_seed id) S request.1 (← random nonce) (record E r)).toOption =
      (Rfc9807.CreateCredentialResponse request S r id oprf_seed nonce).map (credentialResponse E) := by
  rcases nonce with _ | nonce <;> simp only [oprf_key, Rfc9807Second.CreateCredentialResponse, evaluated,
    Rfc9807.CreateCredentialResponse, opt_bind, opt_random, Option.bind_some]; · simp
  rw [mask]; same

theorem fake (U key) : (fake C U <$> random key).toOption = (Rfc9807.fakeRecord U key).map (record E) := by
  rcases key with _ | key; · rfl
  refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) <;> ext1 <;> simp [Rfc9807Second.fake, decode]

theorem unmask (source response) :
    (RecoverCredentials C source (identities s u) (credentialResponse E response)).toOption.map (recovered E) =
      ((source response.1).toOption.bind (Rfc9807.RecoverCredentials.fromBackup · response s u)).map (recovered' E) := by
  have (y : Vector Byte (Rfc9807.Npk + Nn + Rfc9807.Nm)) : (decode (y.cast (Nat.add_assoc ..)) : (C).PublicKey × Envelope C) =
      (first _ y.toList, envelope E ⟨first _ (y.toList.drop Rfc9807.Npk), first _ (y.toList.drop (Rfc9807.Npk + Nn))⟩) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext1 <;> simp [decode, first, Nat.add_assoc]
  simp only [RecoverCredentials, Rfc9807.RecoverCredentials.fromBackup, opt_bind, Option.map_bind, Function.comp_def, Option.bind_eq_bind, opt_lift]
  iterate 2 refine congrArg (Option.bind _) (funext fun _ => ?_)
  rw [mask, Option.bind_map]
  refine congrArg (Option.bind _) (funext fun _ => ?_)
  rw [Function.comp, this]; exact Recover ..

theorem RecoverCredentials (password blind response) :
    (RecoverCredentials C (Rfc9807Second.randomized_password C password blind) (identities s u)
      (credentialResponse E response)).toOption.map (recovered E) =
    (Rfc9807.RecoverCredentials password blind response s u).map (recovered' E) := by
  rw [unmask, randomized_password, Rfc9807.RecoverCredentials_eq]; rfl

/-! ## The key exchange -/

theorem Expand_Label (Secret) (Label : String) (h) (Context : Rfc9846.Opaque 0 255) (Length h') :
    (Expand_Label C Secret Label Context Length).toOption =
      Rfc9807.Expand_Label Secret (Rfc9807.label Label h) Context Length h' := by
  have : (ascii "OPAQUE-").length = 7 := by decide
  have a : 8 ≤ (ascii "OPAQUE-" ++ ascii Label).length ∧ (ascii "OPAQUE-" ++ ascii Label).length ≤ 255 := by
    rw [List.length_append]; omega
  have b : ¬Length ≥ 256 ^ 2 := by omega
  simp only [Rfc9807Second.Expand_Label, CustomLabel, within, I2OSP, a, b, Context.2, opt_bind, opt_lift]
  rfl

omit F in
/-- The second text refuses all other arguments. -/
theorem CustomLabel_eq_ok {Label Context Length x} (e : CustomLabel Label Context Length = .ok x) :
    (1 ≤ (ascii Label).length ∧ (ascii Label).length ≤ 248) ∧ Context.length ≤ 255 ∧ Length < 2 ^ 16 := by
  have : (ascii "OPAQUE-").length = 7 := by decide
  simp only [← opt_eq_some, CustomLabel, within, I2OSP, opt_bind, opt_raise, Option.bind_eq_some_iff] at e
  obtain ⟨_, a, ⟨_, b⟩, b', ⟨_, c⟩, c', -⟩ := e
  split at a; · cases a
  split at b'; split at c'
  · rename_i b c; rw [List.length_append] at b; omega
  all_goals cases ‹toOption (.error _) = _›

theorem Derive_Secret (Secret) (Label : String) (h) (x : Rfc9846.Opaque 0 255) :
    (Derive_Secret C Secret Label x).toOption = Rfc9807.Derive_Secret Secret (Rfc9807.label Label h) x :=
  Expand_Label ..

theorem Preamble (u s : Identity) (x response nonce keyshare) :
    (Preamble C u s (ke1 E x) (credentialResponse E response, nonce, keyshare)).toOption =
      Rfc9807.Preamble u x s response nonce keyshare := by
  simp [Rfc9807Second.Preamble, transcript, prefixed, Rfc9807.Preamble]
  same

theorem DeriveKeys (ikm preamble) :
    (do return (← Km2 C ikm preamble, ← Km3 C ikm preamble, ← session_key C ikm preamble) : Result _).toOption =
      Rfc9807.DeriveKeys ikm preamble := by
  simp only [Rfc9807.DeriveKeys, ← Derive_Secret E, Km2, Km3, session_key, handshake_secret, secret, opt_bind, opt_lift, opt_pure,
    Option.bind_eq_bind, Rfc9807.empty]
  reorder

private theorem session (ikm x response nonce keyshare c) :
    (session C ikm (ke1 E x) (credentialResponse E response, nonce, keyshare) (credentials E c)).toOption = (do
      let preamble ← Rfc9807.Preamble c.3 x c.2 response nonce keyshare
      let (Km2, Km3, session_key) ← Rfc9807.DeriveKeys ikm preamble
      let server_mac ← Rfc9807.MAC Km2 (← Rfc9807.Hash preamble)
      return ⟨server_mac, ← Rfc9807.MAC Km3 (← Rfc9807.Hash (preamble ++ server_mac)), session_key⟩) := by
  simp only [Rfc9807Second.session, credentials, Preamble, ← DeriveKeys E, server_mac, client_mac, opt_bind, opt_lift,
    opt_pure, Option.bind_eq_bind]
  reorder

theorem AuthClientStart (request nonce seed) :
    (AuthClientStart C request.1 nonce seed).toOption.map (fun (k, x) => (x, function k, x)) =
      (Rfc9807.AuthClientStart request nonce seed).map fun (x, state) =>
        (ke1 E x, Rfc9807.DiffieHellman state.1, ke1 E state.2) := by
  rcases nonce with _ | nonce; · rfl
  rcases seed with _ | seed; · rfl
  rcases keyPair E seed with ⟨a, b⟩ | ⟨k, k', U, a, b, c⟩ <;>
    simp [Rfc9807Second.AuthClientStart, Rfc9807.AuthClientStart, a, b, -function]
  exact c

theorem AuthClientFinalize {secret key} (state : Rfc9807.ClientAkeState) (c key' y)
    (h : function secret = Rfc9807.DiffieHellman state.1) (h' : function key = Rfc9807.DiffieHellman key') :
    (AuthClientFinalize C secret (ke1 E state.2) (credentials E c) key (ke2 E y)).toOption =
      (Rfc9807.AuthClientFinalize state c key' y).map (Prod.map (·.1) id) := by
  simp only [Rfc9807Second.AuthClientFinalize, Rfc9807.AuthClientFinalize, ke2, authResponse, ikm_threeDH, session, ← h,
    ← h', opt_bind, opt_pure, opt_provided, Option.bind_eq_bind, Vector.toList_append]
  reorder

private theorem swap (x a : (C).PrivateKey) (Y B) : ikm C (threeDH.map Prod.swap) (Kind.choose x a) (Kind.choose Y B) =
    (do let dh1 ← x Y; let dh2 ← a Y; let dh3 ← x B; return dh1.toList ++ dh2 ++ dh3) := by
  simp [ikm, threeDH, Kind.choose]

@[simp] def state (s : Session C) : Rfc9807.ServerAkeState := ⟨s.client_mac, s.session_key⟩

theorem AuthServerRespond {key} (c key' U x response nonce seed) (h : function key = Rfc9807.DiffieHellman key') :
    (AuthServerRespond C (credentials E c) key U (ke1 E x) (credentialResponse E response) nonce seed).toOption.map
      (Prod.map id (state E)) =
    (Rfc9807.AuthServerRespond c key' U x response nonce seed).map (Prod.map (authResponse E) id) := by
  rcases nonce with _ | nonce; · rfl
  rcases seed with _ | seed; · rfl
  rcases keyPair E seed with ⟨a, b⟩ | ⟨k, k', Y, a, b, c⟩ <;>
    simp only [Rfc9807Second.AuthServerRespond, Rfc9807.AuthServerRespond, a, b, swap, session, opt_bind, opt_pure,
      opt_random, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none, Vector.toList_append]
  simp only [← h, ← c]
  reorder

theorem AuthServerFinalize (s x) :
    (AuthServerFinalize C s x.1).toOption = Rfc9807.AuthServerFinalize (state E s) x := by
  by_cases h : x.1 = s.client_mac <;> simp [Rfc9807Second.AuthServerFinalize, Rfc9807.AuthServerFinalize, h]

/-! ## The two parties -/

private theorem finish {secret} (state : Rfc9807.ClientAkeState) (h : function secret = Rfc9807.DiffieHellman state.1)
    (source y) : (GenerateKE3 C source secret (ke1 E state.2) (identities s u) (ke2 E y)).toOption = (do
      let (key, c, export_key) ← (source y.1.1).toOption.bind (Rfc9807.RecoverCredentials.fromBackup · y.1 s u)
      let (ke3, session_key) ← Rfc9807.AuthClientFinalize state c key y
      return (ke3.1, session_key, export_key)) := by
  have := unmask E s u source y.1
  simp only [GenerateKE3, opt_bind, opt_pure, show (ke2 E y).1 = credentialResponse E y.1 from rfl]
  revert this
  rcases (Rfc9807Second.RecoverCredentials ..).toOption with _ | c <;>
    rcases Option.bind _ _ with _ | ⟨key, c', export_key⟩ <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, false_imp_iff, recovered, recovered', Option.some.injEq,
      Prod.mk.injEq, and_imp]
  · exact fun _ => rfl
  · intro a b d
    simp [b, d, AuthClientFinalize E state c' key y h a, Option.bind_map, -credentials, -ke1, -ke2]

theorem GenerateKE3 {secret} (state : Rfc9807.ClientState) (y)
    (h : function secret = Rfc9807.DiffieHellman state.3.1) :
    (GenerateKE3 C (Rfc9807Second.randomized_password C state.1 state.2) secret (ke1 E state.3.2) (identities s u)
      (ke2 E y)).toOption = (Rfc9807.GenerateKE3 state u s y).map (Prod.map (·.1) id) := by
  rw [finish E s u _ h, randomized_password, Rfc9807.GenerateKE3, Rfc9807.RecoverCredentials_eq]; same

theorem fromBackup {secret} (state : Rfc9807.ClientState) (x y)
    (h : function secret = Rfc9807.DiffieHellman state.3.1) :
    (Rfc9807Second.GenerateKE3 C (fun _ => .ok x) secret (ke1 E state.3.2) (identities s u) (ke2 E y)).toOption =
      (Rfc9807.GenerateKE3.fromBackup state x u s y).map (Prod.map (·.1) id) := by
  simp [finish E s u _ h, Rfc9807.GenerateKE3.fromBackup, Option.map_bind, -ke1, -ke2]

/-- The function that the second text returns is `GenerateKE3` on the state that the first returns. -/
theorem GenerateKE1 (password backup blind nonce seed) :
    (GenerateKE1 C password backup blind nonce seed).toOption.map
      (Prod.map id fun next y => (next (identities s u) (ke2 E y)).toOption) =
    (Rfc9807.GenerateKE1 password blind nonce seed).map (Prod.map (ke1 E) fun state y =>
      (backup.elim (Rfc9807.GenerateKE3 state u s y) (Rfc9807.GenerateKE3.fromBackup state · u s y)).map
        (Prod.map (·.1) id)) := by
  simp only [Rfc9807Second.GenerateKE1, Rfc9807.GenerateKE1, ← CreateCredentialRequest E, opt_bind, opt_pure]
  rcases (blinded ..).toOption with _ | request; · rfl
  have := AuthClientStart E ⟨request⟩ nonce seed
  simp only [Option.bind_some, Option.map_some, Option.bind_eq_bind]
  revert this
  rcases (Rfc9807Second.AuthClientStart ..).toOption with _ | ⟨k, x⟩ <;>
    rcases Rfc9807.AuthClientStart .. with _ | ⟨x', state⟩ <;> simp [-ke1, -ke2, -function]
  rintro rfl h e
  refine ⟨rfl, funext fun y => ?_⟩
  rw [e]; cases backup
  exacts [GenerateKE3 E s u ⟨password, blind, state⟩ y h, fromBackup E s u ⟨password, blind, state⟩ _ y h]

theorem GenerateKE2 {key} (key' S r id oprf_seed x d₁ d₂ d₃) (h : function key = Rfc9807.DiffieHellman key') :
    (oprf_key C oprf_seed id >>= (GenerateKE2 C (identities s u) (key, S) (record E r) · (ke1 E x) d₁ d₂ d₃)).toOption.map
      (Prod.map _root_.id fun finish (z : Rfc9807.KE3) => (finish z.1).toOption) =
    (Rfc9807.GenerateKE2 s key' S r id oprf_seed x u d₁ d₂ d₃).map (Prod.map (ke2 E) Rfc9807.ServerFinish) := by
  have := CreateCredentialResponse E x.1 S r id oprf_seed d₁
  simp only [Rfc9807Second.GenerateKE2, Rfc9807.GenerateKE2, CreateCleartextCredentials, opt_bind, opt_pure, opt_ok,
    Option.bind_some, ← Option.bind_assoc, Option.bind_eq_bind] at this ⊢
  erw [this]
  rcases Rfc9807.CreateCredentialResponse .. with _ | response; · rfl
  have := AuthServerRespond E (Rfc9807.CreateCleartextCredentials S r.1 s u) key' r.1 x response d₂ d₃ h
  simp only [Option.bind_some, Option.map_some, show (record E r).1 = r.1 from rfl]
  revert this
  rcases (Rfc9807Second.AuthServerRespond ..).toOption with _ | ⟨a, t⟩ <;>
    rcases Rfc9807.AuthServerRespond .. with _ | ⟨a', t'⟩ <;> simp [-authResponse, -credentialResponse]
  rintro rfl rfl
  exact ⟨rfl, funext (AuthServerFinalize E t)⟩

/-! ## The parties on the wire -/

omit F in
private theorem of_iff {x : Result β} {y : Option α} {f : α → β} (hf : f.Surjective) (h : ∀ a, y = some a ↔ x = .ok (f a)) :
    x.toOption = y.map f := by
  rcases x with _ | b
  · rcases y with _ | a; · rfl
    cases (h a).1 rfl
  · obtain ⟨a, rfl⟩ := hf b; rw [(h a).2 rfl]; rfl

theorem Client.register (password blind nonce) :
    (Client.register C password (identities s u) blind nonce).toOption.map (Prod.map id (toOption ∘ ·)) =
    (Rfc9807.CreateRegistrationRequest password blind).map fun (request, blind) => (request.encode.toList, fun m => do
      let response ← Rfc9846.decode Rfc9807.RegistrationResponse.read m
      let (record, export_key) ← Rfc9807.FinalizeRegistrationRequest password blind response s u nonce
      return (record.encode.toList, export_key)) := by
  simp only [Rfc9807Second.Client.register, ← CreateRegistrationRequest E, opt_bind, opt_pure]
  rcases (blinded ..).toOption with _ | request; · rfl
  refine congrArg some (Prod.ext rfl (funext fun m => (opt_bind ..).trans ?_))
  rw [of_iff (bijective E).2.2.1.2 (receive E m).2.1, Option.bind_map]
  refine congrArg (Option.bind _) (funext fun response => ?_)
  have := congrArg (Option.map (Prod.map (fun r => (Wire.encode r).toList) id))
    (FinalizeRegistrationRequest E s u password blind response nonce)
  simpa [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Prod.map] using this

theorem Server.register (S id oprf_seed m) :
    (Server.register C S id oprf_seed m).toOption.map (Prod.map _root_.id (toOption ∘ ·)) = (do
      let request ← Rfc9846.decode Rfc9807.RegistrationRequest.read m
      let response ← Rfc9807.CreateRegistrationResponse request S id oprf_seed
      return (response.encode.toList, fun m => do
        record E <$> Rfc9807.acceptRecord (← Rfc9846.decode Rfc9807.RegistrationRecord.read m))) := by
  simp only [Rfc9807Second.Server.register, opt_bind, opt_pure]
  rw [of_iff (fun x => ⟨⟨x⟩, rfl⟩) (receive E m).1]
  rcases Rfc9846.decode _ m with _ | request; · simp
  have := CreateRegistrationResponse E request S id oprf_seed
  simp only [opt_bind, Option.map_some, Option.bind_some, ← Option.bind_assoc, Option.bind_eq_bind] at this ⊢
  rw [this]
  rcases Rfc9807.CreateRegistrationResponse .. with _ | response; · rfl
  refine congrArg some (Prod.ext rfl (funext fun m => (opt_bind ..).trans ?_))
  rw [of_iff (bijective E).2.2.2.1.2 (receive E m).2.2.1, Option.bind_map]
  exact congrArg (Option.bind _) (funext (acceptRecord E))

theorem Client.login (password blind nonce seed) :
    (Client.login C password (identities s u) blind nonce seed).toOption.map (Prod.map id (toOption ∘ ·)) =
    (Rfc9807.GenerateKE1 password blind nonce seed).map fun (x, state) => (x.encode.toList, fun m => do
      let (ke3, keys) ← Rfc9807.GenerateKE3 state u s (← Rfc9846.decode Rfc9807.KE2.read m)
      return (ke3.encode.toList, keys)) := by
  have := GenerateKE1 E s u password none blind nonce seed
  simp only [Rfc9807Second.Client.login, opt_bind, opt_pure]
  revert this
  rcases (Rfc9807Second.GenerateKE1 ..).toOption with _ | ⟨x, next⟩ <;>
    rcases Rfc9807.GenerateKE1 .. with _ | ⟨x', state⟩ <;> simp [-ke1, -ke2, funext_iff]
  rintro rfl h
  refine ⟨by simp, fun m => ?_⟩
  rw [of_iff (bijective E).2.2.2.2.2.2.2.2 (receive E m).2.2.2.2.1, Option.bind_map]
  simp only [Function.comp_def, h]; same

theorem Server.login {key} (key' S r id oprf_seed d₁ d₂ d₃ m) (h : function key = Rfc9807.DiffieHellman key') :
    (Server.login C (identities s u) (key, S) (record E r) id oprf_seed d₁ d₂ d₃ m).toOption.map
      (Prod.map _root_.id (toOption ∘ ·)) = (do
      let (y, state) ← Rfc9807.GenerateKE2 s key' S r id oprf_seed (← Rfc9846.decode Rfc9807.KE1.read m) u d₁ d₂ d₃
      return (y.encode.toList, fun m => do Rfc9807.ServerFinish state (← Rfc9846.decode Rfc9807.KE3.read m))) := by
  simp only [Rfc9807Second.Server.login, opt_bind, opt_pure]
  rw [of_iff (bijective E).2.2.2.2.2.1.2 (receive E m).2.2.2.1]
  rcases Rfc9846.decode _ m with _ | x; · simp
  have := GenerateKE2 E s u key' S r id oprf_seed x d₁ d₂ d₃ h
  simp only [opt_bind, Option.map_some, Option.bind_some, ← Option.bind_assoc, Option.bind_eq_bind] at this ⊢
  revert this
  rcases Option.bind _ _ with _ | ⟨y, finish⟩ <;> rcases Rfc9807.GenerateKE2 .. with _ | ⟨y', state⟩ <;>
    simp [-ke2, funext_iff]
  rintro rfl h
  refine ⟨by simp; rfl, fun m => ?_⟩
  rw [of_iff (fun x => ⟨⟨x⟩, rfl⟩) (receive E m).2.2.2.2.2, Option.bind_map]
  simp only [Function.comp_def, h]

/-! ## B.1 HMQV -/

theorem HMQV.preamble (u s : Identity) (x y) :
    (Alternate.preamble C "HMQV" u s (ke1 E x) (credentialResponse E y.1, y.2.1, y.2.2)).toOption =
      Rfc9807.HMQV.preamble u x s y := by
  simp [Alternate.preamble, transcript, prefixed, Rfc9807.HMQV.preamble]
  same

/-- The first text has the modulus as written. -/
theorem HMQV.exponent (G : Rfc9497.Group) (epk info h) :
    (HMQV.exponent C (Rfc9807.HMQV.L G) epk info "client").toOption.map (GF.ofNat G.Order ·) = Rfc9807.HMQV.u G epk info h ∧
    (HMQV.exponent C (Rfc9807.HMQV.L G) epk info "server").toOption.map (GF.ofNat G.Order ·) = Rfc9807.HMQV.s G epk info h := by
  simp [Rfc9807Second.HMQV.exponent, prefixed, Rfc9807.HMQV.u, Rfc9807.HMQV.s]
  constructor <;> same

omit F in
theorem HMQV.IKM (G : Rfc9497.Group) (u s : ℕ) (esk sk epk pk) :
    HMQV.IKM G esk sk u epk pk s = Rfc9807.HMQV.clientIKM G (.ofNat _ u) (.ofNat _ s) esk sk epk pk ∧
    HMQV.IKM G esk sk s epk pk u = Rfc9807.HMQV.serverIKM G (.ofNat _ u) (.ofNat _ s) esk sk epk pk := ⟨rfl, rfl⟩

end Standards.Rfc9807Second.Agree
