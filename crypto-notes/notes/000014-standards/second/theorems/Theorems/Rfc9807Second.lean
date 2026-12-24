import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.OrderOfElement
import Standards.Rfc9807Second
import Theorems.Rfc9497

/-! # RFC 9807, second text: the definitions as mathematics, and what the text asserts -/
namespace Standards.Rfc9807Second
open Rfc8017 (I2OSP)
open Rfc8032 (ascii)
open Rfc9497 hiding Context
open Rfc9846 (Opaque)
variable {α β : Type} {m n : ℕ}

/-! ## Errors and notation -/

@[simp] private theorem bind_ok {x : Result α} {f : α → Result β} {b} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
@[simp] private theorem map_ok {x : Result α} {f : α → β} {b} : f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]
@[simp] private theorem pure_ok {a b : α} : (pure a : Result α) = .ok b ↔ a = b := by simp [pure, Except.pure]
@[simp] private theorem ok_bind (a : α) (f : α → Result β) : .ok a >>= f = f a := rfl
@[simp] private theorem map_ok' (a : α) (f : α → β) : f <$> (.ok a : Result α) = .ok (f a) := rfl
@[simp] private theorem orRaise_ok {x : Option α} {e a} : orRaise x e = .ok a ↔ x = some a := by cases x <;> simp [orRaise]
@[simp] private theorem orRaise_some (a : α) (e) : orRaise (some a) e = .ok a := rfl
@[simp] private theorem lift_eq (x : Option α) : (monadLift x : Result α) = orRaise x .limit := rfl
@[simp] private theorem liftM_eq (x : Option α) : (liftM x : Result α) = orRaise x .limit := rfl

theorem notation_examples : ([0x01] ++ [0x02, 0x03] ++ [0x04, 0x05, 0x06] : Bytes) = [1, 2, 3, 4, 5, 6] ∧
    (#v[0xF0, 0xF0] ^^^ #v[0x12, 0x34] : Vector Byte 2) = #v[0xE2, 0xC4] := by decide +kernel

theorem provided_eq_ok {a b : Vector Byte n} {e} {x y : α} : provided a b e x = .ok y ↔ a = b ∧ x = y := by
  unfold provided; split <;> simp [*]

/-- Encoding is a bijection. -/
class Wire.Lawful (α : Type) {n : ℕ} [Wire α n] : Prop where
  decode_encode (a : α) : decode (encode a) = a
  encode_decode (x : Vector Byte n) : encode (decode x : α) = x

instance : Wire.Lawful (Vector Byte n) := ⟨fun _ => rfl, fun _ => rfl⟩
instance [Wire α m] [Wire β n] [a : Wire.Lawful α] [b : Wire.Lawful β] : Wire.Lawful (α × β) where
  decode_encode x := Prod.ext
    ((congrArg decode (by ext; simp [encode])).trans (a.decode_encode x.1))
    ((congrArg decode (by ext; simp [encode])).trans (b.decode_encode x.2))
  encode_decode x := by
    ext1 i; simp only [encode, decode, a.encode_decode, b.encode_decode, Vector.getElem_append]
    split
    · simp
    · simp [Nat.add_sub_cancel' (Nat.le_of_not_lt ‹_›)]

theorem encode_bijective [Wire α n] [h : Wire.Lawful α] : Function.Bijective (encode : α → _) :=
  Function.bijective_iff_has_inverse.2 ⟨decode, h.decode_encode, h.encode_decode⟩

theorem encode_pair [Wire α m] [Wire β n] (a : α) (b : β) :
    (encode (a, b)).toList = (encode a).toList ++ (encode b).toList := Vector.toList_append

theorem receive_eq_ok [Wire α n] [h : Wire.Lawful α] {x : Bytes} {a : α} :
    receive α x = .ok a ↔ x = (encode a).toList := by
  unfold receive; split
  · subst n
    have : (first x.length x).toList = x := by simp [first, Vector.toList]
    exact ⟨fun e => by rw [← Except.ok.inj e, h.encode_decode, this],
      fun e => by rw [Vector.toList_inj.1 (this.trans e), h.decode_encode]⟩
  · exact iff_of_false nofun (by rintro rfl; simp_all)

variable (C : Configuration)

/-- The sizes of the messages. -/
theorem sizes (a : RegistrationResponse C) (b : RegistrationRecord C) (c : KE1 C) (d : KE2 C) :
    (encode a).toList.length = C.Noe + C.Npk ∧ (encode b).toList.length = C.Npk + C.Nh + (Nn + C.Nm) ∧
    (encode c).toList.length = C.Noe + (Nn + C.Npk) ∧
    (encode d).toList.length = C.Noe + Nn + (C.Npk + Nn + C.Nm) + (Nn + C.Npk + C.Nm) := by
  simp [Nat.add_assoc]

/-! ## 4 Credentials and envelopes -/

theorem prefixed_identity (x : Identity) : prefixed x = .ok x.encode := by
  have : ¬x.val.length ≥ 256 ^ 2 := by have := x.2; omega
  simp only [prefixed, I2OSP, this]; rfl

/-- 4.1.2 and 4.1.3 authenticate the same message. -/
theorem Store.message_eq (nonce : Bytes) (c : CleartextCredentials C) :
    Store.message nonce c.1 c.2.1 c.2.2 = .ok (nonce ++ c.encode) := by
  simp [Store.message, prefixed_identity, CleartextCredentials.encode, pure, Except.pure]

/-- An empty identity is refused by the structure and not by the formula. -/
theorem empty_identity (nonce : Bytes) (S U : C.PublicKey) :
    CreateCleartextCredentials C S U ⟨some [], some []⟩ = .error .size ∧
      Store.message nonce S [] [] = .ok (nonce ++ S.toList ++ [0, 0] ++ [0, 0]) :=
  have : prefixed [] = .ok [0, 0] := by decide +kernel
  ⟨rfl, by simp [Store.message, this]⟩

/-- 10.3 agrees with 4.1.2 if both identities are supplied, and gives a shorter message if none is. -/
theorem Omitted.message_eq (nonce S s u : Bytes) :
    Omitted.message nonce S ⟨some s, some u⟩ = Store.message nonce S s u ∧
      Omitted.message nonce S ⟨none, none⟩ = .ok (nonce ++ S) := ⟨rfl, by simp [Omitted.message]⟩

theorem CreateCleartextCredentials_eq_ok {S U ids c} : CreateCleartextCredentials C S U ids = .ok c ↔
    c.1 = S ∧ c.2.1.val = ids.server.getD S ∧ c.2.2.val = ids.client.getD U := by
  have (x : Bytes) (y : Identity) : within _ _ x = .ok y ↔ y.val = x := by
    unfold within; split
    · simp [Subtype.ext_iff, eq_comm]
    · exact iff_of_false nofun (by rintro rfl; exact ‹¬_› y.2)
  obtain ⟨_, s, u⟩ := c
  simp only [CreateCleartextCredentials, bind_ok, this, pure_ok, Prod.mk.injEq]
  exact ⟨by rintro ⟨_, a, _, b, rfl, rfl, rfl⟩; exact ⟨rfl, a, b⟩, by rintro ⟨rfl, a, b⟩; exact ⟨s, a, u, b, rfl, rfl, rfl⟩⟩

theorem contents_eq_ok {x nonce S ids c} : contents C x nonce S ids = .ok c ↔
    (∃ s, seed C x nonce = some s ∧ C.keyPair s = .ok c.client) ∧
    CreateCleartextCredentials C S c.client.2 ids = .ok c.cleartext_credentials ∧
    (∃ k, auth_key C x nonce = some k ∧
      C.MAC k (nonce.toList ++ c.cleartext_credentials.encode) = some c.auth_tag) ∧
    export_key C x nonce = some c.export_key := by
  simp only [contents, bind_ok, liftM_eq, orRaise_ok, pure_ok]
  exact ⟨by rintro ⟨s, a, _, b, _, c, k, d, _, e, _, f, rfl⟩; exact ⟨⟨s, a, b⟩, c, ⟨k, d, e⟩, f⟩,
    by rintro ⟨⟨s, a, b⟩, c, ⟨k, d, e⟩, f⟩; exact ⟨s, a, _, b, _, c, k, d, _, e, _, f, rfl⟩⟩

/-- The envelopes that are recovered are those that `Store` makes. -/
theorem Recover_iff_Store {x S ids key} (hk : masking_key C x = some key) (envelope : Envelope C) (U export_key) :
    (∃ c, Recover C x S ids envelope = .ok c ∧ c.client.2 = U ∧ c.export_key = export_key) ↔
      Store C x S ids envelope.1 = .ok ((U, key, envelope), export_key) := by
  simp only [Recover, Store, bind_ok, provided_eq_ok, hk, liftM_eq, orRaise_some, pure_ok, ok_bind, Prod.ext_iff]
  exact ⟨by rintro ⟨_, ⟨c, a, b, rfl⟩, d, e⟩; simp [a, b, d, e],
    by rintro ⟨c, a, ⟨d, -, -, b⟩, e⟩; exact ⟨c, ⟨c, a, b.symm, rfl⟩, d, e⟩⟩

/-- The result is that of the first draw for which the derivation does not fail. -/
theorem again_eq_some {f : Vector Byte n → Result α} {draws i r} : again f draws i = some r ↔
    ∃ j ≥ i, r = random (draws j) >>= f ∧ r ≠ .error .DeriveKeyPairError ∧
      ∀ k ∈ Set.Ico i j, random (draws k) >>= f = .error .DeriveKeyPairError := by
  constructor
  · revert i r
    apply again.partial_correctness f draws
    intro g ih i r e
    split at e
    · obtain ⟨j, a, b, c, d⟩ := ih _ _ e
      exact ⟨j, by omega, b, c, fun k hk => if h : k = i then h ▸ ‹_› else d k ⟨by have := hk.1; omega, hk.2⟩⟩
    · cases e; exact ⟨i, le_rfl, rfl, ‹_›, by simp⟩
  · rintro ⟨j, a, rfl, c, d⟩
    induction a using Nat.decreasingInduction with
    | self => rw [again]; split <;> simp_all
    | of_succ k hk ih => rw [again, d k ⟨le_rfl, hk⟩]; exact ih fun l hl => d l ⟨by have := hl.1; omega, hl.2⟩

/-! ## 6.3 Credential retrieval -/

theorem mask_mask {key nonce x y} (e : mask C key nonce x = .ok y) : mask C key nonce y = .ok x := by
  simp only [mask, map_ok] at e ⊢
  obtain ⟨pad, e, rfl⟩ := e
  exact ⟨pad, e, by ext1; simp [← BitVec.xor_assoc]⟩

theorem encode_fake (U key) : (encode (fake C U key)).toList = U.toList ++ key.toList ++ zeroes (Nn + C.Nm) := by
  rw [fake, encode_pair, encode_pair, Wire.Lawful.encode_decode, List.append_assoc]; rfl

/-! ## Groups as modules -/

/-- `R A a` says that `A` represents the vector `a` of a space over the field of scalars, as RFC 9497, 2.1, has it. -/
structure Model (G : Ciphersuite) [GF.OddPrime G.Order] {V : Type} [AddCommGroup V] [Module G.Scalar V]
    (R : G.Element → V → Prop) (g : V) (enc : V → Option (Vector Byte G.Ne)) : Prop where
  identity : R G.Identity 0
  generator : R G.Generator g ∧ g ≠ 0
  add {A B a b} : R A a → R B b → R (A + B) (a + b)
  mul {A a} (k : G.Scalar) : R A a → R (k * A) (k • a)
  equal {A B a b} : R A a → R B b → (A == B ↔ a = b)
  hash {x DST A} : G.hashToGroup x DST = some A → ∃ a, R A a
  serialize {A a} : R A a → G.SerializeElement A = enc a
  deserialize {a} : a ≠ 0 → ∃ buf A, enc a = some buf ∧ G.DeserializeElement buf = some A ∧ R A a
  scalar (k) : G.DeserializeScalar (G.SerializeScalar k) = some k

private theorem deriveScalar_ne_zero {G : Ciphersuite} {c x i k k'} (e : deriveScalar G c x i k = some k') : k' ≠ 0 := by
  fun_induction deriveScalar G c x i k
  · cases e
  · rename_i ih
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, -, _, -, e⟩ := e; exact ih _ e
  · cases e; assumption

private theorem deriveKeyPair_eq {G : Ciphersuite} {c seed info k A} (e : deriveKeyPair G c seed info = some (k, A)) :
    k ≠ 0 ∧ A = k * G.Generator := by
  simp only [deriveKeyPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e
  obtain ⟨_, -, _, e, rfl, rfl⟩ := e
  exact ⟨deriveScalar_ne_zero e, rfl⟩

theorem oprf_key_ne_zero {seed id k} (e : oprf_key C seed id = .ok k) : k ≠ 0 := by
  simp only [oprf_key, bind_ok, map_ok, orRaise_ok] at e
  obtain ⟨_, -, _, e, rfl⟩ := e
  exact (deriveKeyPair_eq e).1

/-- The value at `password` of the function that the key `k` determines. -/
def PRF (k : C.OPRF.Scalar) (password : PrivateInput) : Result (Vector Byte C.Nx) := do
  harden C (← OPRF.Evaluate C.OPRF C.contextString k password)

/-- The exchange computes `PRF`, whatever the blind. -/
def Oblivious : Prop := ∀ k ≠ 0, ∀ password blind request response, blinded C password blind = .ok request →
  evaluated C k request = .ok response → randomized_password C password blind response = PRF C k password

section
variable {G : Ciphersuite} [GF.OddPrime G.Order] {V : Type} [AddCommGroup V] [Module G.Scalar V]
  {R : G.Element → V → Prop} {g : V} {enc} (M : Model G R g enc)
include M

private theorem Model.receive {A a buf} (h : R A a) (ha : a ≠ 0) (e : G.SerializeElement A = some buf) :
    ∃ A', G.DeserializeElement buf = some A' ∧ R A' a := by
  obtain ⟨_, A', e', h'⟩ := M.deserialize ha
  cases (M.serialize h ▸ e).symm.trans e'; exact ⟨A', h'⟩

/-- 6.4.1.1, 6.4.1.2: the product of a nonzero scalar and a nonzero vector. -/
theorem Model.DiffieHellman {k : G.Scalar} {b : V} {B} (hk : k ≠ 0) (hb : b ≠ 0) (e : enc b = some B) :
    (primeOrder G G.DeserializeElement).DiffieHellman (G.SerializeScalar k) B = orRaise (enc (k • b)) .limit := by
  obtain ⟨_, A, e', d, h⟩ := M.deserialize hb
  cases e.symm.trans e'
  have : ¬(k * A == G.Identity) := (M.equal (M.mul k h) M.identity).not.2 (smul_ne_zero hk hb)
  simp [primeOrder, M.scalar, d, this, M.serialize (M.mul k h)]

/-- B.1. -/
theorem Model.IKM {epk pk e p} (he : R epk e) (hp : R pk p) (esk sk : G.Scalar) (own peer : ℕ) :
    R (HMQV.IKM G.toGroup esk sk own epk pk peer)
      ((esk + GF.ofNat _ own * sk) • (e + GF.ofNat G.Order peer • p)) := M.mul _ (M.add he (M.mul _ hp))

theorem Model.IKM_comm (eskU skU eskS skS : G.Scalar) (u s : ℕ) :
    HMQV.IKM G.toGroup eskU skU u (G.ScalarMultGen eskS) (G.ScalarMultGen skS) s ==
      HMQV.IKM G.toGroup eskS skS s (G.ScalarMultGen eskU) (G.ScalarMultGen skU) u := by
  have key (k) : R (G.ScalarMultGen k) (k • g) := M.mul k M.generator.1
  rw [M.equal (M.IKM (key _) (key _) ..) (M.IKM (key _) (key _) ..)]
  simp only [smul_smul, ← add_smul, mul_comm]

end

/-- B.1 in the notation of the text, for a generator `g` of order `p`. -/
theorem HMQV.agree {G : Type} [CommGroup G] (g : G) (eskU skU eskS skS u s : ℕ) :
    (g ^ eskS * (g ^ skS) ^ s) ^ ((eskU + u * skU) % orderOf g) =
      (g ^ eskU * (g ^ skU) ^ u) ^ ((eskS + s * skS) % orderOf g) := by
  have (a b : ℕ) : (g ^ a) ^ (b % orderOf g) = g ^ (a * b) := by
    rw [← pow_mul, mul_comm, pow_mul, pow_mod_orderOf, ← pow_mul, mul_comm]
  simp only [← pow_mul g _ s, ← pow_mul g _ u, ← pow_add, this]; congr 1; ring

theorem Model.oblivious [GF.OddPrime C.OPRF.Order] {V : Type} [AddCommGroup V] [Module C.OPRF.Scalar V]
    {R : C.OPRF.Element → V → Prop} {g enc} (M : Model C.OPRF R g enc) : Oblivious C := by
  intro k hk password ⟨r, hr⟩ request response e e'
  simp only [blinded, evaluated, OPRF.Blind, bind_ok, orRaise_ok, liftM_eq, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at e e'
  obtain ⟨_, ⟨P, eP, e₁⟩, e⟩ := e
  obtain ⟨p, hP⟩ := M.hash eP
  split at e₁; · cases e₁
  rename_i hp; cases e₁
  have hp' := (M.equal hP M.identity).not.1 hp
  obtain ⟨A, d, hA⟩ := M.receive (M.mul r hP) (smul_ne_zero hr hp') e
  obtain ⟨_, d', e'⟩ := e'
  cases d.symm.trans d'
  obtain ⟨B, d, hB⟩ := M.receive (M.mul k hA) (smul_ne_zero hk (smul_ne_zero hr hp')) e'
  have : r⁻¹ • k • r • p = k • p := by rw [smul_comm k, inv_smul_smul₀ hr]
  simp only [randomized_password, PRF, d, orRaise_some, ok_bind, OPRF.Finalize, OPRF.Evaluate, eP, hp,
    Group.ScalarInverse, M.serialize (M.mul r⁻¹ hB), M.serialize (M.mul k hP), this, Option.bind_eq_bind, Option.bind_some]
  rfl

/-! ## 6.4 The key exchange -/

/-- What 6.4.1 asks of a group, where `Pair` relates the encodings of a private key and its public key. -/
structure Group.Lawful (G : Group) (Pair : Vector Byte G.Nsk → Vector Byte G.Npk → Prop) : Prop where
  derive {seed k A} : G.DeriveDiffieHellmanKeyPair seed = .ok (k, A) → Pair k A
  valid {k A} : Pair k A → G.valid A
  agree {k A l B} : Pair k A → Pair l B → ∃ Z, G.DiffieHellman k B = .ok Z ∧ G.DiffieHellman l A = .ok Z

theorem Model.lawful {G : Ciphersuite} [GF.OddPrime G.Order] {V : Type} [AddCommGroup V] [Module G.Scalar V]
    {R : G.Element → V → Prop} {g : V} {enc} (M : Model G R g enc) : (primeOrder G G.DeserializeElement).Lawful
      fun k A => ∃ x ≠ 0, k = G.SerializeScalar x ∧ enc (x • g) = some A where
  derive e := by
    simp only [primeOrder, bind_ok, orRaise_ok, liftM_eq, pure_ok] at e
    obtain ⟨⟨x, _⟩, e, _, e', rfl, rfl⟩ := e
    obtain ⟨hx, rfl⟩ := deriveKeyPair_eq e
    exact ⟨x, hx, rfl, M.serialize (M.mul x M.generator.1) ▸ e'⟩
  valid := by
    rintro _ _ ⟨x, hx, -, e⟩
    obtain ⟨_, A, e', d, -⟩ := M.deserialize (smul_ne_zero hx M.generator.2)
    cases e.symm.trans e'; exact Option.isSome_iff_exists.2 ⟨A, d⟩
  agree := by
    rintro _ _ _ _ ⟨x, hx, rfl, e⟩ ⟨y, hy, rfl, e'⟩
    have hg := M.generator.2
    obtain ⟨Z, -, z, -⟩ := M.deserialize (smul_ne_zero hx (smul_ne_zero hy hg))
    exact ⟨Z, by rw [M.DiffieHellman hx (smul_ne_zero hy hg) e', z]; rfl,
      by rw [M.DiffieHellman hy (smul_ne_zero hx hg) e, smul_comm, z]; rfl⟩

/-- The decoding with validation is that of RFC 9497. -/
theorem primeOrder_eq : ristretto255 = primeOrder ristretto255.suite ristretto255.suite.DeserializeElement ∧
    P256 = primeOrder P256.suite P256.suite.DeserializeElement := by
  refine ⟨congrArg _ (funext fun B => ?_), congrArg _ (funext fun B => ?_)⟩
  · change _ = (Rfc9496.ristretto255.Decode B.toList).bind _
    cases Rfc9496.ristretto255.Decode B.toList with
    | none => rfl
    | some A => change ite _ _ _ = Option.bind (guard _) _; split <;> simp_all [guard] <;> rfl
  · change Option.bind _ _ = Option.bind _ _
    congr; ext1 A
    change Option.map _ _ = Option.bind _ _
    cases Sp80056a.ECC.partialValidation Sp800186.P256 A.val <;> rfl

section
open Rfc7748

theorem decodeScalar_clamped (s : Vector Byte 32) : decodeScalar25519 (clamped s) = decodeScalar25519 s := by
  rw [decodeScalar25519_eq, clamped, natOfBytesLE_bytesLE, decodeScalar25519_eq, BitVec.toNat_ofNat]
  generalize natOfBytesLE s = x; omega

/-- The two readings of the private key give the same function, and so the same public key. -/
theorem X25519_clamped (seed : Vector Byte 32) : X25519 (clamped seed) = X25519 seed :=
  funext fun u => by simp only [X25519, decodeScalar_clamped]

/-- Whether a public key is refused does not depend on the private key. -/
theorem refusal (k l B : Vector Byte 32) : sharedSecret25519 k B = none ↔ sharedSecret25519 l B = none := by
  obtain ⟨b, hb, P, h⟩ := exists_point25519 (decodeUCoordinate25519 B)
  have hb : b ≠ 0 := by rcases List.mem_pair.1 hb with rfl | rfl <;> decide +kernel
  rw [sharedSecret25519_eq_none hb k B P h, sharedSecret25519_eq_none hb l B P h]

theorem sharedSecret_isSome (k l : Vector Byte 32) : ∃ Z, sharedSecret25519 k (publicKey25519 l) = some Z := by
  rw [← Option.ne_none_iff_exists', Ne, refusal k base25519, sharedSecret25519_comm, refusal l base25519]
  decide +kernel

attribute [local irreducible] X25519 in
theorem curve25519_lawful (f) : (Rfc9807Second.curve25519 f).Lawful fun k A => A = publicKey25519 k where
  derive e := by cases e; rfl
  valid _ := rfl
  agree {k _ l _} := by
    rintro rfl rfl
    obtain ⟨Z, e⟩ := sharedSecret_isSome k l
    exact ⟨Z, orRaise_ok.2 e, orRaise_ok.2 ((sharedSecret25519_comm l k).trans e)⟩

end

section
variable {C} {Pair} (L : C.toGroup.Lawful Pair)

/-- A function and a string are a private key and its public key. -/
def Keys (Pair : Vector Byte C.Nsk → C.PublicKey → Prop) (keys : C.PrivateKey × C.PublicKey) : Prop :=
  ∃ k, keys.1 = C.DiffieHellman k ∧ Pair k keys.2

include L

theorem keyPair_keys {seed keys} (e : C.keyPair seed = .ok keys) : Keys Pair keys := by
  obtain ⟨⟨k, A⟩, e', rfl⟩ := map_ok.1 e
  exact ⟨k, rfl, L.derive e'⟩

/-- Both parties have the same `ikm`, for any list of pairs. -/
theorem ikm_comm (pairs) {U S : Kind → C.PrivateKey × C.PublicKey} (hU : ∀ a, Keys Pair (U a)) (hS : ∀ b, Keys Pair (S b)) :
    ikm C pairs (U · |>.1) (S · |>.2) = ikm C (pairs.map Prod.swap) (S · |>.1) (U · |>.2) := by
  simp only [ikm, List.mapM_map]
  congr 2; ext1 ⟨a, b⟩
  obtain ⟨k, e, h⟩ := hU a; obtain ⟨l, e', h'⟩ := hS b
  obtain ⟨Z, z, z'⟩ := L.agree h h'
  simp [e, e', z, z']

end

private theorem prefixed_inj {x y p q r t : Bytes} (hx : prefixed x = .ok p) (hy : prefixed y = .ok q)
    (e : p ++ r = q ++ t) : x = y ∧ r = t := by
  have (x p : Bytes) (h : prefixed x = .ok p) : ∃ a : Vector Byte 2, p = a.toList ++ x ∧ natOfBytesBE a = x.length := by
    obtain ⟨a, e, rfl⟩ := map_ok.1 h
    simp only [orRaise_ok, I2OSP, Option.dite_none_left_eq_some, Option.some.injEq] at e
    exact ⟨a, rfl, by rw [← e.2, natOfBytesBE_bytesBE]; rfl⟩
  obtain ⟨a, rfl, ha⟩ := this _ _ hx; obtain ⟨b, rfl, hb⟩ := this _ _ hy
  simp only [List.append_assoc] at e
  obtain ⟨e, e'⟩ := List.append_inj e (by simp)
  exact List.append_inj e' (by rw [← ha, ← hb, e])

/-- The preamble determines the identities and the messages. -/
theorem Preamble_inj {u s ke1 ke2 u' s' ke1' ke2' x} (e : Preamble C u s ke1 ke2 = .ok x)
    (e' : Preamble C u' s' ke1' ke2' = .ok x) : u = u' ∧ s = s' ∧ ke1 = ke1' ∧ ke2 = ke2' := by
  simp only [Preamble, transcript, bind_ok, pure_ok] at e e'
  obtain ⟨_, c, _, ⟨_, a, _, b, rfl⟩, rfl⟩ := e
  obtain ⟨_, c', _, ⟨_, a', _, b', rfl⟩, e⟩ := e'
  cases c.symm.trans c'
  simp only [List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨rfl, e⟩ := prefixed_inj a' a e
  obtain ⟨e₁, e⟩ := List.append_inj e (by simp)
  obtain ⟨rfl, e₂⟩ := prefixed_inj b' b e
  exact ⟨rfl, rfl, encode_bijective.1 (Vector.toList_inj.1 e₁.symm), encode_bijective.1 (Vector.toList_inj.1 e₂.symm)⟩

theorem ikm_threeDH (x a : C.PrivateKey) (Y B : C.PublicKey) :
    ikm C threeDH (Kind.choose x a) (Kind.choose Y B) =
      (do let dh1 ← x Y; let dh2 ← x B; let dh3 ← a Y; return dh1.toList ++ dh2 ++ dh3) := by
  simp only [ikm, threeDH, List.mapM_cons, List.mapM_nil, Kind.choose]
  cases x Y <;> cases x B <;> cases a Y <;> simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

theorem ikm_SIGMA_I (own peer) : ikm C SIGMA_I own peer = Vector.toList <$> own .keyshare (peer .keyshare) := by
  simp only [ikm, SIGMA_I, List.mapM_cons, List.mapM_nil]
  cases own .keyshare _ <;> simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

/-! ## 3 The two stages -/

section
variable {C} {Pair} (L : C.toGroup.Lawful Pair) {password ids x record export_key server k nonce}
include L

/-- The client accepts the server of its record, if it finds `randomized_password` again. -/
private theorem complete (stored : Store C x server.2 ids nonce = .ok (record, export_key)) (hS : Keys Pair server)
    {source d₁ d₂ d₃ d₄ d₅ request secret ke1 ke2 finish} (e₁ : AuthClientStart C request d₁ d₂ = .ok (secret, ke1))
    (e₂ : GenerateKE2 C ids server record k ke1 d₃ d₄ d₅ = .ok (ke2, finish))
    (found : ∀ response, evaluated C k request = .ok response → source response = .ok x) :
    ∃ ke3 session_key, GenerateKE3 C source secret ke1 ids ke2 = .ok (ke3, session_key, export_key) ∧
      finish ke3 = .ok session_key := by
  simp only [Store, AuthClientStart, GenerateKE2, CreateCredentialResponse, AuthServerRespond, bind_ok, map_ok, pure_ok,
    liftM_eq, orRaise_ok, Prod.mk.injEq] at stored e₁ e₂
  obtain ⟨c, hc, key, hkey, rfl, rfl⟩ := stored
  obtain ⟨nonceU, -, _, -, ⟨secret', X⟩, hX, ⟨⟩⟩ := e₁
  obtain ⟨nonceM, -, _, ⟨response, hr, masked, hm, rfl⟩, creds, hcreds, _,
    ⟨nonceS, -, _, -, Y, hY, ikm', hi, s, hs, rfl⟩, rfl, rfl⟩ := e₂
  obtain ⟨⟨_, -, hU⟩, hcreds', -⟩ := (contents_eq_ok C).1 hc
  cases hcreds.symm.trans hcreds'
  have pk := ((CreateCleartextCredentials_eq_ok C).1 hcreds).1
  have := ikm_comm L threeDH (U := Kind.choose (secret', X) c.client) (S := Kind.choose Y server)
    (fun | .keyshare => keyPair_keys L hX | .key => keyPair_keys L hU) (fun | .keyshare => keyPair_keys L hY | .key => hS)
  have hi' : ikm C threeDH (Kind.choose secret' c.client.1) (Kind.choose Y.2 c.cleartext_credentials.1) = .ok ikm' := by
    convert this.trans (Eq.trans ?_ hi) using 2
    · ext1 a; cases a <;> rfl
    · ext1 a; cases a; exacts [rfl, pk]
    · congr <;> ext1 a <;> cases a <;> rfl
  refine ⟨s.client_mac, s.session_key, ?_, (provided_eq_ok).2 ⟨rfl, rfl⟩⟩
  simp [GenerateKE3, RecoverCredentials, Recover, AuthClientFinalize, found _ hr, hkey, mask_mask C hm,
    Wire.Lawful.decode_encode, hc, provided, hi', hs]

/-- 3.3: after a registration, a login with the same password ends with the same `export_key` and with one
`session_key` for both parties. -/
theorem login_after_register (O : Oblivious C) (hS : Keys Pair server) {id oprf_seed blind d request client response store upload}
    (r₁ : Client.register C password ids blind d = .ok (request, client))
    (r₂ : Server.register C server.2 id oprf_seed request = .ok (response, store))
    (r₃ : client response = .ok (upload, export_key)) :
    ∃ record, store upload = .ok record ∧ ∀ {blind d₁ d₂ d₃ d₄ d₅ ke1 next ke2 finish},
      Client.login C password ids blind d₁ d₂ = .ok (ke1, next) →
      Server.login C ids server record id oprf_seed d₃ d₄ d₅ ke1 = .ok (ke2, finish) →
      ∃ ke3 session_key, next ke2 = .ok (ke3, session_key, export_key) ∧ finish ke3 = .ok session_key := by
  simp only [Client.register, Server.register, CreateRegistrationResponse, bind_ok, map_ok, pure_ok, receive_eq_ok,
    Prod.mk.injEq] at r₁ r₂
  obtain ⟨m, hm, rfl, rfl⟩ := r₁
  obtain ⟨k, hk, m', e, _, ⟨y, hy, rfl⟩, rfl, rfl⟩ := r₂
  cases Vector.toList_inj.1 e
  simp only [FinalizeRegistrationRequest, bind_ok, map_ok, receive_eq_ok, Vector.toList_inj, encode_bijective.1.eq_iff] at r₃
  obtain ⟨_, rfl, -, -, ⟨record, _⟩, ⟨x, hx, nonce, -, stored⟩, ⟨⟩⟩ := r₃
  have hk' := oprf_key_ne_zero C hk
  refine ⟨record, ?_, fun l₁ l₂ => ?_⟩
  · obtain ⟨c, hc, _, -, ⟨⟩⟩ : ∃ c, _ ∧ ∃ key, _ ∧ _ = _ := by simpa only [Store, bind_ok, pure_ok] using stored
    obtain ⟨⟨_, -, hU⟩, -⟩ := (contents_eq_ok C).1 hc
    obtain ⟨_, -, h⟩ := keyPair_keys L hU
    simp [receive_eq_ok.2 rfl, Configuration.validate, L.valid h]
  · simp only [Client.login, Server.login, GenerateKE1, bind_ok, pure_ok, receive_eq_ok, Prod.mk.injEq] at l₁ l₂
    obtain ⟨_, ⟨request, hb, ⟨secret, ke1⟩, e₁, rfl⟩, rfl, rfl⟩ := l₁
    obtain ⟨_, hk₂, _, e, ⟨ke2, finish⟩, e₂, rfl, rfl⟩ := l₂
    cases hk.symm.trans hk₂
    cases encode_bijective.1 (Vector.toList_inj.1 e)
    obtain ⟨ke3, session_key, a, b⟩ := complete L stored hS e₁ e₂ fun _ h =>
      (O k hk' _ _ _ _ hb h).trans ((O k hk' _ _ _ _ hm hy).symm.trans hx)
    exact ⟨ke3, session_key, by simp [receive_eq_ok.2 rfl, a]; rfl, bind_ok.2 ⟨_, receive_eq_ok.2 rfl, b⟩⟩

/-- 10.13: with a copy of `randomized_password`, the password is arbitrary. -/
theorem login_with_backup (stored : Store C x server.2 ids nonce = .ok (record, export_key)) (hS : Keys Pair server)
    {blind d₁ d₂ d₃ d₄ d₅ ke1 next ke2 finish} (e₁ : GenerateKE1 C password (some x) blind d₁ d₂ = .ok (ke1, next))
    (e₂ : GenerateKE2 C ids server record k ke1 d₃ d₄ d₅ = .ok (ke2, finish)) :
    ∃ ke3 session_key, next ids ke2 = .ok (ke3, session_key, export_key) ∧ finish ke3 = .ok session_key := by
  simp only [GenerateKE1, bind_ok, pure_ok, Prod.mk.injEq] at e₁
  obtain ⟨_, -, ⟨_, _⟩, e₁, rfl, rfl⟩ := e₁
  exact complete L stored hS e₁ e₂ fun _ _ => rfl

end

/-- 6.2.4: `session_key` is returned if and only if `ke3` is the expected tag. -/
theorem AuthServerFinalize_eq_ok {s ke3 key} :
    AuthServerFinalize C s ke3 = .ok key ↔ ke3 = s.client_mac ∧ key = s.session_key := provided_eq_ok.trans (by simp [eq_comm])

/-! ## 7 Configurations -/

/-- The groups of RFC 9497 are lines over their scalars. -/
theorem Model.of_lawful {G : Ciphersuite} [GF.OddPrime G.Order] {Log} (h : G.toGroup.Lawful Log) :
    Model G Log 1 fun a => G.SerializeElement (G.ScalarMultGen a) :=
  ⟨h.identity, ⟨h.generator, one_ne_zero⟩, h.add, h.mul, h.equal, h.hash,
    fun hA => (h.canonical hA (h.multGen _)).2 rfl,
    fun ha => let ⟨buf, e⟩ := Option.isSome_iff_exists.1 (h.serialize (h.multGen _) ha)
      let ⟨A, e'⟩ := h.deserialize_serialize (h.multGen _) ha e; ⟨buf, A, e, e'⟩,
    fun _ => h.scalar.2 rfl⟩

/-- The hypotheses of `login_after_register` hold for the OPRFs and groups in the text. -/
theorem configurations : (∀ OPRF ∈ [ristretto255.suite, P256.suite], ∀ C : Configuration, C.OPRF = OPRF → Oblivious C) ∧
    ∀ G ∈ [ristretto255, P256, curve25519, curve25519 id], ∃ Pair, G.Lawful Pair ∧ ∃ k A, Pair k A := by
  have one {G : Ciphersuite} [GF.OddPrime G.Order] {Log} (h : G.toGroup.Lawful Log) :
      ∃ Pair, (primeOrder G G.DeserializeElement).Lawful Pair ∧ ∃ k A, Pair k A :=
    let ⟨A, _, e, _⟩ := (Model.of_lawful h).deserialize (a := 1 • 1) (by simp)
    ⟨_, (Model.of_lawful h).lawful, _, A, 1, one_ne_zero, rfl, e⟩
  have two {G : Ciphersuite} [i : GF.OddPrime G.Order] {Log} (h : G.toGroup.Lawful Log) (C : Configuration)
      (e : C.OPRF = G) : Oblivious C := by subst e; exact (Model.of_lawful h).oblivious C
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, primeOrder_eq]
  exact ⟨⟨two ristretto255.lawful, two P256.lawful⟩, one ristretto255.lawful, one P256.lawful,
    ⟨_, curve25519_lawful _, zeroes 32, _, rfl⟩, _, curve25519_lawful _, zeroes 32, _, rfl⟩

/-- With HKDF, no response can be masked unless the pad fits. -/
theorem mask_HKDF {OPRF H KSF G context key nonce x y}
    (e : mask (configuration OPRF H KSF G context) key nonce x = .ok y) : G.Npk + Nn + H.L ≤ 255 * H.L := by
  obtain ⟨_, e, -⟩ := map_ok.1 e
  obtain ⟨h, -⟩ := Option.dite_none_right_eq_some.1 (orRaise_ok.1 e)
  exact Nat.add_assoc .. ▸ h.1.2

theorem keysFit_not_outputsFit : ∃ C, KeysFit C ∧ ¬OutputsFit C :=
  ⟨configuration P256.suite Fips180.SHA256.bytes Identity.Stretch
    ⟨32, 255 * 32, 0, fun _ => .error .limit, fun _ _ => .error .limit, fun _ => true⟩ [],
    by unfold KeysFit OutputsFit; decide⟩

theorem recommended_fit : ∀ C ∈ recommended, ∀ context, KeysFit (C context) ∧ OutputsFit (C context) := by
  simp only [recommended, List.forall_mem_cons, KeysFit, OutputsFit]
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, nofun⟩ <;> simp only [List.not_mem_nil, false_imp_iff, implies_true] <;>
    exact of_decide_eq_true rfl

end Standards.Rfc9807Second
