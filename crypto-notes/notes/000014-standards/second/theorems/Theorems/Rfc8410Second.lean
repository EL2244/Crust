import Standards.Rfc8410Second
import Theorems.Rfc5480Second
import Theorems.Rfc7748
import Theorems.Rfc8410

/-! The types of the second text of RFC 8410 have one encoding for each value, and the two texts agree. -/
namespace Standards.Rfc8410Second
open X690Second X690Second.Mathematics X690Second.Agree Rfc5480Second Rfc5480Second.Agree
open X690 (Value value)
open Pkix (KeyFormat LawfulFormat KeyPackage SIGNED)

theorem valid_certificate {ι : Type} {σ : ι → Type} {A : Ty ι} {S : (i : ι) → Ty (σ i)} (a : Valid A)
    (s : ∀ i, Valid (S i)) : Valid (Certificate A S) := by unfold Certificate; valid; simp [*]

theorem valid_package {ι : Type} {κ π : ι → Type} {A : Ty ι} {K : (i : ι) → Ty (κ i)} {P : (i : ι) → Ty (π i)}
    (a : Valid A) (k : ∀ i, Valid (K i)) (p : ∀ i, Valid (P i) ∧ Tagged (P i)) : Valid (OneAsymmetricKey A K P) := by
  unfold OneAsymmetricKey Attribute; valid; simp [*]

theorem valid_types : Valid PublicKey ∧ Valid EdCertificate ∧ Valid anyPackage ∧ Valid PrivateKey :=
  ⟨by unfold PublicKey Algorithm.type; valid, valid_certificate (by unfold Algorithm.type; valid) (by valid),
    valid_package (by valid) (by valid) (by valid),
    valid_package (by unfold Algorithm.type; valid) (by unfold CurvePrivateKey; valid) (by valid)⟩

/-- A: the masked keys are those that RFC 7748 leaves as they are. -/
theorem masked_iff : (∀ k, Masked .X25519 k ↔ Rfc7748.decodeScalar25519 k = natOfBytesLE k) ∧
    ∀ k, Masked .X448 k ↔ Rfc7748.decodeScalar448 k = natOfBytesLE k := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [Rfc7748.decodeScalar25519_eq, Masked]; omega
  · have := X690.natOfBytesBE_lt k.toList.reverse
    rw [Rfc7748.decodeScalar448_eq, Masked]; simp [natOfBytesBE, Algorithm.size] at this; omega

/-- A: the key with lengths in the indefinite form is a basic encoding and no distinguished encoding. -/
theorem example_basic (k : Key .Ed25519) :
    let x := [0x30, 0x80, 2, 1, 0, 0x30, 0x80, 6, 3, 0x2b, 0x65, 0x70, 0, 0, 4, 0x22, 4, 0x20] ++ k.toList ++ [0, 0]
    PrivateKey.Represents .basic ⟨.Ed25519, k, none, none⟩ x ∧ PrivateKey.decode x = none := by
  have l : k.toList.length = 32 := by simp
  refine ⟨⟨⟨universal 16, .constructed, _⟩, ⟨_, [⟨_, _, [0]⟩, ⟨universal 16, .constructed, [6, 3, 0x2b, 0x65, 0x70]⟩,
      ⟨universal 4, .primitive, 4 :: 0x20 :: k.toList⟩], rfl,
    ⟨_, _, rfl, ⟨_, rfl, integer_iff.2 (show _ = integerContents 0 by decide)⟩, _, _, rfl,
      ⟨_, [⟨_, _, [0x2b, 0x65, 0x70]⟩], rfl, ⟨_, _, rfl, ⟨_, rfl, oid_iff.2 (show _ =
        Algorithm.Ed25519.id.subidentifiers.flatMap base128 by decide)⟩, rfl⟩,
        [_], ⟨definite rfl, trivial⟩, by decide⟩,
      _, _, rfl, ⟨_, _, .primitive rfl, definite (x := 4 :: 0x20 :: k.toList) (by rw [Encoding.octets, l]; rfl),
        .primitive rfl⟩, rfl⟩,
    [_, _, _], ⟨definite rfl, indefinite rfl,
      definite (x := 4 :: 0x22 :: 4 :: 0x20 :: k.toList) (by simp only [Encoding.octets, List.length_cons, l]; rfl),
        trivial⟩, rfl⟩,
    indefinite (by simp [X690Second.identifier, Class.code, Form.code])⟩, ?_⟩
  simp [Ty.decode, next, parts, bits, Option.filter_some, Encoding.octets, length, X690Second.identifier]

namespace Agree

def attribute? (a : Pkix.Attribute) : Option (Oid × Bag Encoding) :=
  (oid? a.attrType).bind fun o => (bag image a.attrValues).map (o, ·)

theorem «attribute» : Same Attribute attribute? := fun ⟨l, s⟩ => by
  have := setOf openType s
  change image (.sequence [.oid l, value s]) = _
  cases h : oid? l <;> cases h' : bag image s <;>
    simp_all [attribute?, Attribute, Ty.pair, Ty.as, Ty.write, Components.write, Option.map_eq_bind, Option.bind_assoc]

def attributes? (a : Option Pkix.Attributes) : Option (Option (Bag (Oid × Bag Encoding))) := a.mapM (bag attribute?)

theorem oneAsymmetricKey : Same (α := Pkix.OneAsymmetricKey) anyPackage fun K =>
    (algorithm? K.privateKeyAlgorithm).bind fun a =>
      (attributes? K.attributes).map (⟨a, K.privateKey, ·, K.publicKey⟩) :=
  fun ⟨a, k, s, p⟩ => by
    have := algorithmIdentifier a
    have := setOf «attribute»
    change image (.sequence ([.integer _, value a, .octetString k] ++ (s.map fun a => (value a).implicit 0).toList ++
      (p.map fun x => (Value.bitString x).implicit 1).toList)) = _
    cases h : algorithm? a <;> rcases s with _ | s <;> cases p <;> (try cases h' : bag attribute? s) <;>
      simp_all [attributes?, anyPackage, OneAsymmetricKey, Pkix.OneAsymmetricKey.version, Ty.as, Ty.write,
        Components.write, Option.map_eq_bind, Option.bind_assoc]

/-- Attributes that have an encoding and known tags are attributes of the first text. -/
theorem attributes_onto (l : List (Oid × Bag Encoding)) {x} (h : (Ty.setOf Attribute).write (Quotient.mk _ l) = some x)
    (known : ∀ o m, (o, Quotient.mk _ m) ∈ l → ∀ e ∈ m, Known e) :
    ∃ s, attributes? s = some (some (Quotient.mk _ l)) := by
  obtain ⟨s, hs⟩ := setOf_onto «attribute» l (h ▸ rfl) fun ⟨o, b⟩ ha => by
    induction b using Quotient.ind with | _ m =>
    obtain ⟨_, h⟩ := member h ha
    obtain ⟨y, h⟩ : ∃ y, (Ty.setOf .any).write (Quotient.mk _ m) = some y := by
      simp [Attribute, Ty.pair, Ty.as, Components.write, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, y, h, -⟩ := h; exact ⟨y, h⟩
    obtain ⟨s, hs⟩ := setOf_onto openType m (h ▸ rfl) fun e he => by
      obtain ⟨_, h⟩ := member h he
      obtain ⟨rfl, n⟩ := (encodes_iff .any trivial).2 h
      exact exists_image n (known _ _ ha _ he)
    exact ⟨⟨arcs o, s⟩, by rw [attribute?, hs, oid?_arcs]; rfl⟩
  exact ⟨some s, (congrArg (some <$> ·) hs :)⟩

def signed? (S : SIGNED) : Option (Signed (Oid × Option Encoding) fun _ => Bits) :=
  (image S.toBeSigned).bind fun e => (algorithm? S.algorithmIdentifier).map (⟨e, ·, S.signature⟩)

theorem signed : Same (Certificate anyAlgorithm fun _ => .bitString) signed? := fun ⟨v, a, s⟩ => by
  have := algorithmIdentifier a
  have := image_any v
  change image (.sequence [v, value a, .bitString s]) = _
  cases h : algorithm? a <;> cases h' : image v <;>
    simp_all [signed?, Certificate, Ty.as, Components.write, Option.map_eq_bind, Option.bind_assoc]

section
variable {ι : Type} [DecidableEq ι] {T : Ty ι} {id : ι → Oid} {n : ι → ℕ}

/-- What the second text reads from a certificate of the first. -/
theorem parts (d : Valid T) (hT : ∀ i, T.write i = anyAlgorithm.write (id i, none))
    {S : SIGNED} {x} (h : X690.encode S = some x) (a : ι) :
    ((Certificate T fun i => octetsInBits.sized (n i)).decode x).bind (·.parts a) =
      if S.algorithmIdentifier = Pkix.absent (arcs (id a)) then
        S.toBeSigned.encode.bind fun M => (Pkix.octets (n a) S.signature).map (M, ·)
      else none := by
  have open_ (c : Signed ι fun i => Vector Byte (n i)) : (Certificate T fun i => octetsInBits.sized (n i)).encode c =
      (Certificate anyAlgorithm fun _ => .bitString).encode
        ⟨c.tbs, (id c.algorithm, none), bitsOfBytesMsb c.signature⟩ := by
    simp [Ty.encode, Certificate, Ty.as, Ty.sized, octetsInBits, Ty.write, Components.write, hT]
  have valid := valid_certificate (S := fun _ => Ty.bitString) (A := anyAlgorithm) (by valid) (by valid)
  obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 (signed.encode S ▸ h)
  have iff (c') : (Certificate T fun i => octetsInBits.sized (n i)).decode x = some c' ↔
      c = ⟨c'.tbs, (id c'.algorithm, none), bitsOfBytesMsb c'.signature⟩ := by
    rw [decode_eq_some (valid_certificate d (by valid)), open_, ← decode_eq_some valid, (decode_eq_some valid).2 e,
      Option.some.injEq]
  obtain ⟨v, ⟨l, p⟩, s⟩ := S
  simp only [signed?, algorithm?, Option.bind_eq_some_iff, Option.map_eq_some_iff, oid?_eq_some] at hc
  obtain ⟨t, ht, _, ⟨o, rfl, p', hp, rfl⟩, rfl⟩ := hc
  have same : (⟨arcs o, p⟩ : Rfc8017.AlgorithmIdentifier) = Pkix.absent (arcs (id a)) ↔ o = id a ∧ p' = none := by
    have : arcs o = arcs (id a) ↔ o = id a := by rw [← oid?_eq_some, oid?_arcs, Option.some.injEq]
    cases p <;> simp_all [Pkix.absent]; grind
  ext ⟨M, σ⟩
  simp only [Option.bind_eq_some_iff, iff, Signed.parts, encode, ht, same, Option.ite_none_right_eq_some,
    Option.bind_some, Option.map_eq_some_iff, Pkix.octets_eq_some, Option.dite_none_right_eq_some, Signed.mk.injEq,
    Prod.mk.injEq, heq_eq_eq]
  constructor
  · rintro ⟨⟨_, _, _⟩, ⟨rfl, ⟨rfl, rfl⟩, rfl⟩, rfl, _, h, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, _, h, _, rfl, rfl, rfl⟩
  · rintro ⟨⟨rfl, rfl⟩, _, h', _, rfl, rfl, rfl⟩; exact ⟨⟨_, a, _⟩, ⟨rfl, ⟨rfl, rfl⟩, rfl⟩, rfl, _, h', rfl, rfl⟩

omit [DecidableEq ι] in
theorem certificate (hT : ∀ i, T.write i = anyAlgorithm.write (id i, none)) {v e} (h : image v = some e) (a : ι)
    (σ : Vector Byte (n a)) : X690.encode (SIGNED.mk v (Pkix.absent (arcs (id a))) (bitsOfBytesMsb σ)) =
      (Certificate T fun i => octetsInBits.sized (n i)).encode ⟨e, a, σ⟩ := by
  rw [signed.encode]
  simp [signed?, h, algorithm?, Pkix.absent, Ty.encode, Certificate, Ty.as, Ty.sized, octetsInBits, Ty.write,
    Components.write, hT]
end

theorem write_bare {ι : Type} (all : List ι) (id : ι → Oid) (h) (i : ι) :
    (bare (named all id h)).write i = anyAlgorithm.write (id i, none) := by
  simp [bare, named, anyAlgorithm, AlgorithmIdentifier, Ty.as, Ty.write, Components.write]

/-- How the keys of a format of the first text correspond to values of the types `T`, `K` and `P`. -/
structure Bridge (A : Type) [KeyFormat A] {ι : Type} {κ π : ι → Type} (T : Ty ι) (K : (i : ι) → Ty (κ i))
    (P : (i : ι) → Ty (π i)) where
  i : A → ι
  k : (a : A) → KeyFormat.PrivateKey a → κ (i a)
  p : (a : A) → Vector Byte (KeyFormat.size a) → π (i a)
  onto : i.Surjective ∧ ∀ a, (k a).Surjective ∧ (p a).Surjective
  algorithm a : image (value (Pkix.absent (KeyFormat.pk a).id)) = T.write (i a)
  «private» a x : (KeyFormat.write x).bind Ty.octetString.write = (K _).write (k a x)
  «public» a x : Ty.bitString.write (bitsOfBytesMsb x.toList) = (P _).write (p a x)

namespace Bridge
variable {A : Type} [KeyFormat A] [LawfulFormat A] {ι : Type} {κ π : ι → Type} {T : Ty ι} {K : (i : ι) → Ty (κ i)}
  {P : (i : ι) → Ty (π i)} (B : Bridge A T K P)

def publicKey (X : Pkix.PublicKey A) : (i : ι) × π i := ⟨B.i X.algorithm, B.p _ X.key⟩

def package? (X : KeyPackage A) : Option (Package ι κ π) :=
  (attributes? X.attributes).map (⟨B.i X.algorithm, B.k _ X.privateKey, ·, X.publicKey.map (B.p _)⟩)

/-- The two texts read the same public keys. -/
theorem decode_publicKey (d : Valid (SubjectPublicKeyInfo T P)) (x : Bytes) :
    (X690.decode x >>= Pkix.SubjectPublicKeyInfo.publicKey A).map B.publicKey =
      (SubjectPublicKeyInfo T P).decode x := by
  have agrees : Agrees (fun X : Pkix.PublicKey A => some (value X.subjectPublicKeyInfo)) (SubjectPublicKeyInfo T P)
      (some ∘ B.publicKey) := fun ⟨a, X⟩ => by
    change image (.sequence [value (Pkix.absent _), .bitString (bitsOfBytesMsb _)]) = _
    simp [B.algorithm, B.public, publicKey, SubjectPublicKeyInfo, Ty.as, Components.write, Option.map_eq_bind,
      Option.bind_assoc]
  ext ⟨i, k⟩
  obtain ⟨a, rfl⟩ := B.onto.1 i
  obtain ⟨X, rfl⟩ := (B.onto.2 a).2 k
  simp only [Option.map_eq_some_iff, agrees.decode d Pkix.decode_publicKey_iff, Function.comp, Option.some.injEq]
  exact ⟨by rintro ⟨_, ⟨_, rfl, h⟩, e⟩; exact e ▸ h, fun h => ⟨⟨a, X⟩, ⟨_, rfl, h⟩, rfl⟩⟩

/-- The first text reads the private keys that the second reads, if it has their attributes. -/
theorem decode_package (d : Valid (OneAsymmetricKey T K P)) (x : Bytes) (X : KeyPackage A) :
    X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage A = some X ↔
      ∃ k, B.package? X = some k ∧ (OneAsymmetricKey T K P).decode x = some k := by
  refine Agrees.decode (val := fun X => X.oneAsymmetricKey.map value) (fun ⟨a, k, s, p⟩ => ?_) d
    (fun x X => by rw [Pkix.decode_keyPackage_iff, Option.bind_map]; rfl) x X
  have := setOf «attribute»
  have unfold (K : Pkix.OneAsymmetricKey) : value K = .sequence ([.integer K.version, value K.privateKeyAlgorithm,
    .octetString K.privateKey] ++ (K.attributes.map fun a => (value a).implicit 0).toList ++
      (K.publicKey.map fun x => (Value.bitString x).implicit 1).toList) := rfl
  cases h : KeyFormat.write k <;> rcases s with _ | s <;> cases p <;> (try cases h' : bag attribute? s) <;>
    simp [*, B.algorithm, ← B.private, ← B.public, package?, attributes?, KeyPackage.oneAsymmetricKey,
      KeyPackage.identifier, OneAsymmetricKey,
      Pkix.OneAsymmetricKey.version, Ty.as, Components.write, Option.map_eq_bind, Option.bind_assoc]

omit [LawfulFormat A] in
theorem package_onto (k : Package ι κ π) {s} (h : attributes? s = some k.attributes) : ∃ X, B.package? X = some k := by
  obtain ⟨i, k, _, p⟩ := k
  obtain ⟨a, rfl⟩ := B.onto.1 i
  obtain ⟨k, rfl⟩ := (B.onto.2 a).1 k
  obtain ⟨p, rfl⟩ := (show ∃ q : Option _, q.map (B.p a) = p by
    cases p; exact ⟨none, rfl⟩; exact ((B.onto.2 a).2 _).elim fun q h => ⟨some q, congrArg some h⟩)
  exact ⟨⟨a, k, s, p⟩, by simp [package?, h]⟩

end Bridge

theorem containing {α β : Type} [X690.Syntax α] {T : Ty β} {f : α → β} (h : Same T (some ∘ f)) (der : Bool) (x : α) :
    (X690.encode x).bind Ty.octetString.write = (Ty.containing der T).write (f x) := by
  simp [h.encode, Ty.write, Ty.encode, Option.map_eq_bind]

def algorithm : Rfc8410.Algorithm → Algorithm
  | .X25519 => .X25519 | .X448 => .X448 | .Ed25519 => .Ed25519 | .Ed448 => .Ed448

def key : (a : Rfc8410.Algorithm) → Vector Byte a.size → Key (algorithm a)
  | .X25519 | .X448 | .Ed25519 | .Ed448 => id

def bridge : Bridge Rfc8410.Algorithm Algorithm.type (fun a => .containing false (CurvePrivateKey a))
    fun a => octetsInBits.sized a.size where
  i := algorithm
  k := key
  p := key
  onto := ⟨fun
      | .X25519 => ⟨.X25519, rfl⟩ | .X448 => ⟨.X448, rfl⟩ | .Ed25519 => ⟨.Ed25519, rfl⟩
      | .Ed448 => ⟨.Ed448, rfl⟩,
    fun a => by cases a <;> exact ⟨Function.surjective_id, Function.surjective_id⟩⟩
  algorithm a := by refine .trans ?_ (absent ..); cases a <;> rfl
  «private» a x := by cases a <;> exact containing (sized _) _ x
  «public» a x := by cases a <;> rfl

theorem publicKey (x : Bytes) : (X690.decode x >>= Pkix.SubjectPublicKeyInfo.publicKey _).map bridge.publicKey =
    PublicKey.decode x := bridge.decode_publicKey valid_types.1 x

theorem privateKey (x : Bytes) (X) : X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage _ = some X ↔
    ∃ k, bridge.package? X = some k ∧ PrivateKey.decode x = some k := bridge.decode_package valid_types.2.2.2 x X

theorem derive (a k) : key a (Rfc8410.publicKey a k) = derive _ (key a k) := by cases a <;> rfl

theorem keyUsage (a cA crl u) : (Rfc8410.keyUsage a cA u ↔ Published (algorithm a) cA (usage u)) ∧
    (Rfc8410.Rfc9295.keyUsage a cA crl u ↔ Permitted (algorithm a) ⟨cA, crl⟩ (usage u)) ∧
    (u.hasOnly (KeyFormat.pk a).keyUsage ↔ Within (usage u) (certKeyUsage (algorithm a))) := by
  revert u; rw [Pkix.KeyUsage.forall]; cases a <;> decide +revert +kernel

theorem consistent {x X} (h : X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage _ = some X) :
    Rfc8410.consistent X = (acceptPrivate false x).isOk := by
  obtain ⟨k, hk, d⟩ := (privateKey x X).1 h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  have inj (a) : Function.Injective (key a) := by cases a <;> exact Function.injective_id
  obtain ⟨a, k, _, _ | p⟩ := X <;> simp [acceptPrivate, d, Rfc8410.consistent, bridge, ← derive, (inj _).eq_iff]
  · rfl
  · split <;> simp [Except.isOk, Except.toBool, *]

theorem masked (a k) : Rfc8410.masked a k ↔ Masked _ (key a k) := by
  cases a
  · exact decide_eq_true_iff.trans (masked_iff.1 k).symm
  · exact decide_eq_true_iff.trans (masked_iff.2 k).symm
  all_goals exact ⟨fun _ => trivial, fun _ => rfl⟩

theorem wellFormed (a A) : Rfc8410.wellFormed ⟨a, A⟩ = wellFormed _ (key a A) := by cases a <;> rfl

theorem write_signer (a : {a : Algorithm // a.Signs}) :
    (Algorithm.type.such _).write a = anyAlgorithm.write (a.val.id, none) := write_bare ..

theorem sign (X : KeyPackage Rfc8410.Algorithm) {v e} (h : image v = some e) : (Rfc8410.sign X v).bind X690.encode =
    if s : (algorithm X.algorithm).Signs then issue ⟨_, s⟩ (key _ X.privateKey) e else none := by
  have := certificate (n := fun a => 2 * a.val.size) write_signer h
  obtain ⟨a, k, _, _⟩ := X
  cases a <;> cases hM : e.octets <;>
    simp [Rfc8410.sign, encode, h, hM, algorithm, issue, Rfc8410Second.sign, key, Algorithm.Signs]
  · split
    · exact this ⟨.Ed25519, .inl rfl⟩ _
    · rfl
  · exact this ⟨.Ed448, .inr rfl⟩ _

theorem verify (e) (P : Pkix.PublicKey Rfc8410.Algorithm) {S : SIGNED} {x} (h : X690.encode S = some x) :
    Rfc8410.verify e P S = issuedBy e (bridge.publicKey P) x := by
  have := parts (n := fun a => 2 * a.val.size) (by unfold Algorithm.type; valid) write_signer h
  have takes (a : Rfc8410.Algorithm) : Pkix.takes [Rfc8410.sa_Ed25519, Rfc8410.sa_Ed448] S.algorithmIdentifier
      (Pkix.absent (KeyFormat.pk a).id) =
        ((algorithm a).Signs ∧ S.algorithmIdentifier = Pkix.absent (arcs (algorithm a).id) :) := by
    have (o : X690.OID) : Pkix.absent o = ⟨o, none⟩ := rfl
    cases a <;> simp +decide [Pkix.takes, Rfc8410.sa_Ed25519, Rfc8410.sa_Ed448, algorithm] <;> rfl
  obtain ⟨a, A⟩ := P
  simp only [Rfc8410.verify, Pkix.PublicKey.subjectPublicKeyInfo, takes, issuedBy, EdCertificate, this]
  cases a <;> simp [bridge, Bridge.publicKey, algorithm, key, Algorithm.Signs, Id.run, pure] <;> (try split) <;>
    (try cases S.toBeSigned.encode) <;> simp [Rfc8410Second.verify, *] <;> cases Pkix.octets _ S.signature <;> simp
  rfl

end Agree
end Standards.Rfc8410Second
