import Standards.Rfc5480Second
import Standards.Sp80056a
import Theorems.Rfc5480
import Theorems.X690Second

/-! The types of the second text of RFC 5480 have one encoding for each value, and the two texts agree. -/
namespace Standards.Rfc5480Second
open X690Second X690Second.Mathematics X690Second.Agree
open X690 (Value value)

/-- Unfolds the conditions on the tags of a type. -/
macro "valid" : tactic => `(tactic| simp +contextual [Valid, Distinct, Follows, Tagged, Ty.tags, Ty.as, Ty.pair,
  Ty.sized, Ty.such, AlgorithmIdentifier, SubjectPublicKeyInfo, anyAlgorithm, named, bare, octetsInBits])

theorem valid_types : Valid anyKey ∧ Valid PublicKey.type ∧ Valid KeyUsage ∧ Valid Algorithm.type ∧ Valid RSAPublicKey ∧
    Valid DSSParms ∧ Valid DomainParameters ∧ Valid SigValue := by
  unfold anyKey PublicKey.type KeyUsage Algorithm.type RSAPublicKey DSSParms DomainParameters ValidationParms SigValue
    ECParameters
  valid; intro a; cases a.rule <;> simp [Rule.parameters, Distinct, Valid, Follows]

/-- 2.1.1: a key is a value of the open type whose parameters are present. -/
theorem write_key (k : PublicKey) : PublicKey.type.write k =
    anyKey.write ⟨(k.use.id, Ty.objectIdentifier.write k.curve), bitsOfBytesMsb k.point⟩ := by
  have := image_any (.oid (arcs k.curve))
  simp only [image_oid, oid?_arcs, Option.bind_some] at this
  simp [PublicKey.type, anyKey, SubjectPublicKeyInfo, anyAlgorithm, AlgorithmIdentifier, Ty.as, Ty.pair, Ty.such, named,
    ECParameters, octetsInBits, Ty.write, Components.write] at this ⊢
  simp [this]

namespace Agree

def algorithm? (a : Rfc8017.AlgorithmIdentifier) : Option (Oid × Option Encoding) :=
  (oid? a.algorithm).bind fun o => (a.parameters.mapM image).map (o, ·)

theorem algorithmIdentifier : Same anyAlgorithm algorithm? := fun ⟨l, p⟩ => by
  cases p <;> cases h : oid? l <;>
    simp [value, algorithm?, h, anyAlgorithm, AlgorithmIdentifier, Ty.as, Components.write, Option.map_eq_bind]
  rename_i v _; have := image_any v; cases e : image v <;> simp_all [Components.write, Option.map_eq_bind,
    Option.bind_assoc]

theorem subjectPublicKeyInfo : Same (α := Pkix.SubjectPublicKeyInfo) anyKey
    fun I => (algorithm? I.algorithm).map (⟨·, I.subjectPublicKey⟩) := fun ⟨a, b⟩ => by
  have := algorithmIdentifier a
  change image (.sequence [value a, .bitString b]) = _
  cases h : algorithm? a <;> simp_all [anyKey, SubjectPublicKeyInfo, Ty.as, Ty.write, Components.write,
    Option.map_eq_bind, Option.bind_assoc]

theorem absent {ι : Type} (all : List ι) (id : ι → Oid) (h) (i : ι) :
    image (value (Pkix.absent (arcs (id i)))) = (bare (named all id h)).write i := by
  simp [value, Pkix.absent, bare, named, AlgorithmIdentifier, Ty.as, Ty.write, Components.write]

def use : Rfc5480.Algorithm → Use
  | .ecPublicKey => .unrestricted
  | .ecDH => .ecDH
  | .ecMQV => .ecMQV

theorem use_id (a : Rfc5480.Algorithm) : a.id = arcs (use a).id := by cases a <;> rfl

theorem namedCurves : Rfc5480.namedCurves = NamedCurve.all.map fun c => (arcs c.id, c.domain) := rfl

def key? : Rfc5480.PublicKey → Option PublicKey
  | ⟨a, .namedCurve id, X, h⟩ => (oid? id).map (⟨use a, ·, X, by simp at h ⊢; tauto⟩)

theorem key_onto (k : PublicKey) : ∃ P, key? P = some k := by
  obtain ⟨u, c, X, h⟩ := k
  obtain ⟨a, rfl⟩ : ∃ a, use a = u := by
    cases u <;> first | exact ⟨.ecPublicKey, rfl⟩ | exact ⟨.ecDH, rfl⟩ | exact ⟨.ecMQV, rfl⟩
  exact ⟨⟨a, .namedCurve (arcs c), X, by simp at h ⊢; tauto⟩, by simp [key?]⟩

theorem key : Agrees (fun P => some (value P.subjectPublicKeyInfo)) PublicKey.type key? := fun ⟨a, ⟨id⟩, X, h⟩ => by
  rw [Option.bind_some, subjectPublicKeyInfo]
  cases e : oid? id <;>
    simp [key?, e, write_key, Rfc5480.PublicKey.subjectPublicKeyInfo, algorithm?, use_id, value, Ty.write]

theorem publicKey (x : Bytes) (P) : X690.decode x >>= Rfc5480.publicKey = some P ↔
    ∃ k, key? P = some k ∧ PublicKey.type.decode x = some k :=
  key.decode valid_types.2.1 Rfc5480.decode_publicKey_iff x P

theorem lookup (o : Oid) : Rfc5480.namedCurves.lookup (arcs o) = (NamedCurve.all.find? (·.id = o)).map (·.domain) := by
  have inj (a b : Oid) : (arcs a == arcs b) = decide (b = a) := by cases a; cases b; simp [arcs]; grind
  rw [namedCurves]; induction NamedCurve.all <;> simp_all [List.lookup_cons, List.find?_cons]; grind

/-- The point that is accepted is that of the first text. -/
theorem point {x P k} (h : key? P = some k) (d : PublicKey.type.decode x = some k) :
    P.point = (accept .group x).toOption.map fun (_, ⟨c, Q⟩) => ⟨_, c.domain.2, some Q⟩ := by
  have finite := @Rfc5480.point_ne_infinity P
  obtain ⟨a, ⟨id⟩, X, _⟩ := P
  obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl := oid?_eq_some.1 e
  simp only [accept, d, Rfc5480.PublicKey.point, lookup, bind, pure] at *
  generalize NamedCurve.all.find? (·.id = o) = found at *
  cases found with
  | none => rfl
  | some c =>
    rcases e : Sec1.octetsToPoint c.domain.2.toCurve X with _ | _ | _ <;> simp_all [Except.toOption]
    exact finite rfl .rfl rfl

/-- 4: the two validations are those of SP 800-56A. -/
theorem validation {v x u c Q} (h : accept v x = .ok (u, ⟨c, Q⟩)) :
    Sp80056a.ECC.partialValidation c.domain.2 (Point.val (some Q)) = some Q ∧
      (v = .subgroup → Sp80056a.ECC.fullValidation c.domain.2 (Point.val (some Q)) = some Q) := by
  have group : accept .group x = .ok (u, ⟨c, Q⟩) ∧ (v = .subgroup → c.domain.2.mul c.domain.2.n (some Q) = none) := by
    unfold accept at *; repeat' split at h
    all_goals cases h
    simp_all
  obtain ⟨k, d⟩ : ∃ k, PublicKey.type.decode x = some k := by unfold accept at h; split at h <;> simp_all
  obtain ⟨P, hP⟩ := key_onto k
  have on := Rfc5480.point_onCurve ((point hP d).trans (by rw [group.1]; rfl))
  have back (a : c.domain.1) : Fq.ofNat? _ (Fq.val a) = some a := Fq.ofNat?_eq_some.2 rfl
  simp +contextual [Sp80056a.ECC.partialValidation, Sp80056a.ECC.fullValidation, Point.val, back, guard, on, group.2]

/-- A value of the extension as a set. The first text has the sets of named bits only. -/
def usage (u : Pkix.KeyUsage) : ℕ := natOfBitsLsb u.bits

theorem keyUsage_syntax : Same KeyUsage (some ∘ usage) ∧ ∀ n, (∃ u, usage u = n) ↔ n < 2 ^ 9 := by
  refine ⟨namedBits 9, fun n => ⟨?_, fun h => ⟨⟨bitsLsb (.ofNatLT n h)⟩, natOfBitsLsb_bitsLsb _⟩⟩⟩
  rintro ⟨u, rfl⟩; revert u; rw [Pkix.KeyUsage.forall]; decide +kernel

theorem keyUsage (a cA u) : (Rfc5480.Rfc8813.keyUsage a cA u ↔ Permitted (use a) cA (usage u)) ∧
    (Rfc5480.recommended u ↔ Recommended (usage u)) ∧ (u.conforms cA ↔ General cA (usage u)) := by
  revert u; rw [Pkix.KeyUsage.forall]; cases a <;> decide +revert +kernel

/-- 4: the tables follow the rules. -/
theorem tables : (Rfc5480.comparable.map (·.security) = [80, 112, 128, 192, 256] ∧ ∀ r ∈ Rfc5480.comparable,
      r.digests = (digests r.security).map (arcs <| Algorithm.id <| .sha ·) ∧
      r.curves.Perm ((curves r.security).map (arcs ·.id)) ∧
      strength r.least = r.security ∧ strength (r.least - 1) ≠ r.security ∧
      ∀ n ∈ r.greatest, strength n = r.security ∧ strength (n + 1) ≠ r.security) ∧
    ∀ c ∈ Rfc5480.choices, (recommended c.1).1.map (arcs <| Algorithm.id <| .sha ·) = c.2.2.1 ∧
      (recommended c.1).2.map (arcs ·.id) = c.2.2.2 := by decide +kernel

theorem parameters (a : Algorithm) (p : Option Value) : Rfc5480.parametersAllowed ⟨arcs a.id, p⟩ ↔
    ∃ v, p.toList.mapM image = a.rule.parameters.write v := by
  have null (w : Value) : image w = Ty.null.write () ↔ w = .null :=
    ⟨fun h => Value.encode_inj (X := [5, 0]) (by rw [encode, h]; rfl) rfl, by rintro rfl; rfl⟩
  have rule : Rfc5480.parametersAllowed ⟨arcs a.id, p⟩ ↔ match a.rule with
      | .null => p = some .null | .preferredAbsent => p = none ∨ p = some .null | .absent => p = none := by
    rcases a with _ | _ | d | _ | _ | _ | _ | _ | _ | d <;> (try cases d) <;>
      simp +decide only [Rfc5480.parametersAllowed, Algorithm.rule, decide_eq_true_eq, true_imp_iff, false_imp_iff,
        true_and, and_true]
  rw [rule]
  cases a.rule <;> cases p <;> simp [Rule.parameters, Components.write, ← null, Ty.write, Option.bind_eq_some_iff,
    Option.exists]

open Rfc5480 Rfc8017 in
theorem identifiers : [rsaEncryption, dsa, dhpublicnumber, keyExchangeAlgorithm].map arcs =
      [Rfc8017.rsaEncryption, id_dsa, Rfc5480.dhpublicnumber, id_keyExchangeAlgorithm] ∧
    Algorithm.all.map (arcs ·.id) = [id_md2, id_md5, md2WithRSAEncryption, md5WithRSAEncryption, sha1WithRSAEncryption,
      id_dsa_with_sha1, id_dsa_with_sha224, id_dsa_with_sha256, id_sha1, id_sha224, id_sha256, id_sha384, id_sha512,
      ecdsa_with_SHA1, ecdsa_with_SHA224, ecdsa_with_SHA256, ecdsa_with_SHA384, ecdsa_with_SHA512] := ⟨rfl, rfl⟩

theorem types :
    Same (α := Rfc5480.ECParameters) ECParameters (fun | .namedCurve id => oid? id) ∧
    Same (α := Rfc8017.PublicKey) RSAPublicKey (fun P => some (P.n, P.e)) ∧
    Same (α := Rfc5480.DSAPublicKey) DSAPublicKey (fun k => some k.y) ∧
    Same (α := Rfc5480.DHPublicKey) DHPublicKey (fun k => some k.y) ∧
    Same (α := Rfc5480.DSS_Parms) DSSParms (fun P => some ⟨P.p, P.q, P.g, ()⟩) ∧
    Same (α := Rfc5480.ValidationParms) ValidationParms (fun V => some (V.seed, V.pgenCounter)) ∧
    Same (α := Rfc5480.DomainParameters) DomainParameters
      (fun D => some ⟨D.p, D.g, D.q, D.j, D.validationParms.map fun V => (V.seed, V.pgenCounter), ()⟩) ∧
    Same (α := Rfc5480.ECDSA_Sig_Value) SigValue (fun S => some (S.r, S.s)) := by
  refine ⟨fun ⟨_⟩ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun ⟨_, _, _, j, V⟩ => ?_,
    fun _ => ?_⟩ <;> (try cases j <;> cases V) <;>
  simp [value, ECParameters, RSAPublicKey, DSAPublicKey, DHPublicKey, DSSParms, ValidationParms, DomainParameters,
    SigValue, Ty.pair, Ty.as, Ty.write, Components.write, Option.map_eq_bind, Option.bind_assoc]

end Agree
end Standards.Rfc5480Second
