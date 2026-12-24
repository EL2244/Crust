import Standards.Rfc9909Second
import Theorems.Rfc9881Second
import Theorems.Rfc9909

/-! The types of the second text of RFC 9909 have one encoding for each value, and the two texts agree. -/
namespace Standards.Rfc9909Second
open X690Second X690Second.Mathematics X690Second.Agree Rfc5480Second.Agree Rfc8410Second.Agree Fips205
open Rfc5480Second hiding PublicKey Algorithm
open Rfc8410Second hiding PublicKey PrivateKey Signature Algorithm
open X690 (Value value)
open Pkix (KeyFormat KeyPackage SIGNED)

theorem valid_types : Valid PublicKeyInfo ∧ Valid SlhDsaCertificate ∧ Valid PrivateKeyInfo :=
  ⟨by unfold PublicKeyInfo Algorithm.type rawPublic elements; valid,
    valid_certificate (by unfold Algorithm.type; valid) (by valid),
    valid_package (by unfold Algorithm.type; valid) (by unfold rawPrivate elements; valid)
      (by unfold rawPublic elements; valid)⟩

/-- 5, 7: the strings are those of FIPS 205. -/
theorem write_keys (a : Algorithm) : letI := a.parameters
    (∀ T PK, (rawPublic T a).write PK = T.write PK.bytes) ∧
      ∀ SK, (rawPrivate a).write SK = Ty.octetString.write SK.bytes := by
  simp [rawPublic, rawPrivate, elements, Ty.as, Ty.sized, PublicKey.bytes, PrivateKey.bytes, Vector.flatten,
    Vector.toList_cast, Vector.toList_toArray]

namespace Agree

def combination (prehash : Bool) : Rfc9909.Combination → Algorithm
  | .sha2_128s => ⟨prehash, false, 0, false⟩ | .sha2_128f => ⟨prehash, false, 0, true⟩
  | .sha2_192s => ⟨prehash, false, 1, false⟩ | .sha2_192f => ⟨prehash, false, 1, true⟩
  | .sha2_256s => ⟨prehash, false, 2, false⟩ | .sha2_256f => ⟨prehash, false, 2, true⟩
  | .shake_128s => ⟨prehash, true, 0, false⟩ | .shake_128f => ⟨prehash, true, 0, true⟩
  | .shake_192s => ⟨prehash, true, 1, false⟩ | .shake_192f => ⟨prehash, true, 1, true⟩
  | .shake_256s => ⟨prehash, true, 2, false⟩ | .shake_256f => ⟨prehash, true, 2, true⟩

def algorithm : Rfc9909.Algorithm → Algorithm
  | .pure c => combination false c
  | .hash c => combination true c

theorem identifier (a : Rfc9909.Algorithm) : a.id = arcs (algorithm a).id := by rcases a with c | c <;> cases c <;> rfl

theorem parameters (a : Rfc9909.Algorithm) : a.parameters = (algorithm a).parameters := by
  rcases a with c | c <;> cases c <;> rfl

theorem preHash (c : Rfc9909.Combination) : c.preHash = (combination true c).hash := by cases c <;> rfl

/-- A value of a type that depends on the parameter set. -/
def along {F : ParameterSet → Type} (a : Rfc9909.Algorithm) (x : F a.parameters) : F (algorithm a).parameters :=
  parameters a ▸ x

def halves [ParameterSet] (x : 𝔹 (2 * n)) : PublicKey := ⟨slice x 0 n, slice x n (2 * n)⟩

theorem check [ParameterSet] (x : 𝔹 (2 * n)) : PublicKeyCheck x = some (halves x) ∧ (halves x).bytes = x := by
  have : PublicKeyCheck x = some (halves x) := by
    have : ∀ p, first (2 * n) x.toList p = x := by simp [← Vector.toList_inj, List.take_of_length_le]
    simp [PublicKeyCheck, halves, this]
  exact ⟨this, Vector.toList_inj.1 ((PublicKeyCheck_eq_some ..).1 this).symm⟩

def bridge : Bridge Rfc9909.Algorithm Algorithm.type rawPrivate (rawPublic octetsInBits) where
  i := algorithm
  k a := along (F := (@PrivateKey ·)) a
  p a x := along (F := (@PublicKey ·)) a (@halves a.parameters x)
  onto := by
    refine ⟨fun b => ?_, fun a => ?_⟩
    · have : ∀ b ∈ Algorithm.all, ∃ a ∈ KeyFormat.set, algorithm a = b := by decide
      exact (this b (by obtain ⟨a, b, c, d⟩ := b; revert a b c d; decide)).imp fun _ => And.right
    · have onto {P : ParameterSet} (PK : PublicKey) : ∃ x, halves x = PK :=
        ⟨PK.bytes, Option.some.inj ((check _).1.symm.trans ((PublicKeyCheck_eq_some ..).2 rfl))⟩
      rcases a with c | c <;> cases c <;> exact ⟨Function.surjective_id, onto⟩
  algorithm a := by refine .trans ?_ (absent ..); rw [← identifier]; rfl
  «private» a x := by rw [(write_keys _).2]; rcases a with c | c <;> cases c <;> rfl
  «public» a x := by
    rw [(write_keys _).1]; nth_rw 1 [← (@check a.parameters x).2]; rcases a with c | c <;> cases c <;> rfl

theorem publicKey (x : Bytes) : (X690.decode x >>= Pkix.SubjectPublicKeyInfo.publicKey _).map bridge.publicKey =
    PublicKeyInfo.decode x := bridge.decode_publicKey valid_types.1 x

theorem privateKey (x : Bytes) (X) : X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage _ = some X ↔
    ∃ k, bridge.package? X = some k ∧ PrivateKeyInfo.decode x = some k := bridge.decode_package valid_types.2.2 x X

theorem keyUsage (cA u) : Rfc9909.keyUsage cA u ↔ Permitted cA (usage u) := (Rfc9881Second.Agree.keyUsage cA u).1

theorem raw (a : Rfc9909.Algorithm) (M : Bytes) :
    (∀ SK v, (@Rfc9909.Algorithm.sign a.parameters M SK v a).map (along (F := (@Signature ·)) a) =
      sign _ (along (F := (@PrivateKey ·)) a SK) M (along (F := fun P => Variant P.n) a v)) ∧
    ∀ PK σ, @Rfc9909.Algorithm.verify a.parameters M σ.toList PK a =
      verify _ (along (F := (@PublicKey ·)) a PK) M (along (F := (@Signature ·)) a σ) := by
  rcases a with c | c <;> cases c <;> exact ⟨fun _ _ => Option.map_id', fun _ _ => rfl⟩

theorem toList_along (a : Rfc9909.Algorithm) (σ) : (along (F := (@Signature ·)) a σ).toList = σ.toList := by
  rcases a with c | c <;> cases c <;> rfl

theorem sign (X : KeyPackage Rfc9909.Algorithm) {v e} (variant) (h : image v = some e) :
    (Rfc9909.sign X v variant).bind X690.encode =
      issue _ (bridge.k _ X.privateKey) e (along (F := fun P => Variant P.n) _ variant) := by
  have : ∀ a σ, _ = SlhDsaCertificate.encode ⟨e, a, σ⟩ := certificate (write_bare Algorithm.all Algorithm.id _) h
  simp only [Rfc9909.sign, issue, bridge, encode, h, ← (raw ..).1, ← this, ← identifier, bind, pure, Option.bind_some,
    Option.bind_assoc, Option.bind_map, Function.comp_def, toList_along]
  rfl

theorem verify (P : Pkix.PublicKey Rfc9909.Algorithm) {S : SIGNED} {x} (h : X690.encode S = some x) :
    Rfc9909.verify P S = issuedBy (bridge.publicKey P) x := by
  have : ∀ a, (SlhDsaCertificate.decode x).bind (·.parts a) = _ :=
    parts (by valid) (write_bare Algorithm.all Algorithm.id _) h
  have takes (a : Rfc9909.Algorithm) : Pkix.takes Rfc9909.SignatureAlgorithms S.algorithmIdentifier
      (Pkix.absent a.id) = (S.algorithmIdentifier = Pkix.absent a.id :) := by
    rw [Pkix.takes, decide_eq_true_eq]
    simp only [Rfc9909.SignatureAlgorithms, Rfc9909.Algorithm.sa, Rfc9909.Algorithm.pk, List.mem_map]
    exact propext ⟨by rintro ⟨_, ⟨b, -, rfl⟩, e, _, h, e'⟩; simp at h; rw [e, e', h],
      fun e => ⟨_, ⟨a, Pkix.LawfulFormat.mem_set a, rfl⟩, e, _, .head _, rfl⟩⟩
  have wrong [ParameterSet] (a : Rfc9909.Algorithm) (M SIG PK)
      (h : SIG.length ≠ (1 + k * (1 + Parameters.a) + Parameters.h + d * len) * n) :
      a.verify M SIG PK = false := by
    cases a <;> simp [Rfc9909.Algorithm.verify, slh_verify, hash_slh_verify, slh_verify_internal, h]
  obtain ⟨a, A⟩ := P
  simp only [Rfc9909.verify, issuedBy, this, bridge, Bridge.publicKey, ← identifier, (@check a.parameters A).1]
  simp only [Pkix.PublicKey.subjectPublicKeyInfo, KeyFormat.pk, Rfc9909.Algorithm.pk, takes, Id.run, pure]
  split_ifs <;> rcases S.toBeSigned.encode with _ | M <;> try rfl
  dsimp only [Option.bind_some]
  have onto (τ) : ∃ σ, along (F := (@Signature ·)) a σ = τ := by rcases a with c | c <;> cases c <;> exact ⟨τ, rfl⟩
  rcases e : (Pkix.octets _ S.signature : Option (algorithm a).Signature) with _ | τ
  · rcases e' : Pkix.octets (S.signature.length / 8) S.signature with _ | SIG
    · rfl
    refine @wrong a.parameters _ _ _ _ fun l => ?_
    rw [parameters a] at l
    cases e.symm.trans (Pkix.octets_eq_some.2 (show bitsOfBytesMsb (Vector.mk SIG.toList.toArray l).toList = _ from
      (Pkix.octets_eq_some.1 e' :)))
  · obtain ⟨σ, rfl⟩ := onto τ
    obtain ⟨SIG, h₁, h₂⟩ :
        ∃ SIG, Pkix.octets (S.signature.length / 8) S.signature = some SIG ∧ SIG.toList = σ.toList := by
      rw [← Pkix.octets_eq_some.1 e, toList_along]; exact Pkix.octets_div _
    simp only [h₁]
    exact h₂ ▸ (raw ..).2 ..

end Agree
end Standards.Rfc9909Second
