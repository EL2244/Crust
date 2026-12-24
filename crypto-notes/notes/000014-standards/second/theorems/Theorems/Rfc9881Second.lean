import Standards.Rfc9881
import Standards.Rfc9881Second
import Theorems.Rfc8410Second
import Theorems.Rfc9881

/-! The types of the second text of RFC 9881 have one encoding for each value, and the two texts agree. -/
namespace Standards.Rfc9881Second
open X690Second X690Second.Mathematics X690Second.Agree Rfc5480Second.Agree Rfc8410Second.Agree Fips204
open Rfc5480Second hiding PublicKey
open Rfc8410Second hiding PublicKey PrivateKey Signature
open X690 (Value value)
open Pkix (KeyFormat KeyPackage SIGNED SeedOrExpanded)

theorem valid_stored (s n : ℕ) : Valid (Stored.type s n) := by unfold Stored.type; valid

theorem valid_types : Valid PublicKeyInfo ∧ Valid MlDsaCertificate ∧ Valid PrivateKeyInfo :=
  ⟨by unfold PublicKeyInfo Level.type; valid, valid_certificate (by unfold Level.type; valid) (by valid),
    valid_package (by unfold Level.type; valid) (fun _ => valid_stored ..) (by valid)⟩

/-- 6: the first octet tells the form. -/
theorem head_stored {s n} {k : Stored s n} {x} (h : (Stored.type s n).encode k = some x) :
    x.head? = some (match k with | .seed _ => 0x80 | .expandedKey _ => 0x04 | .both .. => 0x30) := by
  cases k <;> simp [Ty.encode, Stored.type, Ty.as, Ty.pair, Ty.sized, Ty.write, Encoding.octets,
    Option.bind_eq_some_iff, X690Second.identifier, Class.code, Form.code] at h <;> grind

namespace Agree

def stored {s n : ℕ} : SeedOrExpanded s n → Stored s n
  | .seed ξ => .seed ξ
  | .expandedKey sk => .expandedKey sk
  | .both ξ sk => .both ξ sk

theorem stored_onto {s n : ℕ} : (stored (s := s) (n := n)).Surjective
  | .seed ξ => ⟨.seed ξ, rfl⟩
  | .expandedKey sk => ⟨.expandedKey sk, rfl⟩
  | .both ξ sk => ⟨.both ξ sk, rfl⟩

theorem seedOrExpanded (s n : ℕ) : Same (Stored.type s n) (some ∘ stored) := fun k => by
  cases k <;> simp [value, stored, Stored.type, Ty.as, Ty.pair, Ty.sized, Ty.write, Components.write]

def level : Rfc9881.Algorithm → Level
  | .ml_dsa_44 => .mlDsa44 | .ml_dsa_65 => .mlDsa65 | .ml_dsa_87 => .mlDsa87

theorem parameters (a : Rfc9881.Algorithm) : a.parameters = (level a).parameters := by cases a <;> rfl

/-- A value of a type that depends on the parameter set. -/
def along {F : ParameterSet → Type} {P Q : ParameterSet} (h : P = Q) (x : F P) : F Q := h ▸ x

def bridge : Bridge Rfc9881.Algorithm Level.type (κ := Level.Private) (π := Level.Public)
    (fun _ => .containing true (Stored.type ..)) fun _ => octetsInBits.sized _ where
  i := level
  k | .ml_dsa_44 | .ml_dsa_65 | .ml_dsa_87 => stored
  p a := along (F := (@PublicKey ·)) (parameters a)
  onto := ⟨fun | .mlDsa44 => ⟨.ml_dsa_44, rfl⟩ | .mlDsa65 => ⟨.ml_dsa_65, rfl⟩ | .mlDsa87 => ⟨.ml_dsa_87, rfl⟩,
    fun a => by cases a <;> exact ⟨stored_onto, Function.surjective_id⟩⟩
  algorithm a := by refine .trans ?_ (absent ..); cases a <;> rfl
  «private» a x := by cases a <;> exact containing (seedOrExpanded _ _) _ x
  «public» a x := by cases a <;> rfl

theorem publicKey (x : Bytes) : (X690.decode x >>= Pkix.SubjectPublicKeyInfo.publicKey _).map bridge.publicKey =
    PublicKeyInfo.decode x := bridge.decode_publicKey valid_types.1 x

theorem privateKey (x : Bytes) (X) : X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage _ = some X ↔
    ∃ k, bridge.package? X = some k ∧ PrivateKeyInfo.decode x = some k := bridge.decode_package valid_types.2.2 x X

theorem rawKeys : Same (α := Rfc9881.ML_DSA_44_PublicKey) Level.mlDsa44.publicKey some ∧
    Same (α := Rfc9881.ML_DSA_65_PublicKey) Level.mlDsa65.publicKey some ∧
    Same (α := Rfc9881.ML_DSA_87_PublicKey) Level.mlDsa87.publicKey some := ⟨sized _, sized _, sized _⟩

theorem keyUsage (cA u) : (Rfc9881.keyUsage cA u ↔ Permitted cA (usage u)) ∧
    ∀ a : Rfc9881.Algorithm, u.hasOnly (KeyFormat.pk a).keyUsage ↔ Within (usage u) signing := by
  refine ⟨?_, fun a => ?_⟩ <;> revert u <;> rw [Pkix.KeyUsage.forall]
  · decide +revert +kernel
  · cases a <;> decide +kernel

section
variable [ParameterSet]

theorem regenerate (sk) : Rfc9881.regenerate sk = (publicOf sk).map (·.toOption) := by
  simp only [Rfc9881.regenerate, publicOf, implied]
  cases ExpandA (skDecode sk).1 <;> simp; grind [Except.toOption]

theorem Computeμ (pk M ctx) : Rfc9881.Computeμ pk M ctx.val = Computeμ pk M ctx := by
  have byte (n) (h : n < 2 ^ 8) : (IntegerToBytes n 1).toList = [.ofNatLT n h] := by
    rw [IntegerToBytes_eq]; revert h; simp +contextual [bytesLE, Vector.ofFn, ← BitVec.toNat_inj, Nat.mod_eq_of_lt]
  have := ctx.2
  simp [Rfc9881.Computeμ, Rfc9881Second.Computeμ, BytesToBits_eq, byte 0 (by decide), byte ctx.val.length (by omega)]

theorem Signμ_internal (sk rnd) : (∀ M, Rfc9881.Signμ_internal sk false M rnd = Signμ_internal sk (.message M) rnd) ∧
    ∀ μ, Rfc9881.Signμ_internal sk true μ rnd = Signμ_internal sk (.external μ) rnd :=
  ⟨fun _ => by simp [Rfc9881.Signμ_internal, Rfc9881Second.Signμ_internal, Input.μ, BytesToBits_eq], fun _ => rfl⟩

theorem Signμ (sk μ rnd) : Rfc9881.Signμ sk μ rnd = (Signμ sk μ rnd).map (·.toOption) := by
  unfold Rfc9881.Signμ Rfc9881Second.Signμ
  by_cases h : μ.length = 64 <;> cases rnd <;> simp [h, (Signμ_internal ..).2, Except.toOption, Option.map_eq_bind,
    Option.bind_assoc]

end

/-- A key with a seed is expanded alike. For an expanded key alone, the second text adds the checks of C.4. -/
theorem expand (l : Level) (k : SeedOrExpanded 32 l.expandedSize) :
    (pairOf true l (stored k)).map (·.toOption.map (·.2)) = match k with
      | .expandedKey sk => (@Rfc9881.regenerate l.parameters sk).map (·.map fun _ => sk)
      | k => @Rfc9881.expand l.parameters k := by
  cases k <;> simp [pairOf, stored, Rfc9881.expand, Rfc9881Second.expand, regenerate, Option.map_eq_bind,
    Option.bind_assoc, Except.toOption]
  all_goals congr; ext1 a; grind [Except.map]

theorem generate (l : Level) (ξ) : @Rfc9881.KeyGen l.parameters ξ = generate l ξ := by
  cases ξ <;> simp [Rfc9881.KeyGen, Rfc9881Second.generate, Rfc9881Second.expand, Option.map_eq_bind]

theorem consistent {x X} (h : X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage _ = some X) :
    Rfc9881.consistent X = (accept true x).map (·.isOk) := by
  obtain ⟨k, hk, d⟩ := (privateKey x X).1 h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  have core (l : Level) (k) (p : Option l.Public) (a : Option _)
      (d : PrivateKeyInfo.decode x = some ⟨l, stored k, a, p⟩) :
      (accept true x).map (·.isOk) = (@Rfc9881.expand l.parameters k).bind (·.elim (some false) fun sk =>
        (@Rfc9881.regenerate l.parameters sk).map (·.any fun pk => p.all (· = pk))) := by
    let _ := l.parameters
    have ok (b : Bool) (y : (l : Level) × (l.Public × l.Expanded)) :
        (if b then Except.ok y else .error Refusal.publicKey).isOk = b := by cases b <;> rfl
    cases k <;> simp only [accept, d, pairOf, stored, Rfc9881.expand, Rfc9881Second.expand, ↓reduceIte]
    case expandedKey sk =>
      rw [Option.bind_some, Option.elim, regenerate]
      rcases publicOf sk with _ | _ | _ <;> first | rfl | exact congrArg some (ok ..)
    all_goals rcases e : ML_DSA.KeyGen_internal _ with _ | ⟨pk, sk⟩ <;> try rfl
    · simpa [Rfc9881.regenerate_KeyGen e, Except.bind] using ok ..
    · rename_i sk'
      by_cases h : sk = sk'
      · subst h; simpa [Rfc9881.regenerate_KeyGen e, Except.bind] using ok ..
      · simp [h, Except.bind, Except.isOk, Except.toBool]
  obtain ⟨a, k, _, p⟩ := X
  have : Rfc9881.consistent ⟨a, k, ‹_›, p⟩ = (@Rfc9881.expand a.parameters k).bind (·.elim (some false) fun sk =>
      (@Rfc9881.regenerate a.parameters sk).map (·.any fun pk => p.all (· = pk))) := by
    simp only [Rfc9881.consistent]
    rcases @Rfc9881.expand a.parameters k with _ | _ | sk <;> try rfl
    simp only [bind, Option.bind_some, Option.elim]
    rcases @Rfc9881.regenerate a.parameters sk with _ | _ | _ <;> rfl
  rw [this]; have := core (level a)
  cases a <;> exact (this k p _ (d.trans (by cases p <;> rfl))).symm

theorem along_eq {P Q : ParameterSet} (h : P = Q) (M : Bits) :
    (∀ sk rnd, (@ML_DSA.Sign Q _ (along (F := (@PrivateKey ·)) h sk) M [] rnd).map (·.map (·.toList)) =
      (@ML_DSA.Sign P _ sk M [] rnd).map (·.map (·.toList))) ∧
    ∀ pk s, (Pkix.octets _ s).elim (some false) (@ML_DSA.Verify Q _ (along (F := (@PublicKey ·)) h pk) M · []) =
      (Pkix.octets _ s).elim (some false) (@ML_DSA.Verify P _ pk M · []) := by
  subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem sign (X : KeyPackage Rfc9881.Algorithm) {v e sk} (rnd) (h : image v = some e) (he : e.octets.isSome)
    (hk : @Rfc9881.expand X.algorithm.parameters X.privateKey = some (some sk)) :
    (Rfc9881.sign X v rnd).map (·.bind X690.encode) =
      (issue _ (along (F := (@PrivateKey ·)) (parameters _) sk) e rnd).map (·.toOption) := by
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 he
  have cert : ∀ l σ, _ = MlDsaCertificate.encode ⟨e, l, σ⟩ := certificate (write_bare Level.all Level.id _) h
  let f (l : Level) (σ : Bytes) := X690.encode (SIGNED.mk v (Pkix.absent (arcs l.id)) (bitsOfBytesMsb σ))
  have core (l : Level) (sk : l.Expanded) : (issue l sk e rnd).map (·.toOption) =
      ((@ML_DSA.Sign l.parameters _ sk (BytesToBits M) [] rnd).map (·.map (·.toList))).map (·.bind (f l)) := by
    simp only [issue, hM, Option.map_map]; congr 1; ext1 σ
    rcases σ with _ | σ
    · rfl
    simp only [Function.comp, Option.bind_some, Option.map_some, f, cert]; split <;> simp [*, Except.toOption]
  have id : X.identifier = Pkix.absent (arcs (level X.algorithm).id) := by obtain ⟨_ | _ | _, _⟩ := X <;> rfl
  rw [core, (along_eq ..).1]
  simp only [Rfc9881.sign, encode, h, hM, hk, Option.bind_some, bind, pure, id]
  rcases @ML_DSA.Sign X.algorithm.parameters .. with _ | _ | _ <;> rfl

theorem verify (P : Pkix.PublicKey Rfc9881.Algorithm) {S : SIGNED} {x} (h : X690.encode S = some x) :
    Rfc9881.verify P S = issuedBy (bridge.publicKey P) x := by
  have : ∀ l, (MlDsaCertificate.decode x).bind (·.parts l) = _ := parts (by valid) (write_bare Level.all Level.id _) h
  have takes (a : Rfc9881.Algorithm) : Pkix.takes Rfc9881.SignatureAlgorithms S.algorithmIdentifier
      (Pkix.absent (KeyFormat.pk a).id) = (S.algorithmIdentifier = Pkix.absent (arcs (level a).id) :) := by
    cases a <;> simp +decide [Pkix.takes, Rfc9881.SignatureAlgorithms, Rfc9881.sa_ml_dsa_44, Rfc9881.sa_ml_dsa_65,
      Rfc9881.sa_ml_dsa_87, level] <;> rfl
  obtain ⟨a, A⟩ := P
  simp only [Rfc9881.verify, Pkix.PublicKey.subjectPublicKeyInfo, takes, issuedBy, this, bridge, Bridge.publicKey]
  split_ifs <;> rcases S.toBeSigned.encode with _ | M <;> try rfl
  refine .trans ?_ (((along_eq (parameters a) (BytesToBits M)).2 A S.signature).symm.trans ?_) <;>
    dsimp only [Option.bind_some] <;> cases Pkix.octets _ S.signature <;> rfl

end Agree
end Standards.Rfc9881Second
