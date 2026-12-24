import Standards.Rfc9935Second
import Theorems.Rfc9881Second
import Theorems.Rfc9935

/-! The types of the second text of RFC 9935 have one encoding for each value, and the two texts agree. -/
namespace Standards.Rfc9935Second
open X690Second X690Second.Mathematics X690Second.Agree Rfc5480Second.Agree Rfc8410Second.Agree Fips203
open Rfc5480Second Rfc8410Second
open Rfc9881Second.Agree (stored stored_onto seedOrExpanded)
open Pkix (KeyFormat KeyPackage SeedOrExpanded)

theorem valid_types : Valid PublicKeyInfo ∧ Valid PrivateKeyInfo :=
  ⟨by unfold PublicKeyInfo Level.type; valid,
    valid_package (by unfold Level.type; valid) (fun _ => Rfc9881Second.valid_stored ..) (by valid)⟩

namespace Agree

def level : Rfc9935.Algorithm → Level
  | .ml_kem_512 => .mlKem512 | .ml_kem_768 => .mlKem768 | .ml_kem_1024 => .mlKem1024

theorem identifier (a : Rfc9935.Algorithm) : (KeyFormat.pk a).id = arcs (level a).id := by cases a <;> rfl

def bridge : Bridge Rfc9935.Algorithm Level.type (κ := Level.Private) (π := Level.Public)
    (fun _ => .containing true (Rfc9881Second.Stored.type ..)) fun _ => octetsInBits.sized _ where
  i := level
  k | .ml_kem_512 | .ml_kem_768 | .ml_kem_1024 => stored
  p | .ml_kem_512 | .ml_kem_768 | .ml_kem_1024 => id
  onto := ⟨fun | .mlKem512 => ⟨.ml_kem_512, rfl⟩ | .mlKem768 => ⟨.ml_kem_768, rfl⟩ | .mlKem1024 => ⟨.ml_kem_1024, rfl⟩,
    fun a => by cases a <;> exact ⟨stored_onto, Function.surjective_id⟩⟩
  algorithm a := identifier a ▸ absent ..
  «private» a x := by cases a <;> exact containing (seedOrExpanded _ _) _ x
  «public» a x := by cases a <;> rfl

theorem publicKey (x : Bytes) : (X690.decode x >>= Pkix.SubjectPublicKeyInfo.publicKey _).map bridge.publicKey =
    PublicKeyInfo.decode x := bridge.decode_publicKey valid_types.1 x

theorem privateKey (x : Bytes) (X) : X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage _ = some X ↔
    ∃ k, bridge.package? X = some k ∧ PrivateKeyInfo.decode x = some k := bridge.decode_package valid_types.2 x X

theorem rawKeys : Same (α := Rfc9935.ML_KEM_512_PublicKey) Level.mlKem512.publicKey some ∧
    Same (α := Rfc9935.ML_KEM_768_PublicKey) Level.mlKem768.publicKey some ∧
    Same (α := Rfc9935.ML_KEM_1024_PublicKey) Level.mlKem1024.publicKey some := ⟨sized _, sized _, sized _⟩

theorem keyUsage (u) : Rfc9935.keyUsage u ↔ Permitted (usage u) := by
  revert u; rw [Pkix.KeyUsage.forall]; decide +kernel

variable (l : Level)

theorem fromSeed (seed) : @Rfc9935.fromSeed l.parameters seed = expand l seed := by
  simp [Rfc9935.fromSeed, expand, slice]

theorem extract (dk) : @Rfc9935.extract l.parameters dk = extract l dk := rfl

theorem generate (d z) : @Rfc9935.KeyGen19b l.parameters d z = generate l d z := by
  have e (x y : 𝔹 32) : expand l (x ++ y) = @ML_KEM.KeyGen_internal l.parameters _ x y := by
    have : (slice (x ++ y) 0 32 : 𝔹 32) = x ∧ (slice (x ++ y) 32 64 : 𝔹 32) = y := by
      constructor <;> ext1 <;> simp [slice]
      · exact Vector.getElem_append_left ..
      · exact (Vector.getElem_append_right _ (by omega)).trans (by simp)
    simp only [← fromSeed, Rfc9935.fromSeed, this]
  cases d <;> cases z <;> simp [Rfc9935.KeyGen19b, Rfc9935Second.generate, e, Option.map_eq_bind]

theorem hashCheck (dk) : @DecapsulationKeyCheck l.parameters _ dk.toList = (hashCheck l dk).toOption.map (·.2) := by
  have first (h) : first _ dk.toList h = dk := by simp [← Vector.toList_inj, List.take_of_length_le]
  have : Hashed l dk ↔
      H (Rfc9935Second.extract l dk) = slice dk (768 * l.parameters.k + 32) (768 * l.parameters.k + 64) := by
    simp [Hashed, slice, Vector.ext_iff, Fin.forall_iff, eq_comm]
  simp only [DecapsulationKeyCheck, Rfc9935Second.hashCheck, first, this]
  simp; split <;> simp_all [Except.toOption, ← extract, Rfc9935.extract]

theorem expand (k) : @Rfc9935.expand l.parameters k = (pairOf true l (stored k)).map (·.toOption.map (·.2)) := by
  cases k <;> simp only [Rfc9935.expand, pairOf, stored, ← fromSeed, ↓reduceIte]
  · cases @Rfc9935.fromSeed l.parameters _ <;> rfl
  · rw [hashCheck]; rfl
  · rcases h : @Rfc9935.fromSeed l.parameters _ with _ | ⟨ek, dk⟩
    · rfl
    · have := @Rfc9935.hashCheck_fromSeed l.parameters _ _ _ h
      simp; split <;> simp_all [Except.toOption]

theorem extract_pairOf {check k keys} (h : pairOf check l k = some (.ok keys)) :
    keys.1 = Rfc9935Second.extract l keys.2 := by
  have seed {s keys} (h : Rfc9935Second.expand l s = some keys) : keys.1 = Rfc9935Second.extract l keys.2 :=
    (@Rfc9935.extract_fromSeed l.parameters _ _ _ (fromSeed .. ▸ h)).symm
  have hash {dk keys} (h : Rfc9935Second.hashCheck l dk = .ok keys) : keys.1 = Rfc9935Second.extract l keys.2 := by
    unfold Rfc9935Second.hashCheck at h; split at h <;> cases h; rfl
  cases k <;> simp only [pairOf] at h
  · exact seed (by simpa using h)
  · exact hash (Option.some.inj h)
  · split at h
    · obtain ⟨_, e, h⟩ := Option.map_eq_some_iff.1 h
      split at h <;> cases h; exact seed e
    · exact hash (Option.some.inj h)

theorem consistent {x X} (h : X690.decode x >>= Pkix.OneAsymmetricKey.keyPackage _ = some X) :
    Rfc9935.consistent X = (accept true x none).map (·.isOk) := by
  obtain ⟨k, hk, d⟩ := (privateKey x X).1 h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  have core (l : Level) (k) (p : Option l.Public) (a : Option _)
      (d : PrivateKeyInfo.decode x = some ⟨l, stored k, a, p⟩) :
      (accept true x none).map (·.isOk) = (@Rfc9935.expand l.parameters k).map
        (·.any fun dk => p.all (· = @Rfc9935.extract l.parameters dk)) := by
    have := @extract_pairOf l true (stored k)
    simp only [accept, d, expand]
    rcases h : pairOf true l (stored k) with _ | _ | keys <;> try rfl
    cases p <;> simp [this h, extract, Except.toOption] <;> (try split) <;> simp [*, Except.isOk, Except.toBool]
  obtain ⟨a, k, _, p⟩ := X
  have : Rfc9935.consistent ⟨a, k, ‹_›, p⟩ = (@Rfc9935.expand a.parameters k).map
      (·.any fun dk => p.all (· = @Rfc9935.extract a.parameters dk)) := by
    simp only [Rfc9935.consistent]; rcases @Rfc9935.expand a.parameters k with _ | _ | _ <;> rfl
  rw [this]; have := core (level a)
  cases a <;> exact (this k p _ (d.trans (by cases p <;> rfl))).symm

end Agree
end Standards.Rfc9935Second
