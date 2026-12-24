import PlantedXor.ChosenCiphertexts.Algorithms
import PlantedXor.ChosenCiphertexts.Wrapping
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.OneWay.Flatten

/-! # Any efficient encapsulation with tags gives a scheme on strings -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography

variable {PK SK Tag Sealed : ℕ → Type}
  [∀ n, Coded (Tag n)] [∀ n, Bits (Tag n)] [∀ n, Coded (Idx (Tag n))]
  [∀ n, Coded (Sealed n)] [∀ n, Bits (Sealed n)] [∀ n, Coded (Idx (Sealed n))]

/-- A session key of polynomial length holds the coins for a pad of `n` bits and for a key of the authenticator. -/
theorem exists_derive (hTag : PSpace enc Tag) (hSealed : PSpace enc Sealed) :
    PSample enc fun n => unif (Str n × HashKey ((Tag n × Sealed n) × Str n) (Fin n)) := by
  have positions := (show PSpace enc fun n => (Tag n × Sealed n) × Str n by ptime).idx
  have strings : PSpace enc fun n => Str n := by ptime
  exact .unif (strings.prod ((PSpace.arrow positions strings).prod strings))

variable [∀ n, Coded (PK n)] [∀ n, Bits (PK n)] [∀ n, Coded (Idx (PK n))] [∀ n, Coded (SK n)] [∀ n, Bits (SK n)]
  [∀ n, Coded (Idx (SK n))] {L : ℕ → ℕ}

/-- Keys and encapsulations are strings of polynomial length, and the three algorithms take polynomial time. -/
structure TagKEM.IsEfficient (K : ∀ n, TagKEM (PK n) (SK n) (Tag n) (Sealed n) (Str (L n))) : Prop where
  publicKeys : PSpace enc PK
  secretKeys : PSpace enc SK
  tags : PSpace enc Tag
  sealed : PSpace enc Sealed
  gen : PSample enc fun n => (K n).gen
  encap : PSample (ext enc PK) fun x => (K x.1).encap x.2
  decap : PTime (ext enc fun n => SK n × Tag n × Sealed n) fun x => (K x.1).decap x.2.1 x.2.2

theorem TagKEM.IsEfficient.views {K : ∀ n, TagKEM (PK n) (SK n) (Tag n) (Sealed n) (Str (L n))}
    (h : TagKEM.IsEfficient K) (hL : PTime enc L) : PSpace enc fun n => ((PK n × SK n) × Tag n × Sealed n) × Str (L n) :=
  ((h.publicKeys.prod h.secretKeys).prod (h.tags.prod h.sealed)).prod (by ptime)

variable [∀ n, AddCommGroup (Tag n)] [∀ n, LinearBits (Tag n)] [∀ n, DecidableEq (Tag n)] [∀ n, AddCommGroup (Sealed n)]
  [∀ n, LinearBits (Sealed n)] [∀ n, AddCommGroup (PK n)] [∀ n, LinearBits (PK n)] [∀ n, AddCommGroup (SK n)]
  [∀ n, LinearBits (SK n)]

/-- **From an encapsulation to a scheme.** It is secure against whichever attackers cannot tell the session key from a
uniform one, given the punctured secret key. -/
theorem exists_cca_scheme {K : ∀ n, TagKEM (PK n) (SK n) (Tag n) (Sealed n) (Str (L n))}
    (efficient : TagKEM.IsEfficient K) (sound : ∀ n, (K n).Sound (1 / 2 ^ n))
    (known : ∀ n, Law ((PK n × SK n) × Tag n × Sealed n))
    {derive : ∀ n, Str (L n) → Str n × HashKey ((Tag n × Sealed n) × Str n) (Fin n)} (uniform : ∀ n, law (derive n) = unif _)
    (hL : PTime enc L) (hderive : PTime (ext enc fun n => Str (L n)) fun x => derive x.1 x.2) :
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str n) (Str (c n))),
      Encryption.IsEfficient E ∧ (∀ n, (E n).Correct 0) ∧
      (Indistinguishable (fun n => (K n).view) (fun n => (known n).prod (unif _)) → Polynomially fun n => (E n).CCA) ∧
      (UniformlyIndistinguishable (fun n => (K n).view) (fun n => (known n).prod (unif _)) → UniformlyCCA E) := by
  have views := efficient.views hL
  obtain ⟨hPK, hSK, hTag, hSealed, hgen, hencap, hdecap⟩ := efficient
  have body : PSpace enc fun n => (Tag n × Sealed n) × Str n := by ptime
  obtain ⟨p, φ, -, hp, hφ, hφ', -⟩ := exists_flattening PK hPK
  obtain ⟨s, ψ, -, -, hψ, hψ', -⟩ := exists_flattening SK hSK
  obtain ⟨c, χ, -, hc, hχ, hχ', -⟩ := exists_flattening (fun n => ((Tag n × Sealed n) × Str n) × Str n) (by ptime)
  rw [efficient_iff] at hφ hφ' hψ hψ' hχ hχ'
  have hash : PTime (ext enc fun n => HashKey ((Tag n × Sealed n) × Str n) (Fin n) × (Tag n × Sealed n) × Str n)
      fun x => affineHash x.2.1 x.2.2 :=
    ptime_affineHash (body.pull _ ptree_ext).read (.fin PTime.self.weaken) PTime.var.fst PTime.var.snd
  let F (n : ℕ) : Layout _ _ _ _ _ _ _ _ n := ⟨φ n, ψ n, (χ n).symm, derive n⟩
  have simulates (n : ℕ) := (sound n).simulates (F n) (uniform n) (known n)
  have player : Player.IsEfficient fun n => (K n).player (F n) := by
    refine ⟨hp, hc, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [TagKEM.player, Layout.wrap, Layout.unwrap, F, Equiv.symm_symm]
      polytime
  refine ⟨p, s, c, fun n => (K n).encryption (F n), ⟨samplable_iff.2 ?_, ppt_iff.2 ?_, efficient_iff.2 ?_⟩,
    fun n => (sound n).encryption_correct _, cca_of_simulates simulates player views,
    uniformlyCCA_of_simulates simulates player views.bounded⟩
  all_goals
    simp only [Function.uncurry, TagKEM.encryption, Layout.wrap, Layout.unwrap, F, Equiv.symm_symm]
    polytime

end PlantedXor
