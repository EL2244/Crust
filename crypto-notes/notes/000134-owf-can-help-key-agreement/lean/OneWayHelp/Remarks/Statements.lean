import OneWayHelp.Definitions.Helper

/-!
# Five remarks: the statements

The further primitives and types of reduction that they mention are defined here. The main theorems do not depend on
this file.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {ℓ m : ℕ}

/-! ## One-way functions with any output length -/

instance : Oracle (Str ℓ → List Bool) := ⟨id⟩
instance : Oracle (List Bool → Str ℓ) := ⟨id⟩

/-- One-way functions whose values are arbitrary strings. -/
abbrev AnyLengthOWF (s : Security) : Primitive where
  Candidate := ∀ ℓ, Str ℓ → List Bool
  Implements _ := True
  Adversary ℓ := List Bool → Str ℓ
  Breaks f A d := s.Violated (fun ℓ => (A ℓ).ex (inverts (f ℓ))) d

/-- **Section 7.1.** Parts (b) and (c) of Theorem 5.1 hold for functions with any output length. -/
def SeparationsHoldForAnyOutputLength : Prop :=
  (∀ s, ¬ParameterAwareFullyBlackBox (AnyLengthOWF s) helper) ∧
    ¬ForallExistsSemiBlackBox (AnyLengthOWF .ordinary) helper

/-! ## Time bounds that depend on the oracle -/

/-- The construction may depend on the implementation, and the machine of the proof on the implementation and the
adversary. A machine whose polynomial time bound depends on its oracle is covered: fix the oracle and add a clock. -/
def ForallExistsFullyBlackBox (P Q : Primitive) : Prop :=
  ∀ x, Q.Implements x → ∃ C, BlackBox C ∧ P.Implements (C x) ∧
    ∀ d A, P.Breaks (C x) (fun n => .pure (A n)) d →
      ∃ S : Q.Candidate × (∀ n, P.Adversary n) → ∀ n, Law (Q.Adversary n), BlackBoxPPT S ∧ ∃ d', Q.Breaks x (S (x, A)) d'

/-- **Section 7.** Part (b) of Theorem 5.1 holds if time bounds may depend on the oracle. (In part (c) the machines
already depend on it, and those of part (a) have one bound.) -/
def SeparationHoldsForAnyTimeBound : Prop :=
  ∀ s, ¬ForallExistsFullyBlackBox (OWF s) helper ∧ ∀ ε, AgreementInRange ε → ¬ForallExistsFullyBlackBox (KA ε s) helper

/-! ## Primitives whose security is not a game -/

/-- **Remark 7.7.** Among arbitrary primitives, the semi-black-box forms of the conjecture fail for an empty reason, also
with infinitely-often security: some primitive is never secure beside a one-way function, though it can be secure alone.
The helper is not of this kind (`BothCanBeSecure`). -/
def ArbitraryPrimitivesHelpVacuously : Prop :=
  ∀ s ε, AgreementInRange ε → ∃ Z : Primitive, (∃ x, Z.Implements x ∧ PolyTime (ask x)) ∧
    (∀ x, ¬((OWF s).joint Z).SecureRelativeTo x x) ∧
    SemiBlackBox (KA ε s) ((OWF s).joint Z) ∧ ¬ForallExistsSemiBlackBox (KA ε s) Z

/-! ## Collision-resistant hash functions -/

/-- A family of functions that halve their input. A key has `m` bits, and is generated from `m` secret coins. -/
structure HashFamily (ℓ m : ℕ) where
  gen : Str m → Str m
  hash : Str m × Str (2 * ℓ) → Str ℓ

instance : Oracle (HashFamily ℓ m) := ⟨fun H => Sum.map H.gen H.hash⟩
instance : Oracle (Str m → Str ℓ × Str ℓ) := ⟨id⟩

/-- The probability that `A`, given a random key, finds a collision. -/
def HashFamily.collides (H : HashFamily ℓ m) (A : Str m → Str (2 * ℓ) × Str (2 * ℓ)) : ℝ :=
  (law H.gen).pr fun k => (A k).1 ≠ (A k).2 ∧ H.hash (k, (A k).1) = H.hash (k, (A k).2)

/-- Collision-resistant hash functions with keys of `ℓᶜ` bits. -/
abbrev CRHF (c : ℕ) : Primitive where
  Candidate := ∀ ℓ, HashFamily ℓ (ℓ ^ c)
  Implements _ := True
  Adversary ℓ := Str (ℓ ^ c) → Str (2 * ℓ) × Str (2 * ℓ)
  Breaks H A d := Security.ordinary.Violated (fun ℓ => (A ℓ).ex (H ℓ).collides) d

/-- **Section 5.** Collision-resistant hash functions are not useless for key agreement either. This answers another
question of Couteau, Farshim and Mahmoody, for the same types of reduction as Corollary 7.6(a). -/
def HashFunctionsAreNotUseless : Prop :=
  ∀ c ε, AgreementInRange ε → ∀ 𝒵 : Set Primitive, helper ∈ 𝒵 →
    ∀ X ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
      ∀ Y ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
        ¬Useless X Y (CRHF c) (KA ε .ordinary) 𝒵

/-! ## Injective trapdoor functions -/

/-- A family of functions on `ℓ` bits. Trapdoors, descriptions and values have `m` bits. -/
structure Trapdoor (ℓ m : ℕ) where
  /-- The description of a function, from the coins that serve as its trapdoor. -/
  gen : Str m → Str m
  /-- The value, given the description and the input. -/
  eval : Str m × Str ℓ → Str m
  /-- The input, given the trapdoor and the value. -/
  invert : Str m × Str m → Str ℓ

instance : Oracle (Trapdoor ℓ m) := ⟨fun T => Sum.map T.gen (Sum.map T.eval T.invert)⟩
instance : Oracle (Str m × Str m → Str ℓ) := ⟨id⟩

/-- The probability that `A`, given a random description and the value at a random input, finds that input. -/
def Trapdoor.inverted (T : Trapdoor ℓ m) (A : Str m × Str m → Str ℓ) : ℝ :=
  (law T.gen).ex fun g => (unif (Str ℓ)).pr fun v => A (g, T.eval (g, v)) = v

/-- Injective trapdoor functions with descriptions and values of `ℓᶜ` bits. -/
abbrev TDF (c : ℕ) : Primitive where
  Candidate := ∀ ℓ, Trapdoor ℓ (ℓ ^ c)
  Implements T := ∀ ℓ t v, (T ℓ).invert (t, (T ℓ).eval ((T ℓ).gen t, v)) = v
  Adversary ℓ := Str (ℓ ^ c) × Str (ℓ ^ c) → Str ℓ
  Breaks T A d := Security.ordinary.Violated (fun ℓ => (A ℓ).ex (T ℓ).inverted) d

/-- There is a fully black-box reduction of `P` to `Q` in the strict sense of Definition 7.2, with one machine and one
time bound for all adversaries. -/
def FullyBlackBox (P Q : Primitive) : Prop :=
  ∃ C, IsConstruction P Q C ∧ ∃ S : Q.Candidate × (∀ n, P.Adversary n) → ∀ n, Law (Q.Adversary n), BlackBoxPPT S ∧
    ∀ d x A, Q.Implements x → P.Breaks (C x) (fun n => .pure (A n)) d → ∃ d', Q.Breaks x (S (x, A)) d'

/-- **Remark 8.3.** The helper can be built from injective trapdoor functions. (With `c = 0` there are none.) -/
def TrapdoorFunctionsGiveHelper : Prop := ∀ c, 0 < c → FullyBlackBox helper (TDF c) ∧ SemiBlackBox helper (TDF c)

end OneWayHelp
