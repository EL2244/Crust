import Shared.Cryptography.Definitions.Queries
import WhiteBox.Definitions.Generators

/-! # What the leakage does (Sections 3.1 and 6) -/

namespace WhiteBox
open Complexity Cryptography Generator

/-! ## Taking Alice's place -/

/-- **Section 6.1.** No generator is secure if the access pattern has only `O(log t)` bits, as it has for a constant number
of tables. -/
def FewTablesAreInsecure : Prop :=
  ∀ (s : Setting) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G →
    (∃ c : ℕ, ∀ t, 2 ^ ((p t).a * (p t).L) ≤ t ^ c + c) → ¬IsSecure s G

/-- **Section 6.1.** No generator is secure if everything but the tables is affine. -/
def AffineRoundsAreInsecure : Prop :=
  ∀ (s : Setting) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G → (∀ t, (p t).UsesXor) →
    (∀ t ρ ℓ, ∃ (A : Matrix _ _ F2) (u : Block (p t)), ∀ x, (G t).round ((G t).pub ρ) ℓ x = A.mulVec x + u) → ¬IsSecure s G

/-- **Proposition 6.2.** With unlimited time, the key of a compiler is found from `ρ₀`, the leakage and `λ` values of the
program. -/
def LeakageDeterminesTheKey : Prop :=
  ∀ (p : ℕ → Params) (G : ∀ t, Generator (p t)), Params.IsEfficient p → (∀ t, (G t).IsCompiler) → IsCorrect G →
    HasUniformAccess G →
      ∃ A : ∀ t, Str (G t).r₀ → Addresses (p t) → Entries (p t) → QueryAlg (Block (p t)) (Block (p t)) (Key (p t)),
        (∀ t ρ₀ c s, (A t ρ₀ c s).AtMost (p t).keyLength) ∧
        Negligible fun t => (unif ((G t).Coins × Addresses (p t))).pr fun (ρ, c) =>
          (A t ρ.1 c (entries ((G t).key ρ).1 c)).run ((G t).program ((G t).pub ρ)) ≠ (G t).key ρ

/-! ## Unbreakability without leakage -/

/-- The public string alone, with the key. -/
noncomputable def Generator.withoutLeakage {p : Params} (G : Generator p) : Law (Str G.length × Key p) :=
  law fun ρ => (G.pub ρ, G.key ρ)

/-- **Theorem 6.3(a).** A `2^(-bL-1)`-unbreakable generator is unbreakable under leakage. -/
def LeakageCanBeGuessed : Prop :=
  ∀ (s : Setting) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G →
    s.Unpredictable (fun t => (G t).withoutLeakage) (fun t => 1 / 2 ^ ((p t).b * (p t).L + 1)) →
      UnbreakableUnderLeakage s G fun _ => 1 / 2

/-- **Theorem 6.3(b).** Even a compiler can be `2^(-bL)`-unbreakable in unlimited time, and yet breakable under leakage. -/
def HidingAmongEquivalentKeys : Prop :=
  ∀ p : ℕ → Params, Params.IsEfficient p →
    (∀ t, (p t).UsesXor ∧ (p t).n' = (p t).n ∧ ((p t).a + (p t).b) * (p t).L + 2 * t ≤ (p t).n) →
      ∃ G : ∀ t, Generator (p t), (∀ t, (G t).IsCompiler ∧ (G t).error = 0) ∧ HasUniformAccess G ∧
        (∀ t A, success A (G t).withoutLeakage ≤ 1 / 2 ^ ((p t).b * (p t).L)) ∧
        ∀ s : Setting, IsEfficient s G ∧ ∀ d : ℕ, ¬UnbreakableUnderLeakage s G fun t => 1 / t ^ d

/-- **Theorem 6.3(c).** If the round permutations are fixed, then circuits find the key without leakage with probability
almost `2^(-bL)`. -/
def PrecomputationFindsTheKey : Prop :=
  ∀ (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient .nonuniform G → IsCorrect G → HasUniformAccess G →
    (∀ t, ∃ P, ∀ ρ, (G t).round ((G t).pub ρ) = P) →
      ∃ (A : ∀ t, Str (G t).length → Law (Key (p t))) (ε : ℕ → ℝ), Setting.nonuniform.Adversary A ∧ Negligible ε ∧
        ∀ t, (1 - ε t) / 2 ^ ((p t).b * (p t).L) ≤ success (A t) (G t).withoutLeakage

/-- **Section 4.2.** A whitening key that is pseudorandom given `W` and the leakage is enough for unbreakability. -/
def PseudorandomWhiteningSuffices : Prop :=
  ∀ (s : Setting) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G → (∀ t, 0 < (p t).n') →
    (s.Pseudorandom fun t => (G t).leakage.map fun (view, k) => (view, k.2)) → UnbreakableUnderLeakage s G fun _ => 1 / 3

end WhiteBox
