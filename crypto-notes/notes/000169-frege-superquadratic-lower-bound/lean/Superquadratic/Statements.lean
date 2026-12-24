import Mathlib
import Shared.Complexity.Definitions.PolyTime
import Superquadratic.Definitions.Tautologies
import Superquadratic.Definitions.Denial
import Superquadratic.Definitions.ExtendedFrege
import Superquadratic.Definitions.Spelling
/-!
# A superquadratic lower bound for Frege proofs: the statements

A `System` is any finite list of sound rules over 0, 1, ¬, ∧, ∨ and →. The lines of a proof may have any depth and may be
reused, and `proofSize` counts symbols. The input n of a machine is written in unary.
-/
namespace Superquadratic
open ProofSystems.Frege Complexity Filter

/-- However the terms of the DNF A are ordered and parenthesized, each of its proofs in F has more than S symbols. -/
def NeedsMoreThan (F : System) (A : Formula ℕ) (S : ℝ) : Prop :=
  ∀ A' lines, (terms A').Perm (terms A) → F.Proof A' lines → S < proofSize lines

/-- An explicit sequence of shallow 3-DNF tautologies of size at most n that need proofs of size more than n^c. -/
structure Hard (c : ℝ) (A : ℕ → Formula ℕ) : Prop where
  is3DNF : ∀ n, Is3DNF (A n)
  tautology : ∀ n, (A n).Tautology
  explicit : PolyTime A
  shallow : ∀ n, nesting (A n) ≤ Nat.log 2 (A n).size + 4
  small : ∀ᶠ n in atTop, (A n).size ≤ n
  long_proofs : ∀ F : System, ∀ᶠ n : ℕ in atTop, NeedsMoreThan F (A n) ((n : ℝ) ^ c)

/-- **Theorem 1.1.** Of this project's definitions it uses only those in `Definitions/Formulas.lean`. -/
def SuperquadraticBound : Prop := ∀ c : ℝ, c < 2 + 1 / 56 → ∃ A, Hard c A

/-- The same, naming the tautologies: they are those of Section 7, for any large constant κ that is divisible by 8. -/
def FamilyIsHard : Prop := ∀ c : ℝ, c < 2 + 1 / 56 → ∀ᶠ κ in atTop, 8 ∣ κ → Hard c (family κ)

/-- The exponent of the abstract is attained with κ = 1840. -/
def ExplicitExponent : Prop := Hard 2.017 (family 1840)

/-- The last two clauses of `Hard`, after the connectives of A n are written with others. -/
def HardInOtherSpellings (c : ℝ) (A : ℕ → Formula ℕ) : Prop :=
  ∀ (σ : Spelling) (F : System), ∀ᶠ n : ℕ in atTop, ∀ A', (terms A').Perm (terms (A n)) →
    (σ.apply A').size ≤ n ∧ ∀ lines, F.Proof (σ.apply A') lines → (n : ℝ) ^ c < proofSize lines

/-- **Section 6.** The bound also holds for systems that lack ∧ or ∨, such as those over ¬ and →. -/
def FewerConnectives : Prop :=
  (∀ c : ℝ, c < 2 + 1 / 56 → ∀ᶠ κ in atTop, 8 ∣ κ → HardInOtherSpellings c (family κ)) ∧
    HardInOtherSpellings 2.017 (family 1840)

/-- **Lemma 7.2.** Every assignment violates a constraint. -/
def ConstraintsUnsatisfiable : Prop := ∀ [Parameters] (v : Variable → Bool), ∃ C ∈ constraints, C.eval v = false

/-- **Theorem 7.3.** Every proof of τ has size more than N² m^(1/8) u⁻¹⁰. -/
def ExactBound : Prop :=
  ∀ κ, 88 ≤ κ → 8 ∣ κ → ∀ F : System, ∀ᶠ b in atTop,
    letI : Parameters := ⟨κ, b⟩
    NeedsMoreThan F τ ((N : ℝ) ^ 2 * (m : ℝ) ^ (1 / 8 : ℝ) / (u : ℝ) ^ 10)

/-- **Theorem 7.3, for any encoding.** The same bound holds for every formula of size at most N r that denies the
constraints. Within that size, it does not matter how each constraint is written, with at most r symbols and only its own
variables, or whether equal subformulas share a variable. -/
def ExactBoundForAnyEncoding : Prop :=
  ∀ κ, 88 ≤ κ → 8 ∣ κ → ∀ F : System, ∀ᶠ b in atTop,
    letI : Parameters := ⟨κ, b⟩
    ∀ A lines, Denies A constraints r → A.size ≤ N * r → F.Proof A lines →
      (N : ℝ) ^ 2 * (m : ℝ) ^ (1 / 8 : ℝ) / (u : ℝ) ^ 10 < proofSize lines

/-- ℓ (log ℓ)^d, where ℓ is the size of A. -/
def nearlyLinear (d : ℕ) (A : Formula ℕ) : ℕ := A.size * Nat.log 2 A.size ^ d

/-- **Section 5.** In a system that is complete for its language, which includes ¬, ∧ and ∨, the tautologies have proofs
of polynomial size with a nearly linear number of lines. -/
def PolynomialProofs : Prop :=
  ∀ κ > 0, ∀ (F : System) basis, F.Complete basis → .and ∈ basis → ∃ d, ∀ᶠ n in atTop, ∃ lines,
    F.Proof (family κ n) lines ∧ (∀ L ∈ lines, L.Over basis) ∧
      proofSize lines ≤ (family κ n).size ^ d ∧ lines.length ≤ nearlyLinear d (family κ n)

/-- **Section 5.** With abbreviations, they have proofs of nearly linear size. -/
def NearlyLinearExtendedProofs : Prop :=
  ∀ κ > 0, ∀ (F : System) basis, F.Complete basis → .and ∈ basis → ∃ d, ∀ᶠ n in atTop, ∃ lines,
    ExtendedProof F (family κ n) lines ∧ (∀ L ∈ lines, L.Over basis) ∧ proofSize lines ≤ nearlyLinear d (family κ n)

end Superquadratic
