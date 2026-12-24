import ApproximateObfuscation.Definitions

/-!
# Statements

The results of "One-Way Functions Rule Out Approximate Obfuscation". A statement that begins with `∀ 𝒜` is both the version
against probabilistic polynomial time and the version against attackers with advice.
-/

namespace ApproximateObfuscation

open Complexity Cryptography

/-- **Theorem 1.1.** If one-way functions exist, then for every polynomial `p` there is an efficient family with a secret that
queries do not reveal, but that can be read from every circuit that is right on a fraction `1 / 2 + 1 / p n` of the inputs. -/
def RobustlyUnobfuscatableFunctions : Prop :=
  ∀ 𝒜, OneWayFunctionsExist 𝒜 → ∀ p : ℕ → ℕ, (∀ n, 2 ≤ p n) → (∃ c, ∀ n, p n ≤ poly c n) →
    ∃ F : Family, F.IsEfficient ∧ F.Hides 𝒜 ∧ F.Extractable fun n => 1 / 2 - 1 / p n

/-- **Propositions 3.2 and 3.3,** with Definition 3.1 and equation (3.4). There is a family that hides its secret from
queries, but gives away its whole key through every circuit whose error rate is at most `1 / (c (n + 1))`, for a constant `c`.
The proof takes the family of Section 3, which answers a single query. -/
def SingleQueryFamily : Prop :=
  ∀ 𝒜, OneWayFunctionsExist 𝒜 → ∃ (f : CheckedFamily) (c : ℕ), 0 < c ∧
    f.IsEfficient ∧ f.MeasuresErrors ∧ f.Hides 𝒜 ∧ f.Extractable fun n => 1 / (c * (n + 1))

/-- **Corollary 7.2.** One-way functions rule out every obfuscator with a constant error below one half. -/
def NoApproximateObfuscator : Prop :=
  ∀ 𝒜, OneWayFunctionsExist 𝒜 → ∀ ε : ℝ, ε < 1 / 2 → ¬∃ O, IsObfuscator 𝒜 Set.univ ε O

/-- **Corollary 7.3.** If there are one-way functions secure against circuits, then a random oracle does not help: for every
error below one half, some efficient family of functions has circuits, written down in polynomial time, that cannot be
obfuscated. -/
def NoRandomOracleObfuscator : Prop :=
  OneWayFunctionsExist .nonuniform → ∀ ε : ℝ, ε < 1 / 2 →
    ∃ (F : Family) (circuit : ∀ n, F.Key n → Netlist (Fin (F.inputs n)) (Fin (F.outputs n))),
      F.IsEfficient ∧ Efficient circuit ∧ (∀ n κ, (circuit n κ).run = F.eval n κ) ∧
      ¬∃ O, IsOracleObfuscator {C | ∃ n κ, C = ⟨_, _, circuit n κ⟩} ε O

/-- **Corollary 7.4.** For errors below `1 / 8`, not even the circuits with one output can be obfuscated. -/
def NoOneBitObfuscator : Prop :=
  ∀ 𝒜, OneWayFunctionsExist 𝒜 → ∀ ε : ℝ, ε < 1 / 8 → ¬∃ O, IsObfuscator 𝒜 {C | C.outputs = 1} ε O

/-! ## Three limits, from the introduction -/

/-- **The assumption of Theorem 1.1 is minimal** (Bitansky and Paneth): such a family, for agreement `2 / 3`, implies one-way
functions. -/
def OneWayFunctionsAreNecessary : Prop :=
  ∀ (𝒜 : Attackers) (F : Family), F.IsEfficient → F.Hides 𝒜 → (F.Extractable fun _ => 1 / 3) → OneWayFunctionsExist 𝒜

/-- **The corollaries need some assumption too.** If `P = NP`, then all circuits can be obfuscated efficiently, with any positive
error. This also shows that the definition of an obfuscator is not contradictory for some trivial reason. -/
def ObfuscatorsIfPEqualsNP : Prop :=
  P = NP → ∀ ε : ℝ, 0 < ε → ∃ O, IsObfuscator .uniform Set.univ ε O ∧ Samplable O

/-- **Agreement one half is not enough,** for any family, at any positive lengths, and for any extractor, efficient or not. -/
def NoExtractionAtOneHalf : Prop :=
  ∀ (F : Family) (n : ℕ), 0 < n → 0 < F.inputs n → ∀ Ext : Netlist (Fin (F.inputs n)) (Fin (F.outputs n)) → Law (Str n),
    ∃ κ C, distance C.run (F.eval n κ) ≤ 1 / 2 ∧ (Ext C).pr (· = κ.1) ≤ 1 / 2

end ApproximateObfuscation
