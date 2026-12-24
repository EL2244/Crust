import QuantumOracleQueries.Definitions.Security

/-!
# The results of the introduction

Theorem 1.1, its corollary about security, and the better bound for classical games. Theorem 1.1 needs three files of definitions:
`Games`, `ClassicalQueries` and `Circuits`, in that order. The corollary also needs `QuantumQueries` and `Security`.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity (PolyTime codeLength poly)
open Shared (PolyBounded)

/-! ## The main theorem -/

/-- **Theorem 1.1.** Fix a finite set of gates with algebraic entries. One algorithm `B`, which runs in quantum polynomial time,
does the following. Given a circuit `A` with `T` quantum queries, `⌈1 / ε⌉` in unary, and an input of `S` bits, it makes
`O(T⁶ (S + log (1 / ε))³ / ε⁶)` classical queries. In every game, its chance of guessing the secret bit is within `ε` of that
of `A`. -/
def MainTheorem : Prop :=
  ∃ C : ℝ, ∀ G : AlgebraicGates, ∃ B : UniformAlgorithm ℕ Bool, InQuantumPolyTime B ∧
    ∀ (n m S T : ℕ) (A : QuantumCircuit G n m S 1) (ε : ℝ), 1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 / 2 →
      let eve := B.given A ⌈1 / ε⌉₊
      (∀ a, (eve a).queries ≤ C * T ^ 6 * (S + Real.logb 2 (1 / ε)) ^ 3 / ε ^ 6) ∧
      ∀ game : Game n m S, |game.success A.run - game.success fun a => (eve a).run| ≤ ε

/-- **The time in Theorem 1.1 is `poly(t, 1 / ε)`,** because a circuit of size `t ≥ n + m + S` and its input are written in
`poly(t)` bits. The size counts gates and ancillas, and `poly c t` is `t ^ c + c`. -/
def ShortDescriptions : Prop :=
  ∀ G : AlgebraicGates, ∃ c : ℕ, ∀ (n m S ℓ t : ℕ) (A : QuantumCircuit G n m S ℓ) (a : BitString S),
    A.size ≤ t → n + m + S ≤ t → codeLength (A.describe, List.ofFn a) ≤ poly c t

/-! ## Security against classical queries implies security against quantum queries -/

/-- **For uniform eavesdroppers in quantum polynomial time.** -/
def SecurityInPolynomialTime : Prop :=
  ∀ Γ : GameFamily, Γ.SecureInPolyTime .classical → Γ.SecureInPolyTime .quantum

/-- **For circuits of polynomial size,** if the lengths in the game are easy to compute. -/
def SecurityAgainstCircuits : Prop :=
  ∀ Γ : GameFamily, (PolyTime fun κ => (Γ.n κ, Γ.m κ, Γ.S κ)) →
    Γ.SecureAgainstCircuits .classical → Γ.SecureAgainstCircuits .quantum

/-- **For circuits of polynomial size with advice about the oracle,** under the same condition. -/
def SecurityWithAdvice : Prop :=
  ∀ Γ : GameFamily, (PolyTime fun κ => (Γ.n κ, Γ.m κ, Γ.S κ)) → Γ.SecureWithAdvice .classical → Γ.SecureWithAdvice .quantum

/-- **For eavesdroppers that are limited only in their queries,** if the inputs have polynomial length. -/
def SecurityInUnlimitedTime : Prop :=
  ∀ Γ : GameFamily, PolyBounded Γ.S → Γ.SecureInUnlimitedTime .classical → Γ.SecureInUnlimitedTime .quantum

/-! ## Classical games -/

/-- **In a classical game with `q` queries, `4 q T² / ε²` classical queries are enough,** still in quantum polynomial time.
Here `ε = 1 / E`, and the algorithm is given `E` and `q`. -/
def QuadraticBound : Prop :=
  ∀ G : AlgebraicGates, ∃ B : UniformAlgorithm (ℕ × ℕ) Bool, InQuantumPolyTime B ∧
    ∀ (n m S T E q : ℕ) (A : QuantumCircuit G n m S 1), 1 ≤ T → A.queries ≤ T → 1 ≤ E →
      let eve := B.given A (E, q)
      (∀ a, (eve a).queries ≤ 4 * q * T ^ 2 * E ^ 2) ∧
      ∀ game : Game n m S, game.IsClassical q → |game.success A.run - game.success fun a => (eve a).run| ≤ 1 / E

end QuantumOracleQueries
