import WorstCaseEquivalence.Definitions
import WorstCaseEquivalence.QuantumDefinitions

/-!
# What is proved

Babai's theorem on string isomorphism is the only result that is assumed. `∀ᶠ n in atTop` means "for all sufficiently large `n`".
-/

namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Filter Shared Shared.Quantum

/-! ## The scheme works -/

/-- Decryption is always correct. -/
def SchemeIsCorrect : Prop := ∀ n, (scheme n).Correct 0

/-- The scheme runs in polynomial time. Fair coins cannot draw a residue modulo `Q` exactly, so the two randomized algorithms
are implemented to within statistical distance `2 ^ (-n³)`. The implementation still never errs, and is as secure as the scheme:
the success of any attacker, classical or quantum, changes by at most twice that distance. -/
def SchemeIsEfficient : Prop :=
  ∃ E : ∀ n, Algorithms n, Encryption.IsEfficient E ∧ ∀ n,
    Close (1 / 2 ^ n ^ 3) (E n).gen (scheme n).gen ∧ (∀ pk μ, Close (1 / 2 ^ n ^ 3) ((E n).enc pk μ) ((scheme n).enc pk μ)) ∧
    (E n).dec = (scheme n).dec ∧ (E n).Correct 0 ∧
    (∀ A : Attacker n, |A.success (E n) - A.success (scheme n)| ≤ 2 / 2 ^ n ^ 3) ∧
    ∀ gates (A : QuantumAttacker gates n), (∀ g ∈ gates, IsUnitary g.matrix) → IsState A.start →
      |A.success (E n) - A.success (scheme n)| ≤ 2 / 2 ^ n ^ 3

/-! ## Whoever breaks it solves every instance -/

/-- **The front page.** An attacker that runs in polynomial time gives an algorithm that runs in quasi-polynomial time. At
every large length at which the attacker has a noticeable advantage, it solves code equivalence for every pair of codes, over
every field of characteristic above `n ^ (34 n)`. The field is part of the input, so the time is also polynomial in `log |K|`. -/
def Headline : Prop :=
  Babai → ∀ A : ∀ n, Attacker n, (PPT fun n => (A n).choose) → (PPT fun n => (A n).guess) → ∀ c : ℕ,
    ∃ (T : ℕ → ℕ) (solver : ∀ x : Σ (n : ℕ) (K : GivenField), TwoCodes K n, Law (Option (Perm (Fin x.1)))),
      QuasiPolyBounded T ∧ RandomizedTimeIn (fun x => T x.1) solver ∧
      ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ c ≤ (A n).advantage →
        ∀ K : GivenField, n ^ (34 * n) < K.q → SolvesEveryInstance fun I => solver ⟨n, K, I⟩

/-! ## Worst-case hardness gives security -/

/-- **Theorem 1.1.** If code equivalence is `2 ^ s`-hard over some field in the range, then the scheme is
`2 ^ (s / c₀)`-secure. -/
def MainTheorem : Prop :=
  Babai → ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ ∀ a, ∀ᶠ n in atTop, ∀ K s, InRange a c₁ n K s → Hard K n s → Secure n (s / c₀)

/-- **Theorem 1.1 for quantum circuits** (Remark 10.2), over any set of unitary gates that includes NOT, CNOT, Toffoli and
Hadamard, with or without quantum advice. -/
def QuantumTheorem : Prop :=
  Babai → ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ ∀ a, ∀ᶠ n in atTop, ∀ K s, InRange a c₁ n K s →
    ∀ gates advice, toffoliHadamard ⊆ gates → (∀ g ∈ gates, IsUnitary g.matrix) →
      QuantumHard gates advice K n s → QuantumSecure gates advice n (s / c₀)

/-- **Above `n ^ (34 n)`, hardness beyond quasi-polynomial is enough,** if it holds at all large lengths, for fields with
polynomially many bits. The scheme is then secure beyond quasi-polynomial too. In the terms of the shared library, it is secure
against chosen plaintexts, and public-key encryption exists. -/
def HugeCharacteristic : Prop :=
  Babai → ∀ (a : ℕ) (K : ℕ → GivenField),
    (∀ᶠ n in atTop, n ^ (34 * n) < (K n).q ∧ Real.logb 2 (Nat.card (K n)) ≤ n ^ a) →
    (∀ c : ℕ, ∀ᶠ n in atTop, Hard (K n) n (Real.logb 2 n ^ c)) →
    (∀ c : ℕ, ∀ᶠ n in atTop, Secure n (Real.logb 2 n ^ c)) ∧ (Polynomially fun n => (scheme n).CPA) ∧
      EncryptionExists Polynomially

/-- **Above a high enough power of `n`, any exponential hardness gives exponential security,** again for fields with
polynomially many bits. -/
def PolynomialCharacteristic : Prop :=
  Babai → ∀ α : ℝ, 0 < α → ∃ (power : ℕ) (β : ℝ), 0 < β ∧ ∀ a : ℕ, ∀ᶠ n : ℕ in atTop, ∀ K : GivenField,
    n ^ power ≤ K.q → Real.logb 2 (Nat.card K) ≤ n ^ a → Hard K n (α * n) → Secure n (β * n)

/-! ## The solver that an attacker gives

It also finds equivalences within a group that is given by generators. -/

/-- **Proposition 10.1.** If the scheme is not `2 ^ (s / c₀)`-secure, then a randomized circuit of size `2 ^ (s - 1)` solves
every instance, within any group, except with probability `2 ^ (-n)`. -/
def SolverCircuit : Prop :=
  Babai → ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ ∀ a, ∀ᶠ n in atTop, ∀ K s, InRange a c₁ n K s → ¬Secure n (s / c₀) →
    ∃ solver : TwoCodes K n × (Fin (n ^ 2) → Perm (Fin n)) → Law (Option (Perm (Fin n))),
      HasRandomCirc solver ⌊(2 : ℝ) ^ (s - 1)⌋₊ ∧
      ∀ I generators, 1 - 1 / 2 ^ n ≤ (solver (I, generators)).pr (I.IsAnswer (.closure (Set.range generators)))

/-- **Theorem 5.1, counted in gates.** An attacker of size `S` with advantage at least `1 / u` gives a solver whose size is
`S` times a polynomial in `u`, plus `B(n, q)`, up to a factor that is quasi-polynomial in `n` and polynomial in `log |K|`. -/
def SolverSize : Prop :=
  Babai → ∃ c : ℕ, ∀ᶠ n in atTop, ∀ (K : GivenField) (A : Attacker n) (S u : ℕ),
    n < K.q → u ≤ 2 ^ n → A.HasSize S → 1 ≤ u * A.advantage →
    ∃ solver : TwoCodes K n × (Fin (n ^ 2) → Perm (Fin n)) → Law (Option (Perm (Fin n))),
      HasRandomCirc solver (((S + 1) * u ^ c + searchSize n K.q) * (2 ^ Nat.log 2 n ^ c + Nat.log 2 (Nat.card K)) ^ c) ∧
      ∀ I generators, 1 - 1 / 2 ^ n ≤ (solver (I, generators)).pr (I.IsAnswer (.closure (Set.range generators)))

/-- The input of the uniform solver: the length `n`, the field, the codes, generators of a group, a number `u` in unary such
that the attacker has advantage at least `1 / u`, and a string `z` to pass on to the attacker. -/
abbrev SolverInput : Type := Σ (n : ℕ) (K : GivenField), TwoCodes K n × List (Perm (Fin n)) × ℕ × List Bool

/-- **The reduction is uniform.** An attacker that is a Turing machine gives one machine for all fields, which works at every
large length at which the attacker does. The attacker takes time polynomial in `n` and in a string `z`, which may hold advice
or just buy it time. The solver takes time polynomial in its input, in a quasi-polynomial `T n` and in `B(n, q)`.

This is weaker than Theorem 5.1, which has one oracle algorithm for all attackers, and a time that is linear in `B(n, q)`. Here the
machine and its polynomial depend on the attacker. The sharper count is `SolverSize`. -/
def SolverMachine : Prop :=
  Babai → ∃ (T : ℕ → ℕ) (n₀ : ℕ), QuasiPolyBounded T ∧
    ∀ A : ∀ p : ℕ × List Bool, Attacker p.1, (PPT fun p => (A p).choose) → (PPT fun p => (A p).guess) →
    ∃ solver : ∀ x : SolverInput, Law (Option (Perm (Fin x.1))),
      RandomizedTimeIn (fun ⟨n, K, _⟩ => T n + searchSize n K.q) solver ∧
      ∀ (n u : ℕ) (K : GivenField) z, n₀ ≤ n → n < K.q → u ≤ 2 ^ n → 1 ≤ u * (A (n, z)).advantage → ∀ I generators,
        1 - 1 / 2 ^ n ≤ (solver ⟨n, K, I, generators, u, z⟩).pr (I.IsAnswer (.closure {g | g ∈ generators}))

end WorstCaseEquivalence
