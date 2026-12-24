import ParityInterpolation.Definitions

/-!
# The statements

The machines and the constants are chosen before the formulas, games and protocols, and serve for all of them.
-/

namespace ParityInterpolation

open Finset Filter Complexity ProofSystems Cryptography

/-- **Theorem 1.1 (interpolation).** Given `A(x, y)`, `B(x, z)`, a refutation of `A ∧ B` with `S` lines and a value of `x`,
a machine names a side that has no solution: `true` for `A` and `false` for `B`. It takes time `2 ^ O(log⁸ S) · ℓ ^ O(1)`,
where `ℓ` is the length of its input. -/
def Interpolation : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ (n : ℕ) (A B : CNF ℕ) (lines : List (LinearClause ℕ)), Refutes n A B lines →
    ∀ x : Fin n → Bool, ∃ side : Bool,
      let input := encode (A, B, lines, List.ofFn x)
      M.Outputs input (encode side) (quasipoly c lines.length input.length) ∧
        ¬SatisfiableAt (if side then A else B) x

/-- **Theorem 1.2 (games).** Given `s`, the root of a game and its oracle, a machine names a player who has no winning
strategy of size at most `s`. It takes time `2 ^ O(log⁸ s) · ℓ ^ O(1)` if the names of the positions have at most `ℓ` bits.
The names may be of any type. The paper's statement is the case `V = List Bool`, which `Sanity.lean` spells out as
`small_strategies_with_bits`. -/
def SmallStrategies : Prop :=
  ∀ (V : Type) [Coded V], ∃ (M : TuringMachine) (c : ℕ), ∀ (s ℓ : ℕ) (G : Game V), (∀ p ∈ G.positions, codeLength p ≤ ℓ) →
    ∃ player : Bool, OutputsWith M G.oracle (Binary.mk s, G.root) player [] (quasipoly c s ℓ) ∧
      ¬∃ S, G.WinningStrategy player S ∧ #S ≤ s

/-- **Interpolants** (the end of Section 5). If `A ∧ B` has `m` variables and a refutation with `S` lines, then a circuit
of size `2 ^ O(log⁸ S) · m ^ O(1)` outputs 1 wherever `A` has a solution and 0 wherever `B` has one. The lengths of `A`, of
`B` and of the lines do not matter. -/
def Interpolants : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (A B : CNF ℕ) (lines : List (LinearClause ℕ)), Refutes n A B lines →
    ∃ f : (Fin n → Bool) → Bool, InSize .binary f (quasipoly c lines.length #(A.vars ∪ B.vars)) ∧
      ∀ x, (SatisfiableAt A x → f x = true) ∧ (SatisfiableAt B x → f x = false)

/-- **Corollary 4.1 (key exchange).** If an exchange never errs, then a machine computes its key from `A`, `B`, a proof of
agreement with `S` lines and the transcript, in time `2 ^ O(log⁸ S) · ℓ ^ O(1)`. -/
def Eavesdropper : Prop :=
  ∃ (Eve : TuringMachine) (c : ℕ), ∀ (CoinsA CoinsB Message : Type) (P : Protocol CoinsA CoinsB Message Bool) (n : ℕ)
    (x : List Message → Fin n → Bool) (A B : CNF ℕ) (lines : List (LinearClause ℕ)),
    NeverErrs P → ProvesAgreement P x A B lines → ∀ a b,
      let input := encode (A, B, lines, List.ofFn (x (P.transcript a b)))
      Eve.Outputs input (encode (P.keyA a (P.transcript a b))) (quasipoly c lines.length input.length)

/-- **The eavesdropper as a circuit** (the abstract, and Section 4). With the proof of agreement built in, a circuit of
size `2 ^ O(log⁸ S) · m ^ O(1)` computes the key from the transcript, where `m` is the number of variables. -/
def EavesdropperCircuit : Prop :=
  ∃ c : ℕ, ∀ (CoinsA CoinsB Message : Type) (P : Protocol CoinsA CoinsB Message Bool) (n : ℕ)
    (x : List Message → Fin n → Bool) (A B : CNF ℕ) (lines : List (LinearClause ℕ)),
    NeverErrs P → ProvesAgreement P x A B lines →
    ∃ f, InSize .binary f (quasipoly c lines.length #(A.vars ∪ B.vars)) ∧
      ∀ a b, f (x (P.transcript a b)) = P.keyA a (P.transcript a b)

/-- **Secure exchanges have only long proofs of agreement** (Section 4). Let `A` and `B` have polynomially many variables
in the security parameter `κ`, and let no circuit of size `2 ^ κ` compute the key from the transcript. Then every proof of
agreement has `2 ^ Ω(κ ^ (1/8))` lines. -/
def LongProofsOfAgreement : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∀ᶠ κ : ℕ in atTop, ∀ (CoinsA CoinsB Message : Type) (P : Protocol CoinsA CoinsB Message Bool)
    (n : ℕ) (x : List Message → Fin n → Bool) (A B : CNF ℕ) (lines : List (LinearClause ℕ)),
    NeverErrs P → ProvesAgreement P x A B lines → #(A.vars ∪ B.vars) ≤ κ ^ k →
    (¬∃ f, InSize .binary f (2 ^ κ) ∧ ∀ a b, f (x (P.transcript a b)) = P.keyA a (P.transcript a b)) →
    (2 : ℝ) ^ (δ * (κ : ℝ) ^ (1 / 8 : ℝ)) ≤ lines.length

end ParityInterpolation
