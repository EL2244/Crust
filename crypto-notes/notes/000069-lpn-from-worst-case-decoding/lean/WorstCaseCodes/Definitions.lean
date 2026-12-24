import Shared.Algebra.Codes.Defs
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations

/-!
# Definitions

Decoding, the worst-case assumption and LPN, as in Section 1.1 of the paper; Alekhnovich's scheme; and the algorithms with
an oracle of Theorem 3.1. Distributions (`Law`), circuits, polynomial time, linear codes, encryption and LPN itself come
from the shared library.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter

/-! ## Decoding random errors -/

/-- A binary linear code of length `n`: a subspace of `F₂ⁿ`. -/
abbrev BinaryCode (n : ℕ) : Type := LinearCode F2 (Fin n)

/-- Any two codewords, equal or not, have dot product zero. -/
def SelfOrthogonal {n : ℕ} (C : BinaryCode n) : Prop := ∀ c ∈ C, ∀ c' ∈ C, c ⬝ᵥ c' = 0

/-- The probability that `decoder` fails to *decode `w` random errors* in `C`: that it does not find `e` from `c + e`,
where `c` is a uniform codeword and each bit of `e` is 1 with probability `w / n`. -/
def failureProb {n : ℕ} (C : BinaryCode n) (w : ℝ) (decoder : Str n → Law (Str n)) : ℝ :=
  (unif C).ex fun c => (bernoulliBits (Fin n) (w / n)).ex fun e => (decoder (c + e)).pr (· ≠ e)

/-- **Assumption 1.1**, with the exponent `a`. For all large even `n`, every randomized circuit of polynomial size fails with
constant probability to decode `n ^ a` random errors in *some* self-orthogonal code of linear minimum distance. The code is
chosen after the circuit.

The circuit is given the code as the `n × n` matrix `echelon C`: its basis in reduced echelon form, with the basis vector
whose pivot is `j` in row `j`, and zeros in the other rows. -/
def DecodingHard (a : ℝ) : Prop :=
  ∃ d₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ c : ℕ, ∀ᶠ n in atTop, Even n →
    ∀ circuit : Matrix (Fin n) (Fin n) F2 × Str n → Law (Str n), HasRandomCirc circuit (n ^ c) →
      ∃ C : BinaryCode n, SelfOrthogonal C ∧ C.DistanceAtLeast (d₀ * n) ∧
        κ < failureProb C ((n : ℝ) ^ a) fun x => circuit (echelon C, x)

/-- **One decoder for all good codes.** However small `d₀` and `κ` are, at infinitely many even lengths a circuit of size
`n ^ c` decodes `n ^ a` random errors in *every* self-orthogonal code of distance `d₀ n`, except with probability `κ`.
The exponent `c` does not depend on `d₀` and `κ`, so this says more than that the assumption fails. -/
def DecodingEasy (a : ℝ) : Prop :=
  ∃ c : ℕ, ∀ d₀ > (0 : ℝ), ∀ κ > (0 : ℝ), ∃ᶠ n in atTop, Even n ∧
    ∃ circuit : Matrix (Fin n) (Fin n) F2 × Str n → Law (Str n), HasRandomCirc circuit (n ^ c) ∧
      ∀ C : BinaryCode n, SelfOrthogonal C → C.DistanceAtLeast (d₀ * n) →
        failureProb C ((n : ℝ) ^ a) (fun x => circuit (echelon C, x)) ≤ κ

/-! ## Learning parity with noise -/

/-- **LPN is hard at the rate `k ^ (-φ)`**: with `k` unknowns and any polynomial number of equations, circuits of polynomial
size have negligible advantage in telling `(A, A s + e)` from a uniform pair. -/
def LPNHard (φ : ℝ) : Prop := DecisionLPN Polynomially fun k => (k : ℝ) ^ (-φ)

/-- A system of `m` equations in `k` unknowns: the coefficients and the right sides. -/
abbrev Equations (k m : ℕ) : Type := Matrix (Fin m) (Fin k) F2 × Str m

/-- A solver is any randomized function from equations to a guess at their solution. It need not be efficient. -/
abbrev Solver (k m : ℕ) : Type := Equations k m → Law (Str k)

/-- The probability that `solver` finds the secret of `LPN(k, τ, m)`. -/
def solveProb {k m : ℕ} (τ : ℝ) (solver : Solver k m) : ℝ :=
  (lpn k m τ).planted.ex fun (equations, secret) => (solver equations).pr (· = secret)

/-! ## Alekhnovich's scheme -/

/-- The errors are either independent or of a fixed weight, and their rate lies between `τ` and 1/2. -/
def NoiseAtLeast {m : ℕ} (τ : ℝ) (errors : Law (Str m)) : Prop :=
  (∃ η : ℝ, τ ≤ η ∧ η ≤ 1 / 2 ∧ errors = bernoulliBits (Fin m) η) ∨ ∃ t : ℕ, τ * m ≤ t ∧ 2 * t ≤ m ∧ errors = fixedWeight m t

/-- Alekhnovich's scheme for one bit. The public key is an instance `(A, b = A s + e)` of LPN with `2k` equations, and the
secret key is `e`. The bit 1 is encrypted as a uniform word. The bit 0 is encrypted as a uniform word orthogonal to `b` and
to the columns of `A`, plus fresh errors, and such a word is usually orthogonal to `e`. -/
def alekhnovichScheme (k : ℕ) (errors : Law (Str (2 * k))) :
    Encryption (Equations k (2 * k)) (Str (2 * k)) F2 (Str (2 * k)) where
  gen := (unif _).bind fun A => (unif _).bind fun s => errors.map fun e => ((A, A.mulVec s + e), e)
  enc key bit :=
    if bit = 1 then unif _
    else ((unif _).cond fun y => key.1.vecMul y = 0 ∧ y ⬝ᵥ key.2 = 0).bind fun y => errors.map fun e => y + e
  dec e word := some (word ⬝ᵥ e)

/-! ## Randomized algorithms with a randomized oracle

This is the shared library's `OracleAlgorithm`, with coins for both the algorithm and the oracle. It is used only where the
input fixes the lengths of the questions and answers, so nothing more has to be said about these lengths. -/

/-- On the input `a`, the algorithm tosses fair coins, asks questions in `Q a`, receives answers in `A a`, and outputs an
element of `Y a`. -/
structure RandomizedOracleAlgorithm (α : Type) (Q A Y : α → Type) where
  /-- The number of coins. -/
  coins : α → ℕ
  /-- The number of questions. -/
  calls : α → ℕ
  /-- The next question, given the coins and the answers so far. -/
  query : ∀ a, Str (coins a) × List (A a) → Q a
  /-- The output, given the coins and all the answers. -/
  output : ∀ a, Str (coins a) × List (A a) → Y a

/-- The answers to the first `t` questions. The oracle keeps no state and uses fresh coins at each call. -/
def answers {Q A : Type} (oracle : Q → Law A) (query : List A → Q) : ℕ → Law (List A)
  | 0 => .pure []
  | t + 1 => (answers oracle query t).bind fun past => (oracle (query past)).map fun answer => past ++ [answer]

namespace RandomizedOracleAlgorithm
variable {α : Type} {Q A Y : α → Type} (M : RandomizedOracleAlgorithm α Q A Y)

/-- The distribution of the output on the input `a`. -/
def run (a : α) (oracle : Q a → Law (A a)) : Law (Y a) :=
  (unif (Str (M.coins a))).bind fun ρ =>
    (answers oracle (fun past => M.query a (ρ, past)) (M.calls a)).map fun all => M.output a (ρ, all)

/-- Turing machines compute all four parts in polynomial time. The two numbers are written in unary. -/
structure IsPolyTime [Coded α] [∀ a, Coded (Q a)] [∀ a, Coded (A a)] [∀ a, Coded (Y a)] : Prop where
  coins : PolyTime M.coins
  calls : PolyTime M.calls
  query : Efficient M.query
  output : Efficient M.output

end RandomizedOracleAlgorithm

/-! ## Decoders that call a solver -/

/-- All that the decoder is told. It knows neither the number of errors nor the solver's noise rate. -/
structure Input where
  /-- The length of the code. -/
  n : ℕ
  /-- The number of equations that the solver takes. -/
  m : ℕ
  /-- The solver succeeds with probability at least `1 / T`. -/
  T : ℕ
  /-- A matrix whose rows span the code. -/
  G : Matrix (Fin n) (Fin n) F2
  /-- The noisy codeword. -/
  x : Str n

/-- The three numbers are written in unary, so polynomial time means time polynomial in `n`, `m` and `T`. -/
instance : Coded Input :=
  .comap (fun I : Input => (⟨I.n, I.m, I.T, I.G, I.x⟩ : Σ n, ℕ × ℕ × Matrix (Fin n) (Fin n) F2 × Str n))
    fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl

/-- An algorithm that outputs a word of length `n`, and may call a solver for `m` equations in `⌊n / 2⌋` unknowns. -/
abbrev DecoderWithSolver : Type :=
  RandomizedOracleAlgorithm Input (fun I => Equations (I.n / 2) I.m) (fun I => Str (I.n / 2)) fun I => Str I.n

end WorstCaseCodes
