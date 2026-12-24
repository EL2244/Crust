import Shared.Cryptography.Definitions.Encryption
/-!
# Randomized algorithms (Section 7.3)

Everything here rests on the shared definitions: `PolyTime` and `Efficient` (a Turing machine computes the function in
polynomial time) and `Samplable` and `PPT` (a Turing machine with fair coins draws exactly from the law in polynomial
time). A number of type `ℕ` is written in unary, and one of type `Binary ℕ`, `Binary ℤ` or `Binary ℚ` in binary.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter

/-- A randomized algorithm that puts questions of type `Q x` to an oracle, which answers each with a bit. It
remembers the answers but not its own coins, a restriction that only makes the theorem stronger. -/
structure Reduction (α : Type) (Q β : α → Type) where
  /-- The number of questions. -/
  rounds : α → ℕ
  /-- The law of the next question, given the answers so far. -/
  query : ∀ x, List F2 → Law (Q x)
  /-- The output, given all the answers. -/
  output : ∀ x, List F2 → β x

variable {α : Type} {Q β : α → Type}

/-- The answers to the first `i` questions. The oracle `D` may itself be randomized, with fresh coins for each call. -/
def Reduction.answers (R : Reduction α Q β) (x : α) (D : Q x → Law F2) : ℕ → Law (List F2)
  | 0 => .pure []
  | i + 1 => (R.answers x D i).bind fun earlier => ((R.query x earlier).bind D).map fun bit => earlier ++ [bit]

/-- The law of the output on the input `x`, with the oracle `D`. -/
def Reduction.run (R : Reduction α Q β) (x : α) (D : Q x → Law F2) : Law (β x) :=
  (R.answers x D (R.rounds x)).map (R.output x)

variable [Coded α] [∀ x, Coded (Q x)] [∀ x, Coded (β x)]

/-- The reduction runs in probabilistic polynomial time. The number of questions is computed in unary, so it is
polynomial in the length of the input. -/
structure Reduction.IsPolyTime (R : Reduction α Q β) : Prop where
  rounds : PolyTime R.rounds
  query : PPT R.query
  output : Efficient R.output

/-- Given `x` and `κ`, one can draw from a law within statistical distance `2 ^ (-κ)` of `μ x`, in time polynomial in
`κ` and the length of `x`. Fair coins can do no better for a Gaussian, or for a uniform residue modulo an odd prime. -/
def NearlySamplable (μ : ∀ x, Law (β x)) : Prop :=
  ∃ ρ : ∀ p : α × ℕ, Law (β p.1), Samplable ρ ∧ ∀ x κ, Close (1 / 2 ^ κ) (ρ (x, κ)) (μ x)

/-- For infinitely many `n`, one probabilistic polynomial-time algorithm solves *every* instance of size `n`, each with
probability at least `2/3`. A problem is hard in the worst case if this fails. -/
def OftenSolvable (IsInstance : ℕ → α → Prop) (IsSolution : ∀ x, β x → Prop) : Prop :=
  ∃ A : ∀ p : ℕ × α, Law (β p.2), Samplable A ∧
    ∃ᶠ n in atTop, ∀ x, IsInstance n x → 2 / 3 ≤ (A (n, x)).pr (IsSolution x)

/-- Security against chosen plaintexts, for one bit: no probabilistic polynomial-time test tells a public key with an
encryption of 0 from a public key with an encryption of 1, except with negligible advantage. -/
def IsSecure {PK SK C : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (C n)]
    (E : ∀ n, Encryption (PK n) (SK n) F2 (C n)) : Prop :=
  UniformlyIndistinguishable (fun n => (E n).view fun _ => 0) fun n => (E n).view fun _ => 1

/-- `E'` is `E` with key generation and encryption carried out to within statistical distance `ε`. -/
structure Implements {PK SK M C : Type} (ε : ℝ) (E' E : Encryption PK SK M C) : Prop where
  gen : Close ε E'.gen E.gen
  enc : ∀ key m, Close ε (E'.enc key m) (E.enc key m)
  dec : E'.dec = E.dec

end LatticeGap
