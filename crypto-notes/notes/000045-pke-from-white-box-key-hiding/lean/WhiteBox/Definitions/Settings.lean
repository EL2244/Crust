import Shared.Complexity.Definitions.Oracle
import Shared.Cryptography.Definitions.Algorithms

/-!
# Efficient algorithms and adversaries (start of Section 4)

An algorithm is a sequence of maps, one for each security parameter `t`, which a machine receives in unary. A randomized map
returns the distribution (`Law`) of its output. `Efficient` and `PPT` are the shared library's notions of deterministic and
probabilistic polynomial time on a Turing machine.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter

variable {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Y t)]

/-! ## Oracles -/

abbrev BitString : Type := List Bool

abbrev Oracle : Type := BitString → Bool

/-- Two oracles in one. The first bit of a query says which of them it is for. -/
def Oracle.join (O B : Oracle) : Oracle
  | [] => false
  | false :: z => O z
  | true :: z => B z

/-- One machine with the oracle `O` computes `f t x` in time polynomial in `t` and the length of `x`. -/
def EfficientWith (O : Oracle) (f : ∀ t, X t → Y t) : Prop := PolyTimeWith O fun x : Σ t, X t => encode (f x.1 x.2)

/-- The same for a machine with a number of fair coins that is polynomial in `t`. -/
def PPTWith (O : Oracle) (A : ∀ t, X t → Law (Y t)) : Prop :=
  ∃ (coins : ℕ → ℕ) (f : ∀ t, X t × Str (coins t) → Y t),
    PolyTime coins ∧ EfficientWith O f ∧ ∀ t x, A t x = law fun ρ => f t (x, ρ)

/-! ## Settings -/

/-- The paper's results hold in the uniform and in the non-uniform setting, and relative to oracles. -/
inductive Setting
  | uniform
  | nonuniform
  /-- Everyone may query `O`, and adversaries may query `B` as well. -/
  | oracles (O B : Oracle)

namespace Setting

/-- Honest parties and adversaries have the same oracle. -/
abbrev relativeTo (O : Oracle) : Setting := oracles O O

/-- The deterministic algorithms that honest parties can run. They never have advice. -/
def Deterministic : Setting → (∀ t, X t → Y t) → Prop
  | uniform | nonuniform => Efficient
  | oracles O _ => EfficientWith O

/-- The randomized algorithms that honest parties can run. -/
def Randomized : Setting → (∀ t, X t → Law (Y t)) → Prop
  | uniform | nonuniform => PPT
  | oracles O _ => PPTWith O

variable [∀ t, Bits (X t)] [∀ t, Bits (Y t)]

/-- The efficient adversaries. In the non-uniform setting they are the circuits of polynomial size. -/
def Adversary : Setting → (∀ t, X t → Law (Y t)) → Prop
  | uniform => PPT
  | nonuniform => fun A => ∃ c, ∀ t, HasRandomCirc (A t) (t ^ c + c)
  | oracles O B => PPTWith (O.join B)

end Setting

/-- The probability that `A` finds `y` from `x`, for `(x, y)` drawn from `μ`. -/
def success {X Y : Type} (A : X → Law Y) (μ : Law (X × Y)) : ℝ := μ.ex fun z => (A z.1).pr (· = z.2)

namespace Setting
variable [∀ t, Bits (X t)] [∀ t, Bits (Y t)] (s : Setting)

/-- Every efficient adversary has negligible advantage in telling `μ` from `ν`. -/
protected def Indistinguishable (μ ν : ∀ t, Law (X t)) : Prop :=
  ∀ D : ∀ t, X t → Law F2, s.Adversary D → Negligible fun t => advantage (D t) (μ t) (ν t)

/-- For `(x, y)` drawn from `μ`, the value `y` looks uniform to an adversary that is given `x`. -/
protected def Pseudorandom [∀ t, Finite (Y t)] [∀ t, Nonempty (Y t)] (μ : ∀ t, Law (X t × Y t)) : Prop :=
  s.Indistinguishable μ fun t => ((μ t).map Prod.fst).prod (unif (Y t))

/-- Every efficient adversary finds `y` from `x` with probability at most `ε t`, for all large `t`. -/
protected def Unpredictable (μ : ∀ t, Law (X t × Y t)) (ε : ℕ → ℝ) : Prop :=
  ∀ A : ∀ t, X t → Law (Y t), s.Adversary A → ∀ᶠ t in atTop, success (A t) (μ t) ≤ ε t

end Setting
end WhiteBox
