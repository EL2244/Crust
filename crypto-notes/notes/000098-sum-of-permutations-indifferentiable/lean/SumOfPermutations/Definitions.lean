import SumOfPermutations.Programs
import Shared.Cryptography.Definitions.Indifferentiability

/-!
# Indifferentiability, and the constructions

These come from Sections 6 and 13 of the paper. A distinguisher is a decision tree (`QueryAlg`): it has unbounded time,
and gains nothing from coins. It asks construction queries `.inl x` and primitive queries `.inr a`, in any order.

Groups are written additively and need not be commutative.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography

/-- A construction builds a function from `X` to `Y` out of a random public primitive with queries `Q` and answers `R`. -/
structure Construction (X Y Q R : Type) where
  primitive : Law (Q → R)
  function : (Q → R) → X → Y

/-- Indifferentiability from a random function in the usual sense, where only queries are counted: some simulator with
at most `qS` queries keeps the advantage of every distinguisher with `q` queries at most `ε`. -/
def Construction.Indifferentiable {X Y Q R : Type} [Finite X] [Finite Y] [Nonempty Y] (C : Construction X Y Q R)
    (q qS : ℕ) (ε : ℝ) : Prop :=
  Cryptography.Indifferentiable C.function C.primitive (randomOracle X Y) q qS ε

/-! ## Simulators that are programs -/

/-- A simulator is two programs. One sets up the memory, and the other answers a primitive query and updates the
memory. -/
structure SimulatorProgram (X Y Q R : Shape) : Type 1 where
  memory : Shape
  start : Program X Y (.choice Unit) memory
  answer : Program X Y (memory ⊗ Q) (R ⊗ memory)

namespace SimulatorProgram
variable {X Y Q R : Shape} (S : SimulatorProgram X Y Q R) (G K : Type) [AddGroup G] [Fintype G]

set_option quotPrecheck false in
local notation "⟦" s "⟧" => Shape.Value G K s

/-- The interaction in the ideal world. The simulator is not told of the distinguisher's queries to `F`. -/
def interact (F : ⟦X⟧ → ⟦Y⟧) : QueryAlg (⟦X⟧ ⊕ ⟦Q⟧) (⟦Y⟧ ⊕ ⟦R⟧) Bool → ⟦S.memory⟧ → Metered Bool
  | .ret b, _ => pure b
  | .ask (.inl x) next, m => interact F (next (.inl (F x))) m
  | .ask (.inr a) next, m => do
    let (r, m') ← S.answer.run G K F (m, a)
    interact F (next (.inr r)) m'

/-- The ideal world with the function `F`: the distinguisher's output, and all that the simulator has spent. -/
def play (F : ⟦X⟧ → ⟦Y⟧) (D : QueryAlg (⟦X⟧ ⊕ ⟦Q⟧) (⟦Y⟧ ⊕ ⟦R⟧) Bool) : Law (Bool × Cost) :=
  (S.start.run G K F () >>= S.interact G K F D).run ⟨0, 0⟩

/-- The simulator answers any number `q` of queries with at most `2 q + n` queries to `F` and `c (q + n)` steps,
whatever `F` and its coins are. -/
def IsFast (n c : ℝ) : Prop :=
  ∀ F D (q : ℕ), D.AtMost q → ∀ outcome ∈ (S.play G K F D).support,
    outcome.2.queries ≤ 2 * q + n ∧ outcome.2.steps ≤ c * (q + n)

variable [Finite (X.Value G K)] [Finite (Y.Value G K)] [Nonempty (Y.Value G K)]

/-- The ideal world, in which `F` is uniformly random. -/
def idealWorld (D : QueryAlg (⟦X⟧ ⊕ ⟦Q⟧) (⟦Y⟧ ⊕ ⟦R⟧) Bool) : Law (Bool × Cost) :=
  (randomOracle ⟦X⟧ ⟦Y⟧).bind fun F => S.play G K F D

/-- Against this simulator, every distinguisher with `q` queries in all has advantage at most `ε` (Definition 6.1). -/
def Simulates (C : Construction ⟦X⟧ ⟦Y⟧ ⟦Q⟧ ⟦R⟧) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ D, D.AtMost q →
    |C.primitive.pr (fun P => D.run (Sum.map (C.function P) P) = true) - (S.idealWorld G K D).pr (·.1 = true)| ≤ ε

/-- Suppose that an algorithm makes at most `q` queries and then chooses one more primitive query. On average the
simulator answers that last query in at most `c` steps. -/
def IsPrompt (q : ℕ) (c : ℝ) : Prop :=
  ∀ A : QueryAlg (⟦X⟧ ⊕ ⟦Q⟧) (⟦Y⟧ ⊕ ⟦R⟧) ⟦Q⟧, A.AtMost q →
    (S.idealWorld G K (A.bind fun a => .ask (.inr a) fun _ => .ret true)).ex (·.2.steps) ≤
      (S.idealWorld G K (A.bind fun _ => .ret true)).ex (·.2.steps) + c

end SimulatorProgram

/-! ## The constructions

`idealCipher I G` is a family of independent uniform permutations of `G`, indexed by `I`. It answers `(i, true, x)` with
`Pᵢ(x)` and `(i, false, y)` with `Pᵢ⁻¹(y)`. `idealPermutation` is the same without the index. -/

/-- Strings of `n` bits. Their sum is XOR. -/
abbrev Bits (n : ℕ) : Type := Fin n → ZMod 2

variable (G K : Type) [AddGroup G] [Fintype G] [Finite K]

/-- `x ↦ P₀(x) + P₁(x)`. -/
def sumOfTwo : Construction G G (Fin 2 × Bool × G) G where
  primitive := idealCipher (Fin 2) G
  function P x := P (0, true, x) + P (1, true, x)

/-- `x ↦ P(0‖x) ⊕ P(1‖x)`, where `x` has `m` bits. The string `b‖x` is the pair `(b, x)`. -/
def sumOfOne (m : ℕ) : Construction (Bits m) (ZMod 2 × Bits m) (Bool × ZMod 2 × Bits m) (ZMod 2 × Bits m) where
  primitive := idealPermutation (ZMod 2 × Bits m)
  function P x := P (true, 0, x) + P (true, 1, x)

/-- `x ↦ P₀(x) + ⋯ + P_{ℓ-1}(x)`. -/
def sumOfMany (ℓ : ℕ) : Construction G G (Fin ℓ × Bool × G) G where
  primitive := idealCipher (Fin ℓ) G
  function P x := (List.ofFn fun i => P (i, true, x)).sum

/-- EDMD: `x ↦ P₀(x) + P₁(P₀(x))`. -/
def edmd : Construction G G (Fin 2 × Bool × G) G where
  primitive := idealCipher (Fin 2) G
  function P x := P (0, true, x) + P (1, true, P (0, true, x))

/-- `(k, x) ↦ E_{0,k}(x) + E_{1,k}(x)`, for an ideal cipher `E`. -/
def keyedSumOfTwo : Construction (K × G) G ((Fin 2 × K) × Bool × G) G where
  primitive := idealCipher (Fin 2 × K) G
  function E := fun (k, x) => E ((0, k), true, x) + E ((1, k), true, x)

/-- `(k, x) ↦ E_k(0‖x) ⊕ E_k(1‖x)`, for an ideal cipher `E`. -/
def keyedSumOfOne (m : ℕ) :
    Construction (K × Bits m) (ZMod 2 × Bits m) (K × Bool × ZMod 2 × Bits m) (ZMod 2 × Bits m) where
  primitive := idealCipher K (ZMod 2 × Bits m)
  function E := fun (k, x) => E (k, true, 0, x) + E (k, true, 1, x)

/-- The bound (6.1) has `a = 3` and `b = 40`. -/
def bound (a b N : ℝ) (q μ : ℕ) : ℝ :=
  a * √(μ * Real.logb 2 N) * (q / N) ^ (3 / 2 : ℝ) + b * (μ : ℝ) ^ (3 / 2 : ℝ) * √q / N
    + N / μ.factorial * (1.01 * q / N) ^ μ

end SumOfPermutations
