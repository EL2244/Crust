import SizeDepth.Definitions
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.Formula
import Shared.Complexity.Definitions.WordRAM
import Shared.LinearAlgebra.Definitions.Growth

/-!
# What is proved

The theorems of "Circuits of size t have depth about t^(3/4)". A time bound that is a real number is rounded up.
-/

noncomputable section

namespace SizeDepth

open Complexity Real

/-- **Theorem 1.1.** Every circuit of at most `t ≥ 2` gates, each an arbitrary function of two bits, is equivalent to a
formula of depth `O(t^(3/4) log² t)`, whatever the number of inputs. -/
def SizeToDepth : Prop :=
  ∃ C : ℝ, ∀ (n t : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ t → InSize .binary f t →
    ∃ F : DeMorganFormula (Fin n), F.eval = f ∧ F.depth ≤ C * (t : ℝ) ^ (3 / 4 : ℝ) * logb 2 t ^ 2

/-- **Theorem 1.2.** Deterministic time `t` is contained in alternating time `n + t^(3/4) log⁴ t`, provided that the
number `t n` can be computed in that time. -/
def AlternatingSpeedup : Prop :=
  ∀ t : ℕ → ℕ, (∀ n, 2 ≤ t n) →
    let T (n : ℕ) : ℕ := n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ) * logb 2 (t n) ^ 4⌉₊
    ConstructibleIn t T → DTIME t ⊆ ATIME T

/-- The time bound `n ^ a`. -/
def power (a : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ a⌉₊

/-- **Theorem 1.3 (a).** Deterministic time `n^(4/3 - ε)` is properly contained in alternating linear time. -/
def AlternatingLinearTime : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → DTIME (power (4 / 3 - ε)) ⊂ ATIME fun n => n

/-- **Theorem 1.3 (b).** No multitape machine decides QBF in time `n^(4/3 - ε)`, however much memory it uses. -/
def QBFLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → QBF ∉ DTIME (power (4 / 3 - ε))

/-- **Theorem 10.3 (a).** Time `t` on a uniform RAM with words of `w` bits is contained in alternating time
`n + t^(3/4) (w + log t)^a`, where `a` depends only on the processor. -/
def RAMSpeedup : Prop :=
  ∀ R : RAM, R.IsUniform → ∃ a : ℕ, ∀ (w k t : ℕ → ℕ) (L : Lang), RAM.InputFits w k → (∀ n, 2 ≤ t n) →
    (∀ g ∈ [w, k, t], ConstructibleIn g fun n => n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ)⌉₊) →
    R.Decides w k L t → L ∈ ATIME fun n => n + ⌈(t n : ℝ) ^ (3 / 4 : ℝ) * (w n + logb 2 (t n)) ^ a⌉₊

/-- **Theorem 10.3 (b).** No uniform RAM with words of `n^o(1)` bits decides QBF in time `n^(4/3 - ε)`. -/
def RAMLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ R : RAM, R.IsUniform → ∀ w k : ℕ → ℕ, RAM.InputFits w k →
    Shared.ExponentAtMost w 0 → (∀ g ∈ [w, k], ConstructibleIn g fun n => n) →
    ¬ R.Decides w k QBF (power (4 / 3 - ε))

open Classical in
/-- The same lower bound for the word RAM of the textbooks: a fixed program with registers, indirect addressing and the
usual arithmetic on words of `n^o(1)` bits. It is given the input as an array of bits, and no random words (`[]`). -/
def WordRAMLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ w : ℕ → ℕ, Shared.ExponentAtMost w 0 → (ConstructibleIn w fun n => n) →
    ¬ ∃ (p : WordRAM.Program) (c : ℕ), ∀ x : List Bool,
      p.Outputs (w x.length) (x.map Bool.toNat) [] [if x ∈ QBF then 1 else 0] (c * power (4 / 3 - ε) x.length + c)

open Classical in
/-- In particular it holds for words of ordinary length, any constant multiple of `log n`. -/
def OrdinaryWordRAMLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ¬ ∃ (p : WordRAM.Program) (b c : ℕ), ∀ x : List Bool,
    p.Outputs (b * x.length.log2 + b) (x.map Bool.toNat) [] [if x ∈ QBF then 1 else 0] (c * power (4 / 3 - ε) x.length + c)

end SizeDepth
