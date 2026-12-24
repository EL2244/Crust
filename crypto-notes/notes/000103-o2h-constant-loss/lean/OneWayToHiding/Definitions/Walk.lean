import OneWayToHiding.Definitions.Circuits

/-! # The walk (Section 10 of the paper)

Here the attacker is any sequence of unitaries on a register `ι`, and no gates are counted. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
open scoped Kronecker

/-- An attacker cut into blocks, with three oracles. Query `i` comes between the blocks `i` and `i + 1`, counting from 0.
A "query" is any unitary that does not change whether it is crucial, so it may be a whole layer, or nothing. -/
structure BlockSetting (ι : Type) [Fintype ι] [DecidableEq ι] where
  start : Ket ι
  block : ℕ → Op ι
  accepting : ι → Prop
  /-- The basis states in which the input of query `i` lies in S. -/
  crucial : ℕ → ι → Prop
  /-- The unitary of query `i`, for each oracle. -/
  (O₀ O₁ O : ℕ → Op ι)
  start_isState : IsState start
  block_isUnitary : ∀ i, IsUnitary (block i)
  isQuery : ∀ i, ∀ U ∈ [O₀ i, O₁ i, O i], IsUnitary U ∧ U * proj (crucial i) = proj (crucial i) * U
  agree : ∀ i, ∀ U ∈ [O₀ i, O₁ i], U * (1 - proj (crucial i)) = O i * (1 - proj (crucial i))

/-- The clock points to the start or the end of a block. -/
inductive Clock
  | startOf (i : ℕ)
  | endOf (i : ℕ)

/-- A state of the walk lists a vector of the attacker's register for each value of the clock and of two more qubits.
The first of these is 1 for *inactive*, and the second is the *flag*. -/
abbrev WalkState (ι : Type) : Type := Clock → Bool × Bool → Ket ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An operator on those two qubits. -/
def onQubits (M : Op (Bool × Bool)) (φ : Bool × Bool → Ket ι) : Bool × Bool → Ket ι := fun x => ∑ y, M x y • φ y

/-- The mirror of the walk that detects: an active state flips the flag. -/
def flagMirror : Op (Bool × Bool) := controlled fun inactive => if inactive then -1 else basisMap not

/-- The mirror of the walk that finds: a state lingers there, the longer the larger `u` is. The flag is not used. -/
def lingeringMirror (u : ℝ) : Op (Bool × Bool) := reflection u ⊗ₖ 1

namespace BlockSetting
variable (s : BlockSetting ι) (n : ℕ) (mirror : Op (Bool × Bool))

/-- The probability that she accepts after `n` blocks, with the queries `O`. -/
def accepts (O : ℕ → Op ι) : ℝ :=
  outcomeProb (s.block (n - 1) *ᵥ evolve (fun i => O i * s.block i) (n - 1) *ᵥ s.start) s.accepting

/-- Her advantage, for one value of the random variables. -/
def gap : ℝ := |s.accepts n s.O₀ - s.accepts n s.O₁|

/-- The new state on one side of query `i`, from the old states `here` and `across` the query. The crucial part stays and meets
the mirror. Of the rest, the active part crosses by `U`, and the inactive part stays and changes sign. -/
def atQuery (i : ℕ) (U : Op ι) (here across : Bool × Bool → Ket ι) : Bool × Bool → Ket ι := fun x =>
  proj (s.crucial i) *ᵥ onQubits mirror here x + (1 - proj (s.crucial i)) *ᵥ if x.1 then -here x else U *ᵥ across x

/-- Part (1) of a step: release a slice at the start, cross the queries, and change the sign of accepting states at the end. -/
def crossQueries (Ψ : WalkState ι) : WalkState ι
  | .startOf 0 => onQubits (reflection √(2 * n + 1) ⊗ₖ 1) (Ψ (.startOf 0))
  | .startOf (i + 1) => s.atQuery mirror i (s.O i) (Ψ (.startOf (i + 1))) (Ψ (.endOf i))
  | .endOf i =>
    if i + 1 < n then s.atQuery mirror i (s.O i)ᴴ (Ψ (.endOf i)) (Ψ (.startOf (i + 1)))
    else fun x => if x.1 then -Ψ (.endOf i) x else (1 - 2 • proj s.accepting) *ᵥ Ψ (.endOf i) x

/-- Part (2) of a step: active states cross their block, forwards or backwards. -/
def crossBlocks (Ψ : WalkState ι) : WalkState ι
  | .startOf i, (false, flag) => (s.block i)ᴴ *ᵥ Ψ (.endOf i) (false, flag)
  | .endOf i, (false, flag) => s.block i *ᵥ Ψ (.startOf i) (false, flag)
  | clock, (true, flag) => Ψ clock (true, flag)

/-- The state after `t` steps. Only the blocks `i < n` matter: the entries beyond them are never read. -/
def walk : ℕ → WalkState ι
  | 0 => fun | .startOf 0, (true, false) => s.start | _, _ => 0
  | t + 1 => s.crossBlocks (s.crossQueries n mirror (walk t))

/-- The probability p_t that the flag is 1 after `t` steps. -/
def flagProb (t : ℕ) : ℝ :=
  let Ψ := s.walk n flagMirror t
  ∑ i ∈ Finset.range n, ∑ z, (normSq (Ψ (.startOf i) (z, true)) + normSq (Ψ (.endOf i) (z, true)))

/-- The probability that, after `t` steps of the finding walk, the clock is next to a query whose input lies in S. -/
def findProb (u : ℝ) (t : ℕ) : ℝ :=
  let Ψ := s.walk n (lingeringMirror u) t
  ∑ i ∈ Finset.range (n - 1), ∑ x,
    (outcomeProb (Ψ (.endOf i) x) (s.crucial i) + outcomeProb (Ψ (.startOf (i + 1)) x) (s.crucial i))

end BlockSetting

/-- The mean of `f t` when the number `t` of steps is geometric with mean `n`. It is the integral against Mathlib's
`geometricMeasure` (`timeAverage_eq_integral`). -/
def timeAverage (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑' t : ℕ, 1 / (n + 1) * (n / (n + 1)) ^ t * f t

/-- An extractor that succeeds with probability `p t` after `t` steps has **loss at most `L`** against the advantage `Δ`.
The second inequality is the sharper one. If p t ≤ (α + β t)² with α, β ≥ 0, as for a quantum search, it gives
Δ ≤ L (α + β n)² (`LossAtMost.of_search`). -/
def LossAtMost (L : ℝ) (n : ℕ) (Δ : ℝ) (p : ℕ → ℝ) : Prop :=
  Δ ≤ L * timeAverage n p ∧ Δ ≤ L * (timeAverage n fun t => √(p t)) ^ 2

/-- The mean of `f u` when u is drawn from 0, 1, 2, 4, …, 2^(l + 2) with the weights 3/4, 3/2, …, 3/2, 11/4. -/
def lingerAverage (l : ℕ) (f : ℝ → ℝ) : ℝ :=
  (3 / 4 * f 0 + ∑ k ∈ Finset.range (l + 2), 3 / 2 * f (2 ^ k) + 11 / 4 * f (2 ^ (l + 2))) /
    (3 / 4 + (l + 2) * (3 / 2) + 11 / 4)

end OneWayToHiding
