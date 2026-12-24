import Foundations.Machines.TM2
import Foundations.Machines.Poly

/-! A machine model: programs are deterministic multi-stack Turing machines, a word is a
single bit, and the level precedes the input in unary. -/

noncomputable section

namespace Crypto

open Turing

/-- The list of bits of a vector, starting from the least significant one. -/
def Complexity.bitList {n : ℕ} (x : BitVec n) : List Bool := (List.range n).map x.getLsbD

/-- On input `x` the machine outputs `y` in at most `T` steps. -/
def Complexity.Outputs (A : TM2ComputableAux Bool Bool) (x y : List Bool) (T : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime A.tm (x.map A.inputAlphabet.symm) (some (y.map A.outputAlphabet.symm)) T)

theorem Complexity.Outputs.mono {A x y T T'} (h : Complexity.Outputs A x y T) (le : T ≤ T') :
    Complexity.Outputs A x y T' :=
  let ⟨h⟩ := h
  ⟨outputsInTime_mono h le⟩

/-- Functions on bit strings that a Turing machine computes in polynomial time. -/
def Complexity.PolyComputableStr (f : List Bool → List Bool) : Prop :=
  ∃ (A : TM2ComputableAux Bool Bool) (time : ℕ → ℕ), PolyBd time ∧ ∀ x, Outputs A x (f x) (time x.length)

open Complexity

/-- Words are single bits. -/
abbrev Word : Type := Bool

/-- The list of words representing a bit vector. -/
def toWords {n : ℕ} (x : BitVec n) : List Word := bitList x

/-- The oracle names `O` extended by one further name; it plays no role, since programs have no oracles. -/
def Adjoin (O : Type) : Type := Option O

/-- A program consists of a Turing machine. -/
structure Prog (_O _S : Type) : Type 1 where
  machine : TM2ComputableAux Bool Bool

/-- A computational problem: given `input x`, produce `value x`. -/
structure Problem : Type 1 where
  compute ::
  {ι : Type}
  {m : ℕ}
  input : ι → List Word
  value : ι → BitVec m

/-- A time bound. -/
structure Budget : Type where
  time : ℕ

variable {O S : Type}

/-- Every program counts as classical. -/
def Prog.classical (_P : Prog O S) : Prop := True

/-- The encoding of a level `t` with an input `x`: `t` in unary, then a separator bit, then `x`. -/
def levelInput (t : ℕ) (x : List Bool) : List Bool := List.replicate t true ++ false :: x

theorem length_levelInput (t : ℕ) (x : List Bool) : (levelInput t x).length = t + (x.length + 1) := by
  rw [levelInput, List.length_append, List.length_replicate, List.length_cons]

theorem drop_levelInput (t : ℕ) (x : List Bool) : (levelInput t x).drop t.succ = x := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem idxOf_levelInput (t : ℕ) (x : List Bool) : (levelInput t x).idxOf false = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact (List.idxOf_cons ..).trans (congrArg (· + 1) ih)

theorem Complexity.length_bitList {n : ℕ} (x : BitVec n) : (bitList x).length = n := by
  rw [bitList, List.length_map, List.length_range]

open Classical in
/-- For each level and each input, the probability of producing the correct output within the time bound
(which is 0 or 1) is at least `p`. -/
def Prog.Solves (P : Prog O S) (π : ℕ → Problem) (r : ℕ → Budget) (p : Rat) : Prop :=
  ∀ t x, p ≤ if Outputs P.machine (levelInput t ((π t).input x)) (bitList ((π t).value x)) (r t).time then 1 else 0

theorem Prog.solves_one_iff {P : Prog O S} {π : ℕ → Problem} {r : ℕ → Budget} : P.Solves π r 1 ↔
    ∀ t x, Outputs P.machine (levelInput t ((π t).input x)) (bitList ((π t).value x)) (r t).time := by
  refine forall_congr' fun t => forall_congr' fun x => ⟨fun h => Classical.byContradiction fun no => ?_, fun h => ?_⟩
  · rw [ite_eq_right no] at h
    exact absurd h (by decide)
  · exact (ite_eq_left h).symm ▸ Rat.le_refl

end Crypto
