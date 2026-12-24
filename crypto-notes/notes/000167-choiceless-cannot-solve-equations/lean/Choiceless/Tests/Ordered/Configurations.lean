import Shared.Complexity.Machines.Basic
/-! A configuration of a Turing machine is described by finitely many sets of positions, and each of these sets after a
step is given by a bounded formula in the sets before it. -/
namespace Choiceless.Tests
open Complexity TuringMachine

/-- What can be true of a position: a head is there, or a tape has a given symbol there. The state, and whether a 1 has
been printed, are recorded at every position. -/
inductive Feature (M : TuringMachine)
  | state (q : Option (Fin M.states))
  | inputHead
  | head (k : Fin M.tapes)
  | cell (k : Fin M.tapes) (b : Option Bool)
  | printed
deriving Fintype

variable {M : TuringMachine}

/-- The features of a configuration. The work tapes are shifted by the time bound `T`, to avoid negative positions. -/
def features (T : ℕ) (c : M.Config) : Feature M → ℕ → Prop
  | .state q, _ => c.state = q
  | .inputHead, i => c.inputHead = i
  | .head k, i => c.head k = i - T
  | .cell k b, i => c.tape k (i - T) = b
  | .printed, _ => true ∈ c.output

def Initial (T : ℕ) : Feature M → ℕ → Prop
  | .state q, _ => some M.start = q
  | .inputHead, i => 1 = i
  | .head _, i => T = i
  | .cell _ b, _ => none = b
  | .printed, _ => False

theorem initial_iff (x : List Bool) (T : ℕ) (f : Feature M) (i : ℕ) : Initial T f i ↔ features T (M.run x 0) f i := by
  cases f <;> simp [Initial, features, run]
  omega

variable (x : List Bool) (B : ℕ) (C : Feature M → ℕ → Prop)

/-- The state is `q`, the input head reads `b`, and the other heads read `r`. -/
def Reads (q : Fin M.states) (b : Option Bool) (r : Fin M.tapes → Option Bool) : Prop :=
  C (.state (some q)) 0 ∧ (∃ i < B, C .inputHead i ∧ inputCell x i = b) ∧
    ∀ k, ∃ i < B, C (.head k) i ∧ C (.cell k (r k)) i

/-- One more than the change in the position of a head. -/
def shift (d : Move) : ℕ := (d.offset + 1).toNat

/-- The features after the action `a`. -/
def After (a : Action M.states M.tapes) : Feature M → ℕ → Prop
  | .state q, _ => a.next = q
  | .inputHead, i => ∃ j < B, C .inputHead j ∧ i + 1 =
      if j + shift a.inputMove = 0 then 1
      else if x.length + 2 < j + shift a.inputMove then x.length + 2 else j + shift a.inputMove
  | .head k, i => ∃ j < B, C (.head k) j ∧ i + 1 = j + shift (a.move k)
  | .cell k b, i => C (.head k) i ∧ a.write k = b ∨ ¬C (.head k) i ∧ C (.cell k b) i
  | .printed, i => C .printed i ∨ a.print = some true

/-- The features after one step. -/
def Next (f : Feature M) (i : ℕ) : Prop :=
  C (.state none) 0 ∧ C f i ∨ ∃ q b r, Reads x B C q b r ∧ After x B C (M.action q b r) f i

variable {x B C} {T : ℕ} {c : M.Config}

theorem reads_iff (hC : ∀ f, ∀ i < B, (C f i ↔ features T c f i)) (input : c.inputHead < B)
    (heads : ∀ k, ∃ j < B, c.head k = (j : ℤ) - T) (q b r) :
    Reads x B C q b r ↔ c.state = some q ∧ inputCell x c.inputHead = b ∧ (fun k => c.tape k (c.head k)) = r := by
  refine and_congr (hC _ 0 (by omega)) (and_congr ⟨?_, fun h => ⟨_, input, (hC _ _ input).2 rfl, h⟩⟩ ?_)
  · rintro ⟨i, lt, here, rfl⟩
    exact congrArg _ ((hC _ i lt).1 here)
  refine (forall_congr' fun k => ⟨?_, fun h => ?_⟩).trans funext_iff.symm
  · rintro ⟨i, lt, here, holds⟩
    exact (congrArg _ ((hC _ i lt).1 here)).trans ((hC _ i lt).1 holds)
  · obtain ⟨j, lt, e⟩ := heads k
    exact ⟨j, lt, (hC _ j lt).2 e, (hC _ j lt).2 ((congrArg _ e.symm).trans h)⟩

/-- **The formula `Next` describes a step**, as long as the heads are at positions below `B`. -/
theorem next_iff (hC : ∀ f, ∀ i < B, (C f i ↔ features T c f i)) (input : c.inputHead < B)
    (heads : ∀ k, ∃ j < B, c.head k = (j : ℤ) - T) (f : Feature M) {i : ℕ} (lt : i < B) :
    Next x B C f i ↔ features T (M.step x c) f i := by
  have halted : C (.state none) 0 ↔ c.state = none := hC _ 0 (by omega)
  simp only [Next, reads_iff hC input heads, halted, TuringMachine.step]
  cases c.state with
  | none => simpa using hC f i lt
  | some q =>
    simp only [reduceCtorEq, false_and, false_or, Option.some.injEq, and_assoc, exists_and_left, exists_eq_left']
    generalize M.action q _ _ = a
    have at_head {g : Feature M} {j : ℕ} {Q : ℕ → Prop} (lt : j < B) (h : ∀ i, features T c g i ↔ j = i) :
        (∃ i < B, C g i ∧ Q i) ↔ Q j :=
      ⟨fun ⟨i, lt, here, hQ⟩ => (h i).1 ((hC g i lt).1 here) ▸ hQ, fun hQ => ⟨j, lt, (hC g j lt).2 ((h j).2 rfl), hQ⟩⟩
    cases f with
    | state => exact Iff.rfl
    | inputHead =>
      have := a.inputMove.natAbs_offset_le
      have : (shift a.inputMove : ℤ) = a.inputMove.offset + 1 := by unfold shift; omega
      rw [After, at_head (g := .inputHead) input fun _ => Iff.rfl]
      simp only [features]
      split_ifs <;> omega
    | head k =>
      obtain ⟨j, lt, e⟩ := heads k
      have := (a.move k).natAbs_offset_le
      rw [After, at_head lt fun _ => by simp only [features]; omega]
      simp only [features, shift]
      omega
    | cell k b =>
      simp only [After, hC _ i lt, features, eq_comm (a := c.head k)]
      split <;> simp [*]
    | printed => simp [After, hC _ i lt, features]

end Choiceless.Tests
