import WalkingOut.Oracle.Eve.Ideal.Answers
import WalkingOut.Oracle.Eve.Turns

/-!
# The ideal experiment (Section 10.5)

Epochs are counted from 0 here, and from 1 in the paper. Epoch `e` consists of turn `e` of the protocol, which is its
step 0, and a *stage* of Eve's, whose steps 1, 2, ... are *probes*. In a probe she picks a *heavy* item, which is one
that the speaker is likely to hold, asks for it, and publishes the answers. In the ideal experiment the speaker answers
all the queries of the epoch, including hers.

A party is `false` for Alice and `true` for Bob. Its randomness is a pair of coins and a tape, and `ω` is the
randomness of both.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Cryptography Forest
open scoped Classical

/-- A protocol, with Eve's advice and her parameters. -/
structure Attack (W : Forest) (Cn M : Type) : Type extends Turns W Cn M where
  /-- Her advice is a restriction: the cells `U` have their values from `x₀`. -/
  U : Finset W.Cell
  x₀ : W.Config
  /-- The cut-off `θ_i` of her Height queries after `i` turns. It falls from stage to stage. -/
  cutOff : ℕ → ℕ
  /-- Her threshold `ε_i` after `i` turns: the probability that makes an item heavy. It rises from stage to stage. -/
  ε : ℕ → ℝ
  /-- The number of probes in epoch `e`, the paper's `q_(e+1)`. -/
  probes : ℕ → ℕ

/-- Eve's view, together with what she can deduce from it. -/
@[ext] structure View (W : Forest) (Cn M : Type) : Type where
  table : Table W
  messages : List M
  /-- The randomness of a party that fits what she has seen. -/
  Fits : Bool → Cn × W.Config → Prop
  /-- The notes that the party has with this randomness. -/
  notes : Bool → Cn × W.Config → Notes W
  /-- And its latest output. -/
  output : Bool → Cn × W.Config → M

/-- The result of a step. -/
inductive Result (W : Forest) (M : Type) : Type
  /-- The output of a turn. -/
  | output (m : M)
  /-- A probe of the item `i` has found a label and bounds on its height. -/
  | found (i : Item W) (a : W.Answer)
  /-- No item was worth a probe. -/
  | nothing

variable {W : Forest} {Cn M : Type}

/-- The output, if the step was a turn. -/
def Result.output? : Result W M → Option M
  | .output m => some m
  | _ => none

/-- The table after a step. A probe publishes its cell, if it has one, its label and the bounds. -/
def Table.publish (b : Table W) : Result W M → Table W
  | .found i (label, bounds) =>
    { b with
      cells := fun c => if i = .inl c then some label else b.cells c
      listed := fun h => b.listed h ∨ h = label
      heights := fun h t => b.heights h t ∨ h = label ∧ bounds t }
  | _ => b

/-- A probe asks for the child if the item is a cell, and then for the height of the label. -/
def probe (M : Type) (θ : ℕ) : Option (Item W) → QueryAlg W.Query W.Answer (Result W M)
  | none => .ret .nothing
  | some (.inl c) => .ask (.inl c) fun child => .ask (.inr (child.1, θ)) fun a => .ret (.found (.inl c) a)
  | some (.inr h) => .ask (.inr (h, θ)) fun a => .ret (.found (.inr h) a)

/-- The number of queries of step `j` of an epoch, if a turn makes `n`. -/
def cost (n : ℕ) : ℕ → ℕ
  | 0 => n
  | _ + 1 => 2

/-- The number `N` of queries of the whole experiment. -/
def Attack.totalQueries (T : Attack W Cn M) (n : ℕ) : ℕ := ∑ e ∈ Finset.range T.count, (n + 2 * T.probes e)

/-- Eve's first view, in which the table holds only her advice. -/
def Attack.start (T : Attack W Cn M) : View W Cn M where
  table := { U := T.U, x₀ := T.x₀, cells := fun _ => none, listed := fun _ => False, heights := fun _ _ => False }
  messages := []
  Fits _ _ := True
  notes _ _ := { entries := ∅, tossed := fun _ => False, heights := fun _ _ => False, seen := ∅ }
  output _ _ := T.init

/-- The unpublished items that the party `S` holds if its randomness is `v`. -/
def View.unpublished (s : View W Cn M) (S : Bool) (v : Cn × W.Config) : Finset (Item W) :=
  {i ∈ items v.2 (s.notes S v) | ¬s.table.Has i}

variable [Finite Cn] [Nonempty Cn]

/-! ## Heavy items -/

/-- The distribution of a party's randomness, given the view. -/
def View.given (s : View W Cn M) (S : Bool) : Law (Cn × W.Config) := (unif _).cond (s.Fits S)

/-- The item is unpublished, and given the view it is in the notes of `S` with probability at least `ε`. -/
def View.Heavy (s : View W Cn M) (S : Bool) (ε : ℝ) (i : Item W) : Prop := ε ≤ (s.given S).pr (i ∈ s.unpublished S ·)

/-- No item of `S` is heavy. -/
def View.Light (s : View W Cn M) (S : Bool) (ε : ℝ) : Prop := ∀ i, ¬s.Heavy S ε i

namespace Attack
variable (T : Attack W Cn M) (s : View W Cn M) (e j : ℕ)

/-- A heavy item of the speaker of epoch `e`, if there is one. -/
def heavyItem : Option (Item W) := if h : ∃ i, s.Heavy (T.speaker e) (T.ε (e + 1)) i then some h.choose else none

/-! ## One step -/

/-- The algorithm of a step of epoch `e`. -/
def algorithm : (j : ℕ) → (coins : Cn) → QueryAlg W.Query W.Answer (Result W M)
  | 0, coins => (T.program e coins s.messages).map .output
  | _ + 1, _ => probe M (T.cutOff (e + 1)) (T.heavyItem s e)

/-- Its result and the speaker's new notes, when the speaker has the randomness `v` and makes up the answers. -/
def idealStep (v : Cn × W.Config) : Result W M × Notes W :=
  idealRun s.table v.2 (T.algorithm s e j v.1) (s.notes (T.speaker e) v)

/-- The queries of that step, each with the notes before it. -/
def queries (v : Cn × W.Config) : List (Notes W × W.Query) :=
  trace s.table v.2 (T.algorithm s e j v.1) (s.notes (T.speaker e) v)

/-- What Eve sees of a result. -/
def visible : Result W M → Result W M
  | .output m => .output (T.announce e m)
  | r => r

/-- Her view after a step in which she sees `r`. This tells her something about the speaker only. -/
def observe (r : Result W M) : View W Cn M where
  table := s.table.publish r
  messages := s.messages ++ r.output?.toList
  Fits S v := s.Fits S v ∧ (S = T.speaker e → T.visible e (T.idealStep s e j v).1 = r)
  notes S v := if S = T.speaker e then (T.idealStep s e j v).2 else s.notes S v
  output S v := if S = T.speaker e then (T.idealStep s e j v).1.output?.getD (s.output S v) else s.output S v

/-- Her view after a step, when the parties have the randomness `ω`. -/
abbrev next (ω : Bool → Cn × W.Config) : View W Cn M :=
  T.observe s e j (T.visible e (T.idealStep s e j (ω (T.speaker e))).1)

/-! ## The whole experiment -/

variable (ω : Bool → Cn × W.Config)

/-- **The ideal experiment:** Eve's view before step `j` of epoch `e`. -/
def view : (e j : ℕ) → View W Cn M
  | 0, 0 => T.start
  | e + 1, 0 => view e (T.probes e + 1)
  | e, j + 1 => T.next (view e j) e j ω

/-- Her view at the end. -/
abbrev finalView : View W Cn M := T.view ω T.count 0

/-- The notes of the party `S` at the end. -/
def finalNotes (S : Bool) : Notes W := (T.finalView ω).notes S (ω S)

/-- Its output at the end, which is its key. -/
def finalOutput (S : Bool) : M := (T.finalView ω).output S (ω S)

theorem view_start : T.view ω 0 0 = T.start := by rw [view]

theorem view_epoch : T.view ω (e + 1) 0 = T.view ω e (T.probes e + 1) := by rw [view]

theorem view_step : T.view ω e (j + 1) = T.next (T.view ω e j) e j ω := by rw [view]

end Attack
end WalkingOut.Oracle.Ideal
