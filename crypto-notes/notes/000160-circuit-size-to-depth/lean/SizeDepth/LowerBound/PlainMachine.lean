import SizeDepth.Basic
import SizeDepth.LowerBound.Quantifiers

/-!
# The moves of an alternating machine as quantifiers

Step 1 of the proof of Lemma 9.2. We first bring the machine into a plain form, in which it never halts and the input is on
an ordinary tape. Then it accepts if and only if `∃ α₀ ∀ ω₀ ∃ α₁ ∀ ω₁ …` the path that takes the move `αₖ` in an existential
state and `ωₖ` in a universal state is accepting.
-/

namespace SizeDepth

open Complexity Function

namespace Reduction

/-- What determines a step: the state, the cells under the heads, and the choice of the move. -/
structure View (Q τ : Type) where
  state : Q
  read : τ → Option Bool
  choice : Bool

instance {Q τ : Type} [Finite Q] [Finite τ] : Finite (View Q τ) :=
  .of_injective (fun v : View Q τ => (v.state, v.read, v.choice)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-- An alternating machine that never halts, and whose tapes `τ` are all alike. -/
structure PlainMachine (Q τ : Type) where
  start : Q
  /-- The tape that holds the input at the start. -/
  input : τ
  universal : Q → Bool
  accepting : Q → Prop
  next : View Q τ → Q
  write : View Q τ → τ → Option Bool
  move : View Q τ → τ → Move

/-- A tape that holds `x` from the cell 0 on. -/
def tapeOf (x : List Bool) (p : ℤ) : Option Bool := if 0 ≤ p then x[p.toNat]? else none

namespace PlainMachine

structure Config (Q τ : Type) where
  state : Q
  tape : τ → ℤ → Option Bool
  head : τ → ℤ

variable {Q τ : Type} (M : PlainMachine Q τ)

def Config.view (c : Config Q τ) (choice : Bool) : View Q τ := ⟨c.state, fun t => c.tape t (c.head t), choice⟩

def step (c : Config Q τ) (choice : Bool) : Config Q τ where
  state := M.next (c.view choice)
  tape t p := if p = c.head t then M.write (c.view choice) t else c.tape t p
  head t := c.head t + (M.move (c.view choice) t).offset

/-- The existential player can see to it that the state is accepting after `r` more steps. -/
def Wins : (r : ℕ) → Config Q τ → Prop
  | 0, c => M.accepting c.state
  | r + 1, c => Quant (M.universal c.state) fun choice => Wins r (M.step c choice)

/-- Both players propose a move for the step `k`, and the state decides whose proposal counts. -/
def pick (a : ℕ → Bool) (k : ℕ) (q : Q) : Bool := if M.universal q then a (2 * k + 1) else a (2 * k)

variable [DecidableEq τ] (x : List Bool)

def initial : Config Q τ := ⟨M.start, fun t p => if t = M.input then tapeOf x p else none, fun _ => 0⟩

/-- The path on which the players propose the moves `a`. -/
def path (a : ℕ → Bool) : ℕ → Config Q τ
  | 0 => M.initial x
  | k + 1 => M.step (path a k) (M.pick a k (path a k).state)

theorem path_update (a : ℕ → Bool) (b : Bool) {j k : ℕ} (later : 2 * k ≤ j) : M.path x (update a j b) k = M.path x a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [path, ih (by omega), pick, update_of_ne (by omega : 2 * k ≠ j), update_of_ne (by omega : 2 * k + 1 ≠ j)]

theorem wins_iff_quantified {r N : ℕ} (enough : 2 * r ≤ N) (a : ℕ → Bool) :
    M.Wins r (M.initial x) ↔ Quantified (fun a => M.accepting (M.path x a r).state) (inTurns N) a := by
  suffices ∀ left k a, k + left = r → (M.Wins left (M.path x a k) ↔ Quantified (fun a => M.accepting (M.path x a r).state)
      ((List.range' (2 * k) (N - 2 * k)).map fun j => (decide (j % 2 = 1), j)) a) by
    rw [inTurns, List.range_eq_range']
    exact this r 0 a (Nat.zero_add r)
  intro left
  induction left with
  | zero =>
    rintro k a (rfl : k = r)
    refine Iff.symm (quantified_idle (P := fun a => M.accepting (M.path x a k).state) (fun qv mem a b => ?_) a)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mem
    rw [M.path_update x a b (List.mem_range'_1.1 hj).1]
  | succ left ih =>
    intro k a sum
    have round (α ω : Bool) : M.path x (update (update a (2 * k) α) (2 * k + 1) ω) (k + 1) =
        M.step (M.path x a k) (if M.universal (M.path x a k).state then ω else α) := by
      rw [path, M.path_update x _ ω (Nat.le_succ _), M.path_update x _ α le_rfl]
      simp [pick]
    rw [show N - 2 * k = N - 2 * (k + 1) + 1 + 1 by omega, List.range'_succ, List.range'_succ,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    simp only [List.map_cons, Quantified, ← ih (k + 1) _ (by omega), round, Wins,
      decide_eq_false (by omega : ¬2 * k % 2 = 1), decide_eq_true (by omega : (2 * k + 1) % 2 = 1)]
    cases M.universal (M.path x a k).state <;> simp [Quant]

end PlainMachine

end Reduction

namespace AlternatingMachine

open Reduction

deriving instance DecidableEq for StateKind

/-- The input head may not pass the blank cells at the ends of the input. It is at the left one of them if its last
movement was to the left. -/
def clamp : (wentLeft : Bool) → (cell : Option Bool) → Move → Move
  | true, none, .left | false, none, .right => .stay
  | _, _, m => m

/-- Whether the last movement was to the left, after one more step. -/
def remember (wentLeft : Bool) : Move → Bool
  | .left => true
  | .stay => wentLeft
  | .right => false

/-- The positions that the input head can have, given the direction of its last movement. -/
def Possible (n position : ℕ) : (wentLeft : Bool) → Prop
  | true => position ≤ n
  | false => 1 ≤ position ∧ position ≤ n + 1

theorem tapeOf_sub_one (x : List Bool) (i : ℕ) : tapeOf x (i - 1) = TuringMachine.inputCell x i := by
  cases i <;> simp [tapeOf, TuringMachine.inputCell]

theorem clamp_spec {x : List Bool} {i : ℕ} {wentLeft : Bool} (h : Possible x.length i wentLeft) (m : Move) :
    Possible x.length (min (i + m.offset).toNat (x.length + 1)) (remember wentLeft m) ∧
      (min (i + m.offset).toNat (x.length + 1) : ℕ) = i + (clamp wentLeft (TuringMachine.inputCell x i) m).offset := by
  have blank : TuringMachine.inputCell x i = none ↔ i = 0 ∨ x.length < i := by
    cases i <;> simp [TuringMachine.inputCell, Nat.lt_succ_iff]
  generalize TuringMachine.inputCell x i = cell at blank
  cases wentLeft <;> cases cell <;> cases m <;>
    simp only [Possible, remember, clamp, Move.offset, reduceCtorEq, true_iff, false_iff] at h blank ⊢ <;> omega

variable (Z : AlternatingMachine) (x : List Bool)

def act (v : View (Fin Z.states × Bool) (Option (Fin Z.tapes))) : Action Z.states Z.tapes :=
  Z.action v.state.1 (v.read none) (fun k => v.read (some k)) v.choice

/-- The plain form of `Z`. Its state remembers the last movement of the input head, and a halting state is never left. -/
def plain : PlainMachine (Fin Z.states × Bool) (Option (Fin Z.tapes)) where
  start := (Z.start, false)
  input := none
  universal q := Z.kind q.1 = .universal
  accepting q := Z.kind q.1 = .accepting
  next v := if Z.kind v.state.1 = .accepting ∨ Z.kind v.state.1 = .rejecting then v.state
    else ((Z.act v).next, remember v.state.2 (Z.act v).inputMove)
  write v t := t.elim (v.read none) (Z.act v).write
  move v t := t.elim (clamp v.state.2 (v.read none) (Z.act v).inputMove) (Z.act v).move

variable {Z}

/-- A configuration of `Z` as a configuration of the plain machine. -/
def Config.plain (c : Z.Config) (wentLeft : Bool) : PlainMachine.Config (Fin Z.states × Bool) (Option (Fin Z.tapes)) :=
  ⟨(c.state, wentLeft), fun t => t.elim (tapeOf x) c.tape, fun t => t.elim (c.inputHead - 1) c.head⟩

variable {x} {c : Z.Config} {wentLeft : Bool}

theorem plain_step (running : ¬(Z.kind c.state = .accepting ∨ Z.kind c.state = .rejecting))
    (h : Possible x.length c.inputHead wentLeft) (choice : Bool) :
    ∃ left, Possible x.length (Z.step x c choice).inputHead left ∧
      Z.plain.step (c.plain x wentLeft) choice = (Z.step x c choice).plain x left := by
  have spec := clamp_spec h
    (Z.action c.state (TuringMachine.inputCell x c.inputHead) (fun k => c.tape k (c.head k)) choice).inputMove
  refine ⟨_, spec.1, ?_⟩
  simp only [PlainMachine.step, PlainMachine.Config.view, Config.plain, plain, act, step, running, ite_false,
    Option.elim_none, Option.elim_some, tapeOf_sub_one, PlainMachine.Config.mk.injEq, true_and, spec.2]
  refine ⟨funext fun t => funext fun p => ?_, funext fun t => ?_⟩ <;> cases t <;>
    simp only [Option.elim_none, Option.elim_some]
  · by_cases here : p = c.inputHead - 1 <;> simp [here, tapeOf_sub_one]
  · rfl
  · omega

theorem accepts_iff_wins_of_halted (halted : Z.kind c.state = .accepting ∨ Z.kind c.state = .rejecting) (r : ℕ) (d)
    (same : d.state.1 = c.state) : Z.plain.Wins r d ↔ Z.Accepts x c := by
  induction r generalizing d with
  | zero =>
    refine ⟨fun h => .accepting (same ▸ h), fun h => ?_⟩
    cases h <;> simp_all [PlainMachine.Wins, plain]
  | succ r ih => exact quant_const true fun choice => ih _ (by simp [PlainMachine.step, PlainMachine.Config.view, plain, *])

theorem accepts_iff_of_running (running : ¬(Z.kind c.state = .accepting ∨ Z.kind c.state = .rejecting)) :
    Z.Accepts x c ↔ Quant (Z.kind c.state = .universal) fun choice => Z.Accepts x (Z.step x c choice) := by
  rw [accepts_iff]
  cases kind : Z.kind c.state with
  | existential | universal => rfl
  | _ => simp [kind] at running

/-- If all paths halt within `r` steps, then accepting is the same as winning the game of `r` steps on the plain machine. -/
theorem HaltsWithin.wins_iff {r : ℕ} (halts : Z.HaltsWithin x c r) (h : Possible x.length c.inputHead wentLeft) :
    Z.plain.Wins r (c.plain x wentLeft) ↔ Z.Accepts x c := by
  induction halts generalizing wentLeft with
  | halted halted => exact accepts_iff_wins_of_halted halted _ _ rfl
  | @step c r _ ih =>
    by_cases halted : Z.kind c.state = .accepting ∨ Z.kind c.state = .rejecting
    · exact accepts_iff_wins_of_halted halted _ _ rfl
    rw [accepts_iff_of_running halted]
    refine iff_of_eq (congrArg (Quant _) (funext fun choice => propext ?_))
    obtain ⟨left, possible, eq⟩ := plain_step halted h choice
    rw [eq, ih choice possible]

theorem HaltsWithin.wins_initial_iff {r : ℕ} (halts : Z.HaltsWithin x Z.initial r) :
    Z.plain.Wins r (Z.plain.initial x) ↔ Z.Accepts x Z.initial := by
  rw [← halts.wins_iff (wentLeft := false) ⟨le_rfl, Nat.succ_pos _⟩]
  refine iff_of_eq (congrArg _ (congrArg₂ _ (funext fun t => ?_) (funext fun t => ?_))) <;> cases t <;> rfl

end AlternatingMachine

end SizeDepth
