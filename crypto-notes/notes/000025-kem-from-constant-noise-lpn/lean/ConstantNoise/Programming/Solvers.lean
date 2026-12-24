import ConstantNoise.Definitions.Problems
import ConstantNoise.Programming.Rules
import ConstantNoise.Programming.Wiring

/-!
# From a routine to a program that solves a problem

The two reductions are written as routines, but the assumptions speak of programs for the machine. This file closes the
distance: `Routine.solvesLPN` and `Procedure.solvesSD` turn a routine that succeeds with probability 0.500001 into a
program, of almost the same cost and memory, that succeeds with probability above 1/2. The difference pays for the
inexact sampling.
-/

noncomputable section
namespace ConstantNoise
open Complexity
variable {σ α Q Name : Type} [Store σ] [Bits α] {src : Source} {P : Code} {k l M T : ℕ} {c : Cost}

/-! ## The samples of LPN -/

/-- The secret of LPN counts as a part of the state. It is not in memory: it determines the samples. -/
structure Secret (k : ℕ) where
  value : Str k

def Secret.source (s : Secret k) : Source := ⟨k + 1, (lpnSample s.value).map tape⟩

instance : Store (Secret k) := ⟨Empty, Empty.elim, fun src _ s => src = s.source⟩

instance : IsEmpty (Slot (Secret k)) := ⟨Empty.elim⟩

instance : IsEmpty (Slot Unit) := ⟨Empty.elim⟩

theorem mem_support_lpnSample (s : Str k) (y : Str k × F2) : y ∈ (lpnSample s).support := by
  refine Law.mem_support_bind.2 ⟨y.1, mem_support_unif _, Law.mem_support_map.2 ⟨y.2 - y.1 ⬝ᵥ s, ?_, by simp⟩⟩
  rw [Law.mem_support, mass_bernoulliBit (by norm_num) (by norm_num)]
  split <;> norm_num

/-- Draw a sample, and copy it from the answer array. -/
theorem Routine.sample :
    Routine (fun (s : Secret k) (_ : α) => (lpnSample s.value).map fun y => (s, y)) ⟨2 * k + 3, 3, k + 1, 2 * k + 3⟩ := by
  intro lay top start input _ _ _
  obtain ⟨order, bits⟩ := Wired.order (α := Str k × F2)
  have lt (j) : (order j).val < k + 1 := by simpa using (order j).2
  refine ⟨[.query (), .compute (fun x _ => x) (k + 1) (.fixed 4 top) (.fixed 2 0) (.fixed 2 0), .release 2], k + 1,
    2 * k + 3, fun j => top + order j, by simp, fun j => .inr (.inr (by have := lt j; dsimp only; omega)), trivial,
    fun P ⟨ask, copy, release, _⟩ src stack s a m ready _ => ?_⟩
  obtain rfl : src = s.source := ready.holds
  -- The answer array is blank before and after, so it counts as room.
  refine (Leads.restore_in_time (W' := lay.writable top (k + 1) ∪ {p | p.space = 2}) (room := stack.length + 1)
    (post := fun y m' => (y.1 = s ∧ OnWires (fun j => top + order j) y.2 m') ∧ ∀ p : Position, p.space = 2 → m' p = none) ?_
    fun _ _ now p hp new =>
      have answer : p.space = 2 := hp.resolve_left new
      (now.2 p answer).trans (ready.blank p (.inl answer)).symm).mono
    (fun _ => id) le_rfl le_rfl fun _ _ _ _ now => ⟨congrArg Secret.source now.1.1.symm, now.1.2⟩
  -- The query leaves a sample in the answer array. It is copied, and the array is released.
  have first := Leads.instruction (src := s.source) (W := lay.writable top (k + 1) ∪ {p | p.space = 2}) (m := m)
    (μ := lpnSample s.value) (post := fun y m' => ∀ j, m'.read answerArray (order j) = bit j y) ask le_rfl
    (Nat.lt_succ_self stack.length) ofBits
    (by simp only [Instruction.outside, Secret.source, Law.map_map, ofBits_tape, Law.map_id])
    fun x => ⟨mem_support_lpnSample _ _, fun p hp => ite_eq_right fun h => hp (.inr h.1), fun j => by
      rw [← bits, tape_ofBits _ (order j).2]
      simp [Instruction.effect, Memory.read, Memory.write, answerArray, Source.oracles, Secret.source, lt j]⟩
  refine (first.bind (t' := max 1 (k + 1) + 1) fun y _ m' _ now => ?_).le
    (by simp only [Instruction.cost, Source.oracles, Secret.source]; omega)
  refine Leads.compute (a := stack) (t := 1) copy (by omega)
    (fun _ p hp => lay.write_same le_rfl le_rfl p fun h => hp (.inl h)) ?_
  exact Leads.step (t := 0) release (by simp) (fun _ => rfl) (fun p hp => ite_eq_right fun h => hp (.inr h))
    (.pure ⟨⟨rfl, fun j => (Memory.wire_write_add (lt j)).trans (now j)⟩, fun p h => ite_eq_left h⟩)

/-! ## From stretches of a run to the machine -/

/-- The instructions `translate i` do with the given oracles what the instructions `i` do with the source. -/
structure Translates (src : Source) (oracles : Name → Oracle Q) (answer : List Q → Q → Law Tape)
    (translate : Instruction Unit → Instruction Name) : Prop where
  cost : ∀ i, (translate i).cost oracles = i.cost src.oracles
  effect : ∀ i m x, (translate i).effect oracles m x = i.effect src.oracles m x
  lines : ∀ i m line, (translate i).nextLines m line = i.nextLines m line
  run : ∀ i m next earlier, ∃ later, ((translate i).behaviour oracles m next).run answer earlier =
    (i.outside src).bind fun x => (next x).run answer later

variable {oracles : Name → Oracle Q} {answer : List Q → Q → Law Tape} {translate : Instruction Unit → Instruction Name}
  {win : Tape → Prop} {stack : List ℕ} {m : Memory} {v : ℝ}

open Classical in
/-- The program halts within the bounds, and wins with probability at least `v`. -/
def Wins (src : Source) (P : Code) (M : ℕ) (win : Tape → Prop) : List ℕ → Memory → ℕ → ℝ → Prop :=
  Gets src P (MemoryBelow M) fun stack m _ v => stack = [] ∧ MemoryBelow M [] m ∧ v ≤ if win (m.read outputArray) then 1 else 0

/-- Such a program has a behaviour in the sense of the cost model. -/
theorem Wins.runs (h : Wins src P M win stack m T v) (same : Translates src oracles answer translate) :
    ∃ A, Runs oracles (P.map translate) M stack m T A := by
  induction h with
  | done h => exact h.1 ▸ ⟨_, .halt h.2.1⟩
  | @step line stack m T v i _ safe text fits _ _ ih =>
    choose next runs using ih
    rw [← Nat.add_sub_cancel' fits, ← same.cost]
    exact ⟨_, .step (next := next) safe (by simp [text]) (by simpa only [same.cost, same.effect, same.lines] using runs)⟩

/-- This behaviour wins with the promised probability. -/
theorem Wins.le_pr {A : Strategy Q} {T' : ℕ} (h : Wins src P M win stack m T v)
    (same : Translates src oracles answer translate) (runs : Runs oracles (P.map translate) M stack m T' A)
    (earlier : List Q) : v ≤ (A.run answer earlier).pr win := by
  induction runs generalizing T v earlier with
  | halt => cases h with | done h => exact h.2.2
  | @step line stack m _ i' next _ text _ ih =>
    cases h with
    | done h => cases h.1
    | @step _ _ _ _ _ i value _ text' _ le rest =>
      obtain rfl : translate i = i' := by simpa [text'] using text
      obtain ⟨later, e⟩ := same.run i m next earlier
      rw [e, Law.pr_bind]
      exact le.trans (Law.ex_mono _ fun x => ih x (by rw [same.effect, same.lines]; exact rest x) later)

/-- A stretch that leads to the halt is a whole run. Its memory consists of the positions in `W` and its room. -/
theorem Leads.wins {X : Type} {μ : Law X} {post : X → Memory → Prop} {good : X → Prop} {W : Finset Position} {room : ℕ}
    (h : Leads src P W room T stack [] m μ post) (blank : ∀ p ∉ W, m p = none) (memory : W.card + room < M)
    (output : ∀ x m', post x m' → (good x ↔ win (m'.read outputArray))) :
    Wins src P M win stack m T (μ.pr good - T * slack) := by
  classical
  unfold Leads at h
  refine (h (fun x => if good x then 1 else 0) (fun _ => by positivity) fun _ => by split <;> norm_num).relax
    le_rfl le_rfl ?_ ?_
  · rintro stack m' ⟨new, small, untouched⟩
    refine ⟨W ∪ new, fun p hp => ?_, by have := Finset.card_union_le W new; omega⟩
    rw [Finset.mem_union, not_or] at hp
    exact untouched p hp.1 hp.2 (blank p hp.1)
  · rintro _ m' _ v _ v' le ⟨rfl, same, x, -, now, value⟩
    exact ⟨rfl, ⟨W, fun p hp => (same p hp).trans (blank p hp), by simp; omega⟩,
      le.trans (value.trans_eq (if_congr (output x m' now) rfl rfl))⟩

/-- The first `n` positions at the empty address of the space `z`. -/
def firstPositions (z n : ℕ) : Finset Position :=
  (Finset.range n).map ⟨fun i => ⟨z, [], i⟩, fun _ _ e => congrArg Position.offset e⟩

theorem mem_firstPositions {z n : ℕ} {p : Position} (space : p.space = z) (address : p.address = []) (lt : p.offset < n) :
    p ∈ firstPositions z n :=
  Finset.mem_map.2 ⟨_, Finset.mem_range.2 lt, show ⟨z, [], p.offset⟩ = p by rw [← space, ← address]⟩

theorem card_firstPositions (z n : ℕ) : (firstPositions z n).card = n := by
  rw [firstPositions, Finset.card_map, Finset.card_range]

/-- The input, the wires and the output take as many positions as they have bits. -/
theorem exists_footprint (inputs wires outputs : ℕ) : ∃ W : Finset Position, W.card ≤ inputs + wires + outputs ∧
    firstPositions 0 inputs ⊆ W ∧ firstPositions 4 wires ⊆ W ∧ firstPositions 3 outputs ⊆ W := by
  classical
  refine ⟨firstPositions 0 inputs ∪ firstPositions 4 wires ∪ firstPositions 3 outputs, ?_,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right⟩
  refine ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans_eq ?_
  simp only [card_firstPositions]

/-- A whole program: set the constants, copy the input to wires, run the routine, and copy its output. -/
theorem Routine.wins [Format α] [Wired α] [IsEmpty (Slot σ)] {f : σ → α → Law (σ × Str l)} (h : Routine f c)
    (memory : c.wires + c.room + 2 * bitLength α + 2 * l + 4 ≤ M) : ∃ P : Code, P.length ≤ c.length + l + 4 ∧
      ∀ src s a (good : Str l → Prop), (∀ tables, Store.Holds src tables s) →
        Wins src P M (fun y => good (y.take l)) [0] (Memory.write (fun _ => none) inputArray (bitLength α) (tape a))
          (c.time + bitLength α + 2 * l + 4) ((f s a).pr (good ·.2) - (c.time + bitLength α + 2 * l + 4 : ℕ) * slack) := by
  classical
  obtain ⟨order, bits⟩ := Wired.order (α := α)
  let lay : Layout σ := ⟨isEmptyElim, 5, isEmptyElim, isEmptyElim, by omega⟩
  obtain ⟨code, used, room, _, sizes, -, ⟨-, rfl⟩, run⟩ := RoutineOn.pack h (stringOrder l) lay (2 + bitLength α) 2
    (fun j => 2 + order j) (by omega) (fun j => Nat.add_lt_add_left (order j).2 _) trivial
  simp only [Cost.add_time, Cost.add_length, Cost.add_wires, Cost.add_room] at sizes
  let P : Code := .compute (fun _ _ => 1) 1 (.fixed 4 1) (.fixed 4 0) (.fixed 4 0) ::
    .compute (fun x _ => x) (bitLength α) (.fixed 4 2) (.fixed 0 0) (.fixed 0 0) ::
    (code ++ [.compute (fun x _ => x) l (.fixed 3 0) (.fixed 4 (2 + bitLength α)) (.fixed 4 0), .ret])
  refine ⟨P, by simp [P]; omega, fun src s a good holds => ?_⟩
  obtain ⟨one, copyIn, text⟩ : At P 0 P := at_iff.2 fun j i e => by rwa [Nat.zero_add]
  obtain ⟨text, copyOut, ret, -⟩ := at_append.1 text
  -- Every position that is written outside the routine's own room is in `W`.
  obtain ⟨W, card_W, inputs, wires, outputs⟩ := exists_footprint (bitLength α) (2 + bitLength α + used) l
  have outside {z n first count x} {m : Memory} (sub : firstPositions z n ⊆ W) (le : first + count ≤ n) :
      ∀ p ∉ (W : Set Position), m.write ⟨z, [], first⟩ count x p = m p :=
    fun p hp => ite_eq_right fun h => hp (sub (mem_firstPositions h.1 h.2.1 (h.2.2.2.trans_le le)))
  have whole : Leads src P W (0 + 1 + room) (1 + (max 1 (bitLength α) + (c.time + l + (max 1 l + 1)))) [0] []
      (Memory.write (fun _ => none) inputArray (bitLength α) (tape a)) (f s a) fun y m => (m.read outputArray).take l = y.2 := by
    refine Leads.compute one (by simp) (fun _ => outside wires (by omega)) ?_
    refine Leads.compute copyIn (by simp) (fun _ => outside wires (by omega)) ?_
    refine Leads.bind (f := Law.pure) ((run P text src [] s a _ ⟨fun b => ?_, holds _, fun p hp => ?_⟩ fun j => ?_).mono
      (fun p hp => hp.elim (fun h => wires (mem_firstPositions h.1 h.2.1 h.2.2.2)) fun ⟨z, _⟩ => isEmptyElim z) le_rfl le_rfl
      fun _ _ _ _ => id) fun y _ m _ now => ?_
    · rcases F2.eq_zero_or_one b with rfl | rfl <;>
        simp [Operand.position, Memory.wire, Memory.write, inputArray, show (1 : F2).val = 1 from rfl]
    · have : p.space ≠ 4 ∧ p.space ≠ 0 := by change _ ∨ 5 ≤ _ at hp; omega
      simp [Operand.position, Memory.write, inputArray, this]
    · refine (Memory.wire_write_add (order j).2).trans ?_
      simp [Operand.position, Memory.read, Memory.write, inputArray, bits]
    refine Leads.compute (t := 1) copyOut (by simp) (fun _ => outside outputs (by omega))
      (.ret ret (by simp) (funext fun i => Eq.trans (b := m.wire (2 + bitLength α + i)) ?_ (now.2 ⟨i, ()⟩)))
    simp [Operand.position, Memory.read, Memory.write, outputArray, Memory.wire]
  exact (whole.le (t' := c.time + bitLength α + 2 * l + 4) (by omega)).wins (outside inputs (by omega)) (by omega)
    fun y m output => by rw [output]

/-- Replace the instruction that asks for a sample. -/
def Instruction.withQuery (query : Instruction Name) : Instruction Unit → Instruction Name
  | .query _ => query
  | .compute f l target a b => .compute f l target a b
  | .draw l target => .draw l target
  | .release space => .release space
  | .jump line => .jump line
  | .jumpIf bit line => .jumpIf bit line
  | .call line => .call line
  | .ret => .ret

theorem slack_small {t : ℕ} (h : t ≤ 2 ^ 251) : t * slack < 0.000001 := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) slack_pos.le).trans_lt ?_
  rw [slack]; norm_num

/-- A routine that finds the secret is a solver for LPN. -/
theorem Routine.solvesLPN {f : Secret k → Unit → Law (Secret k × Str k)} {cost : ℝ} (h : Routine f c) (short : k ≤ 2 ^ 16)
    (time : c.time ≤ 2 ^ 250) (total : (c.time + c.length + 2 ^ 20 : ℕ) ≤ cost) (memory : c.wires + c.room + 2 ^ 20 ≤ M)
    (success : 0.500001 ≤ (unif (Str k)).ex fun s => (f ⟨s⟩ ()).pr (·.2 = s)) : LPNSolvable k cost M := by
  obtain ⟨P, length, wins⟩ := (h.comp_proj (IsProj.const (α := Str 0) ())).wins (M := M)
    (σ := Secret k) (by simp; omega)
  replace wins (s : Str k) := wins _ ⟨s⟩ 0 (· = s) fun _ => rfl
  have same (s : Str k) : Translates (Secret.source ⟨s⟩) (sampleOracle k) (fun _ _ => (lpnSample s).map tape) id := by
    refine ⟨fun i => ?_, fun i _ _ => by cases i <;> rfl, fun _ _ _ => rfl, fun i _ _ earlier => ?_⟩
    · cases i <;> simp [Instruction.cost, sampleOracle, Source.oracles, Secret.source]
    · cases i <;> exact ⟨_, rfl⟩
  obtain ⟨A, runs⟩ := (wins 0).runs (same 0)
  refine ⟨A, ⟨_, _, (Nat.cast_le.2 ?_).trans total, fun a => Subsingleton.elim 0 a ▸ runs⟩, ?_⟩
  · simp; omega
  refine lt_of_lt_of_le ?_ (Law.ex_mono _ fun s => (wins s).le_pr (same s) runs [])
  rw [Law.ex_sub, Law.ex_const]
  linarith [slack_small (t := c.time + bitLength (Str 0) + 2 * k + 4) (by simp; omega)]

/-- A procedure that marks the hidden rows is a solver for SD. -/
theorem Procedure.solvesSD {n w : ℕ} {f : (Fin n → Str k) × Str k → Law (Str n)} {cost : ℝ} (h : Procedure f c)
    (short : n * k + k + n ≤ 2 ^ 36) (time : c.time ≤ 2 ^ 250) (total : (c.time + c.length + 2 ^ 40 : ℕ) ≤ cost)
    (memory : c.wires + c.room + 2 ^ 40 ≤ M)
    (success : 0.500001 ≤ (unif (Fin n → Str k)).ex fun H => (uniformSet n w).ex fun x =>
      (f (H, syndrome x H)).pr fun y => ∀ i, y i = 1 ↔ i ∈ x) : SDSolvable n k w cost M := by
  have input : bitLength ((Fin n → Str k) × Str k) = n * k + k := by simp
  obtain ⟨P, length, wins⟩ := Routine.wins (M := M) (σ := Unit) h (by omega)
  replace wins (a good) := wins ⟨0, .pure 0⟩ () a good fun _ => trivial
  -- There is no oracle, so a request for a sample of no bits becomes an instruction that does nothing.
  have same : Translates ⟨0, .pure 0⟩ (Empty.elim : Empty → Oracle Empty) (fun _ => Empty.elim)
      (Instruction.withQuery (.compute (fun x _ => x) 0 (.fixed 2 0) (.fixed 2 0) (.fixed 2 0))) := by
    refine ⟨fun i => by cases i <;> rfl, fun i m x => ?_, fun i _ _ => by cases i <;> rfl,
      fun i _ _ earlier => by cases i <;> exact ⟨earlier, rfl⟩⟩
    cases i with
    | query =>
      exact funext fun p => (ite_eq_right fun h => Nat.not_lt_zero _ h.2.2.2).trans (ite_eq_right fun h => Nat.not_lt_zero _ h.2.2.2).symm
    | _ => rfl
  choose A runs using fun a => (wins a fun _ => True).runs same
  refine ⟨A, ⟨_, _, (Nat.cast_le.2 ?_).trans total, runs⟩, ?_⟩
  · rw [List.length_map]; omega
  refine lt_of_lt_of_le ?_ (Law.ex_mono _ fun H => Law.ex_mono _ fun x =>
    (wins (H, syndrome x H) fun y => ∀ i, y i = 1 ↔ i ∈ x).le_pr same (runs _) [])
  simp only [Law.ex_sub, Law.ex_const, Law.pr_map]
  linarith [slack_small (t := c.time + bitLength ((Fin n → Str k) × Str k) + 2 * n + 4) (by omega)]

end ConstantNoise
