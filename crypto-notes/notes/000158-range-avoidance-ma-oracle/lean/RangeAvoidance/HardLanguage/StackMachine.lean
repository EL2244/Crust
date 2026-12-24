import RangeAvoidance.Definitions
import Shared.Complexity.Boolean.Basic

/-!
# Circuits as programs for a stack machine (Lemma 11.1)

The usual description of a circuit spends two addresses on each gate. If the gates are listed by depth-first search from
the output, then each gate is met for the first time along one wire, and that wire needs no address: the value is on top
of the stack. So one address for each gate is enough, and the bound `2 ^ m / m` loses no constant factor.
-/

noncomputable section

namespace RangeAvoidance.Stack

open Complexity

/-- The stack, the arguments of the next gate, all values computed so far, and the addresses that are still to be used. -/
abbrev State : Type := List Bool × List Bool × List Bool × List ℕ

/-- The instruction 3 is an oracle gate, and the instructions 4 to 19 are the functions of two arguments. -/
def gateValue (answer : Bool) (args : List Bool) (op : ℕ) : Bool :=
  if op = 3 then answer
  else (op - 4).testBit ((if args.getD 0 false = true then 2 else 0) + if args.getD 1 false = true then 1 else 0)

/-- The instruction 0 does nothing, 1 pushes the value at the next address, and 2 moves a value from the stack to the
arguments. Any other is a gate, whose value is pushed and remembered. `answer` is what the oracle says of the arguments. -/
def step (answer : Bool) (S : State) (op : ℕ) : State :=
  if op = 0 then S
  else if op = 1 then (S.2.2.1.getD (S.2.2.2.headD 0) false :: S.1, S.2.1, S.2.2.1, S.2.2.2.tail)
  else if op = 2 then (S.1.tail, S.1.headD false :: S.2.1, S.2.2)
  else (gateValue answer S.2.1 op :: S.1, [], S.2.2.1 ++ [gateValue answer S.2.1 op], S.2.2.2)

def run (A : Lang) (ops : List ℕ) (S : State) : State := ops.foldl (fun S => step (A.boolIndicator S.2.1) S) S

/-- The result of a program on the input `x`. At first the machine remembers the two constants and the input. -/
def result (A : Lang) (ops addresses : List ℕ) (x : List Bool) : Bool :=
  (run A ops ([], [], false :: true :: x, addresses)).1.headD false

variable {A : Lang}

theorem run_append (ops ops' : List ℕ) (S : State) : run A (ops ++ ops') S = run A ops' (run A ops S) := List.foldl_append

theorem run_idle (k : ℕ) (S : State) : run A (List.replicate k 0) S = S := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem run_move (v stack args : List Bool) (rest : List Bool × List ℕ) :
    run A (List.replicate v.length 2) (v ++ stack, args, rest) = (stack, v.reverse ++ args, rest) := by
  induction v generalizing args with
  | nil => rfl
  | cons b v ih => rw [List.reverse_cons, List.append_assoc]; exact ih (b :: args)

/-- Every gate has an instruction. -/
theorem exists_instruction {g : Gate} (h : g.arity ≤ 2 ∨ ∀ y, g.fn y = A.boolIndicator (List.ofFn y)) :
    ∃ op, op < 17 ∧ ∀ y, gateValue (A.boolIndicator (List.ofFn y)) (List.ofFn y) (op + 3) = g.fn y := by
  rcases h with binary | oracle
  · let f (a b : Bool) := g.fn fun i => if i.val = 0 then a else b
    obtain ⟨t, lt, t₀, t₁, t₂, t₃⟩ := (by decide : ∀ p q r s : Bool, ∃ t < 16,
      Nat.testBit t 0 = p ∧ Nat.testBit t 1 = q ∧ Nat.testBit t 2 = r ∧ Nat.testBit t 3 = s)
      (f false false) (f false true) (f true false) (f true true)
    refine ⟨t + 1, by omega, fun y => ?_⟩
    have read : g.fn y = f ((List.ofFn y).getD 0 false) ((List.ofFn y).getD 1 false) := congrArg g.fn <| funext fun i => by
      have entry : y i = (List.ofFn y).getD i.val false := by simp
      have := i.2
      split
      · next zero => rw [entry, zero]
      · rw [entry, show i.val = 1 by omega]
    rw [read, gateValue]
    cases (List.ofFn y).getD 0 false <;> cases (List.ofFn y).getD 1 false <;> assumption
  · exact ⟨0, by omega, fun y => (oracle y).symm⟩

/-! ## Depth-first search -/

variable {m : ℕ} (C : Circuit (Fin m) Unit)

/-- The wires whose values the machine remembers, once it has computed the gates `done`. -/
def known (done : List (Fin C.size)) : List (Source (Fin m) C.size) :=
  .const false :: .const true :: List.ofFn .input ++ done.map .gate

/-- What some gates count toward the size of the circuit. -/
def cost (gates : List (Fin C.size)) : ℕ := (gates.map fun j => if (C.gate j).arity ≤ 2 then 1 else (C.gate j).arity).sum

theorem cost_append (l l' : List (Fin C.size)) : cost C (l ++ l') = cost C l + cost C l' := by simp [cost]

/-- Whichever gates have been computed, a program pushes the values of the wires `ws`. It computes further gates, all
before the gate number `n`, and uses one address for each wire and one for each unit of their cost. -/
def Pushable (A : Lang) (n : ℕ) (ws : List (Source (Fin m) C.size)) : Prop :=
  ∀ done : List (Fin C.size), done.Nodup → ∃ (ops addresses : List ℕ) (new : List (Fin C.size)),
    (done ++ new).Nodup ∧ (∀ j ∈ new, j.val < n) ∧ (∀ op ∈ ops, op < 20) ∧ (∀ k ∈ addresses, k < m + C.size + 2) ∧
    ops.length ≤ ws.length + 4 * cost C new ∧ addresses.length ≤ ws.length + cost C new ∧
    ∀ x stack rest, run A ops (stack, [], (known C done).map (C.wire x), addresses ++ rest) =
      ((ws.map (C.wire x)).reverse ++ stack, [], (known C (done ++ new)).map (C.wire x), rest)

variable {C} {n : ℕ}

theorem Pushable.mono {ws} (h : Pushable C A n ws) {n' : ℕ} (le : n ≤ n') : Pushable C A n' ws := fun done nodup =>
  let ⟨ops, addresses, new, nodup, lt, rest⟩ := h done nodup
  ⟨ops, addresses, new, nodup, fun j hj => (lt j hj).trans_le le, rest⟩

theorem pushable_of_forall {ws} (h : ∀ w ∈ ws, Pushable C A n [w]) : Pushable C A n ws := by
  induction ws with
  | nil => exact fun done nodup => ⟨[], [], [], by simp [nodup, run]⟩
  | cons w ws ih =>
    intro done nodup
    obtain ⟨ops, adds, new, nodup, early, valid, small, short, few, runs⟩ := h w List.mem_cons_self done nodup
    obtain ⟨ops', adds', new', nodup, early', valid', small', short', few', runs'⟩ :=
      ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _ nodup
    refine ⟨ops ++ ops', adds ++ adds', new ++ new', List.append_assoc .. ▸ nodup,
      List.forall_mem_append.2 ⟨early, early'⟩, List.forall_mem_append.2 ⟨valid, valid'⟩,
      List.forall_mem_append.2 ⟨small, small'⟩, ?_, ?_, fun x stack rest => ?_⟩
    · simp only [List.length_append, cost_append, List.length_cons, List.length_nil] at short ⊢; omega
    · simp only [List.length_append, cost_append, List.length_cons, List.length_nil] at few ⊢; omega
    · rw [run_append, List.append_assoc, runs, runs']
      simp

/-- A wire whose value is remembered is pushed by its address. Any other comes from a gate, whose arguments are pushed
first. -/
theorem pushable_wire (allowed : C.Over fun g => g.arity ≤ 2 ∨ ∀ y, g.fn y = A.boolIndicator (List.ofFn y)) (n : ℕ) :
    ∀ w, (∀ j, w = .gate j → j.val < n) → Pushable C A n [w] := by
  induction n using Nat.strongRecOn with | ind n ih => ?_
  intro w early done nodup
  by_cases mem : w ∈ known C done
  · obtain ⟨k, lt, eq⟩ := List.getElem_of_mem mem
    have few : done.length ≤ C.size := by simpa using nodup.length_le_card
    refine ⟨[1], [k], [], by simpa using nodup, by simp, by simp, ?_, by simp, by simp, fun x stack rest => ?_⟩
    · simp [known] at lt ⊢; omega
    · simp [run, step, lt, eq]
  obtain ⟨j, rfl, fresh⟩ : ∃ j, w = .gate j ∧ j ∉ done := by
    rcases w with i | (_ | _) | j <;> simp [known] at mem
    exact ⟨j, rfl, mem⟩
  have before := early j rfl
  obtain ⟨ops, adds, new, nodup, early, valid, small, short, few, runs⟩ :=
    pushable_of_forall (ws := List.ofFn (C.arg j)) (fun w hw => ih j before w fun i eq =>
      let ⟨a, ha⟩ := List.mem_ofFn.1 hw; C.acyclic j a i (ha.trans eq)) done nodup
  obtain ⟨op, lt, value⟩ := exists_instruction (allowed j)
  have own : cost C [j] = if (C.gate j).arity ≤ 2 then 1 else (C.gate j).arity := by simp [cost]
  rw [List.length_ofFn] at short few
  refine ⟨ops ++ List.replicate (C.gate j).arity 2 ++ [op + 3], adds, new ++ [j], ?_, ?_, ?_, small, ?_, ?_,
    fun x stack rest => ?_⟩
  · rw [← List.append_assoc]
    refine List.nodup_append.2 ⟨nodup, by simp, fun i hi _ hj eq => ?_⟩
    obtain rfl := eq.trans (List.mem_singleton.1 hj)
    exact (List.mem_append.1 hi).elim fresh fun h => lt_irrefl _ (early i h)
  · exact List.forall_mem_append.2 ⟨fun i hi => (early i hi).trans before, by simpa using before⟩
  · refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨valid, ?_⟩, ?_⟩ <;> simp <;> omega
  · simp only [List.length_append, List.length_replicate, List.length_singleton, cost_append, own]; split <;> omega
  · simp only [List.length_singleton, cost_append, own]; split <;> omega
  · have args : (List.ofFn (C.arg j)).map (C.wire x) = List.ofFn fun a => C.wire x (C.arg j a) := List.map_ofFn
    have move := run_move (A := A) (List.ofFn fun a => C.wire x (C.arg j a)).reverse stack []
    rw [List.length_reverse, List.length_ofFn, List.reverse_reverse, List.append_nil] at move
    have gate : C.wire x (.gate j) = (C.gate j).fn fun a => C.wire x (C.arg j a) := C.value_eq x j
    rw [run_append, run_append, runs, args, move]
    simp [run, step, value, known, gate]

/-- A circuit of size `s` is a program of `4 s + 1` instructions and `s + 1` addresses. Padding does no harm. -/
theorem exists_program {f : (Fin m → Bool) → Bool} {s : ℕ} (h : InOracleSize A f s) :
    ∃ ops addresses : List ℕ, (∀ op ∈ ops, op < 20) ∧ (∀ k ∈ addresses, k < m + s + 2) ∧ ops.length ≤ 4 * s + 1 ∧
      addresses.length ≤ s + 1 ∧ ∀ k rest x, result A (ops ++ List.replicate k 0) (addresses ++ rest) (List.ofFn x) = f x := by
  obtain ⟨C, eval, allowed, size⟩ := h
  obtain ⟨ops, adds, new, nodup, -, valid, small, short, few, runs⟩ :=
    pushable_wire allowed C.size (C.out ()) (fun j _ => j.2) [] List.nodup_nil
  have cheap : cost C new ≤ s := by
    rw [cost, ← List.sum_toFinset _ (show new.Nodup from nodup)]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans size
  have gates : C.size ≤ s := le_trans (by simp) ((Finset.sum_le_sum (f := fun _ => 1) fun j _ => by split <;> omega).trans size)
  rw [List.length_singleton] at short few
  refine ⟨ops, adds, valid, fun k hk => by have := small k hk; omega, by omega, by omega, fun k rest x => ?_⟩
  have start : (known C []).map (C.wire x) = false :: true :: List.ofFn x := by
    simp only [known, List.map_nil, List.append_nil, List.map_cons, List.map_ofFn]; rfl
  rw [result, run_append, run_idle, ← start, runs, ← eval, C.eval_eq]
  rfl

end RangeAvoidance.Stack
