import RamLinearTime.Automata.Merging
import RamLinearTime.Programming.ConstTime

/-!
# From equations to an automaton

We are given equations `f(u) = v` between unknown functions, constants and unknown values. The automaton has a state for each constant,
and no two of these can be merged. We allow no more classes than that, so every other state has to be merged with a constant, which
gives it a value. A letter then acts on the values as a function, and a transition is an equation.
-/

namespace RamLinearTime

/-- The equations `function ℓ (argument ℓ) = value ℓ` for `ℓ < size`. Arguments and values are names: those less than `constants` stand for
themselves, and the others are unknowns. -/
structure Equations where
  (size constants : ℕ)
  (function argument value : ℕ → ℕ)
  constants_pos : 0 < constants
  constants_le : constants ≤ size
  names_lt : ∀ ℓ, function ℓ < size ∧ argument ℓ < size ∧ value ℓ < size

namespace Equations

variable (E : Equations)

def Solvable : Prop :=
  ∃ (val : ℕ → ℕ) (F : ℕ → ℕ → ℕ), (∀ u, val u < E.constants) ∧ (∀ c < E.constants, val c = c) ∧
    ∀ ℓ < E.size, F (E.function ℓ) (val (E.argument ℓ)) = val (E.value ℓ)

/-- The name `u` is the state `u + 1`, and the function `f` is the letter `f + 2`. On the constants, the letter 0 does nothing, and the
letter 1 counts down to the accepting state 0. Each equation has a state of its own, and a letter by which that state is reached. -/
def transitionsAt (ℓ : ℕ) : List (ℕ × ℕ × ℕ) :=
  let c := ℓ % E.constants
  [(c + 1, 0, c + 1), (c + 1, 1, c), (E.constants, ℓ + E.size + 2, ℓ + E.size + 1),
    (ℓ + E.size + 1, 0, E.argument ℓ + 1), (ℓ + E.size + 1, E.function ℓ + 2, E.value ℓ + 1)]

abbrev automaton : IncompleteDFA where
  states := 2 * E.size + 1
  letters := 2 * E.size + 2
  start := E.constants
  accepting := [0]
  transitions := (List.range E.size).flatMap E.transitionsAt

variable {E}

theorem Solvable.reducesTo (h : E.Solvable) : E.automaton.ReducesTo (E.constants + 1) := by
  obtain ⟨val, F, val_lt, fixed, solves⟩ := h
  have pos := E.constants_pos
  have le := E.constants_le
  let merge (q : ℕ) := if q = 0 then 0 else if q ≤ E.size then val (q - 1) + 1 else val (E.argument (q - 1 - E.size)) + 1
  have merge_lt (q) : merge q < E.constants + 1 := by simp only [merge]; split_ifs <;> simp [val_lt]
  have constant (c) (lt : c < E.constants + 1) : merge c = c := by have := fixed (c - 1); simp only [merge]; split_ifs <;> omega
  have name (u) (lt : u < E.size) : merge (u + 1) = val u + 1 := by simp [merge, Nat.add_one_le_iff, lt]
  have own (q) (lt : E.size < q) : merge q = val (E.argument (q - 1 - E.size)) + 1 := by simp only [merge]; split_ifs <;> omega
  have accepting (q) : q ∈ [0] ↔ merge q ∈ [0] := by simp only [merge]; split_ifs <;> simp [*]
  clear_value merge
  let small (c a : ℕ) :=
    if a = 0 then c else if a = 1 then c - 1 else if a < E.size + 2 then F (a - 2) (c - 1) % E.constants + 1 else merge (a - 1)
  have small_lt (c) (lt : c < E.constants + 1) (a) : small c a < E.constants + 1 := by
    simp only [small]
    split_ifs
    exacts [lt, by omega, Nat.succ_lt_succ (Nat.mod_lt _ pos), merge_lt _]
  let step (q a : ℕ) :=
    if E.size + 2 ≤ a then a - 1
    else if E.size < q ∧ a = 0 then E.argument (q - 1 - E.size) + 1
    else if E.size < q ∧ q ≤ 2 * E.size ∧ a = E.function (q - 1 - E.size) + 2 then E.value (q - 1 - E.size) + 1
    else small (merge q) a
  refine IncompleteDFA.reducesTo_of_merge step small merge (by dsimp only; omega) (fun q a lt => ?_) merge_lt small_lt ?_ accepting
    fun q a => ?_
  · have := E.names_lt (q - 1 - E.size)
    have := small_lt _ (merge_lt q) a
    dsimp only [step] at lt ⊢
    split_ifs <;> omega
  · simp only [List.forall_mem_flatMap, List.mem_range, transitionsAt, List.forall_mem_cons]
    intro ℓ lt
    have names := E.names_lt ℓ
    have inside := Nat.mod_lt ℓ pos
    generalize ℓ % E.constants = c at inside
    simp [step, small, constant (c + 1) (by omega), show ¬ E.size < c + 1 by omega, names.1.not_ge]
    omega
  · obtain ⟨function, argument, value⟩ := E.names_lt (q - 1 - E.size)
    simp only [step]
    split_ifs with reach copy apply
    · simp only [small]; split_ifs <;> omega
    · rw [name _ argument, own q copy.1, copy.2]; rfl
    · simp [name _ value, own q apply.1, apply.2.2, small, function, solves _ (show q - 1 - E.size < E.size by omega),
        Nat.mod_eq_of_lt (val_lt _)]
    · exact constant _ (small_lt _ (merge_lt q) a)

theorem solvable_of_reducesTo (h : E.automaton.ReducesTo (E.constants + 1)) : E.Solvable := by
  obtain ⟨step, merge, Reachable, completes, start, reachable, accepting, commutes⟩ := h.nonempty_merging
  simp only [List.forall_mem_flatMap, List.mem_range, transitionsAt, List.forall_mem_cons] at completes
  simp only [List.mem_singleton] at accepting
  dsimp only at start reachable commutes
  have le := E.constants_le
  have counts {c} (lt : c < E.constants) : step (c + 1) 0 = c + 1 ∧ step (c + 1) 1 = c := by
    simpa only [Nat.mod_eq_of_lt lt] using (completes c (by omega)).imp_right And.left
  have constant {c} (le : c ≤ E.constants) : Reachable c := by
    induction le using Nat.decreasingInduction with
    | self => exact start
    | of_succ c lt ih => exact (counts lt).2 ▸ reachable ih (by omega)
  -- The constants are told apart by counting down, so each class has exactly one of them.
  have apart {c c'} (le : c ≤ E.constants) (le' : c' ≤ E.constants) (eq : merge c = merge c') : c = c' := by
    induction c generalizing c' with
    | zero => exact ((accepting (constant le) (constant le') eq).1 rfl).symm
    | succ c ih =>
      rcases c' with _ | c'
      · exact (accepting (constant le) (constant le') eq).2 rfl
      have down := commutes (a := 1) (constant le) (constant le') eq (by omega)
      rw [(counts le).2, (counts le').2] at down
      rw [ih (by omega) (by omega) down]
  have onto : Function.Surjective fun c : Fin (E.constants + 1) => merge c :=
    Finite.surjective_of_injective fun c c' eq => Fin.ext (apart c.is_le c'.is_le eq)
  choose value value_le merged using fun q => show ∃ c ≤ E.constants, merge c = merge q from
    (onto (merge q)).elim fun c eq => ⟨c, c.is_le, eq⟩
  have value_eq {q q'} (eq : merge q = merge q') : value q = value q' := apart (value_le q) (value_le q') (by rw [merged, merged, eq])
  have fixed {c} (le : c ≤ E.constants) : value c = c := apart (value_le c) le (merged c)
  refine ⟨fun u => value (u + 1) - 1, fun f c => value (step (c + 1) (f + 2)) - 1,
    fun u => (Nat.sub_le_sub_right (value_le _) 1).trans_lt (Nat.sub_lt E.constants_pos Nat.one_pos),
    fun c lt => congrArg (· - 1) (fixed lt), fun ℓ lt => ?_⟩
  -- The state of an equation is merged with a constant `c`. By the letter 0, so is its argument.
  obtain ⟨-, -, reach, copy, apply, -⟩ := completes ℓ lt
  have own : Reachable (ℓ + E.size + 1) := reach ▸ reachable start (by omega)
  obtain ⟨_ | c, le, eq⟩ : ∃ c ≤ E.constants, merge c = merge (ℓ + E.size + 1) := ⟨_, value_le _, merged _⟩
  · cases (accepting (constant le) own eq).1 rfl
  have argument := value_eq (commutes (a := 0) (constant le) own eq (by omega))
  have result := value_eq (commutes (a := E.function ℓ + 2) (constant le) own eq (by have := E.names_lt ℓ; omega))
  rw [(counts le).1, copy, fixed le] at argument
  simp only [← argument, Nat.add_sub_cancel, result, apply]

variable (E)

theorem length_code : E.automaton.code.length = 15 * E.size + 5 := by
  simp [IncompleteDFA.code, List.length_flatMap, transitionsAt, List.map_const']
  omega

/-- The question whether the automaton has an equivalent one with a state for each constant, and one to accept. -/
def input : Input where
  entries := (E.constants + 1) :: E.automaton.code
  two_le := by simp [length_code]
  small := by
    have le := E.constants_le
    rw [List.length_cons, length_code]
    simp only [IncompleteDFA.code, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range,
      transitionsAt, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨by omega, by omega, by omega, by omega, by simp, by omega, fun ℓ lt => ?_⟩
    have := E.names_lt ℓ
    have := Nat.mod_le ℓ E.constants
    omega

theorem input_mem_iff : E.input ∈ AutomatonReduction ↔ E.Solvable := by
  refine ⟨fun ⟨I, k, eq, reduces⟩ => ?_, fun h => ⟨_, _, rfl, h.reducesTo⟩⟩
  obtain ⟨rfl, same⟩ := List.cons.inj eq
  exact solvable_of_reducesTo (IncompleteDFA.code_injective same ▸ reduces)

end Equations

/-- Each entry of the input is found in constant time from the equations. -/
theorem ConstTime.list_input {α : Type} {C : ConstTime α} {E : α → Equations} (size : C.Num fun a => (E a).size)
    (constants : C.Num fun a => (E a).constants) (function : C.Array fun a => (E a).function)
    (argument : C.Array fun a => (E a).argument) (value : C.Array fun a => (E a).value) : C.List fun a => (E a).input.entries := by
  have rows : C.List fun a => (List.range (E a).size).flatMap fun ℓ => ((E a).transitionsAt ℓ).flatMap fun e => [e.1, e.2.1, e.2.2] := by
    refine .flatMap 15 size (fun _ _ => rfl) fun i hi => ?_
    simp only [Equations.transitionsAt, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    const_time
  simp only [Equations.input, IncompleteDFA.code, List.flatMap_assoc]
  const_time

end RamLinearTime
