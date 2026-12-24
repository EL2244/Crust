import RamLinearTime.Automata.Gadgets
import RamLinearTime.Automata.Membership
import RamLinearTime.Grandjean

/-!
# The reduction of incompletely specified automata is hard

The paper cites Grandjean for this. The proof of Lemma 8.2 has already done most of the work: an input is in a language of `NTIME(n)` if and
only if some contents of the memory make a fixed term of the addition RAM zero at each of `O(n)` indices. We turn the term into a list of
equations `f(u) = v` (`Gadgets`), copy the list for each index (`Scheme`), and make each equation a transition (`Equations`).
-/

namespace RamLinearTime

namespace Gadgets

open OnAdditionRAM

def allTables : List Fixed := [.low false, .low true, .high false, .high true, .sum false, .sum true, .cap, .bit]

theorem mem_allTables (t : Fixed) : t ∈ allTables := by rcases t with (_ | _) | (_ | _) | (_ | _) | _ | _ <;> decide

/-- Each copy fixes one entry of each table and one cell of the input, and says that the term is zero at one index. -/
abbrev scheme (e : Term) : Scheme Symbol Atom where
  equations := (.memory, .known .position, .known .input) :: (allTables.map (fun t => (.table t, .known .row, .known (.entry t))) ++
    (implies (number 0) (number 0) (atom e) (number 0) ++ equations e))
  nonempty := List.cons_ne_nil _ _
  known u := u matches .known _
  common f := f matches .table _ | .memory

/-- The values of the known atoms in the copy `i`, when there are `K n` indices. -/
def given (x : Input) (r K i : ℕ) : Atom → ℕ
  | .known (.const c) => c % range r
  | .known .length => x.length
  | .known .index => i % (K * x.length)
  | .known .row => i
  | .known (.entry t) => t.eval r i
  | .known .position => i % x.length
  | .known .input => x.entries.getD (i % x.length) 0
  | _ => 0

variable {x : Input} {r K : ℕ}

theorem given_lt (room : x.length < r * r) (i : ℕ) (lt : i < range r) (u : Atom) : given x r K i u < range r := by
  have pos : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt room)
  have length : x.length < range r := room.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have remainder (m : ℕ) : i % m < range r := (Nat.mod_le ..).trans_lt lt
  have entry (t : Fixed) : t.eval r i < range r := by
    cases t with
    | high => exact (Nat.div_le_self ..).trans_lt lt
    | sum odd =>
      exact (Nat.mod_lt _ (by unfold modulus; omega)).trans_le ((Nat.add_le_add_left odd.toNat_le _).trans (Nat.le_mul_self _))
    | _ => exact remainder _
  unfold given
  split
  exacts [Nat.mod_lt _ (by omega), length, remainder _, lt, entry _, remainder _, (entry_le ..).trans_lt length, by omega]

variable {L : Language} (checks : AdditiveChecks L)

/-- In a solution, the function that stands for the memory holds a guess that passes every check. -/
theorem mem_of_solvable (room : checks.term.weight + checks.K * x.length + x.length < r * r)
    (h : (scheme checks.term).Solvable (range r) (given x r checks.K)) : x ∈ L := by
  obtain ⟨val, F, known, common, holds⟩ := h
  have pos : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt room)
  replace room : _ < range r := room.trans_le (Nat.mul_le_mul (by omega) (by omega))
  replace known {i} (lt : i < range r) (k) := known i lt (.known k) rfl
  simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, implies] at holds
  refine checks.sound x (fun j => F 0 .memory (j + x.length)) fun i inside => ?_
  have lt : i < range r := by omega
  have tables (t c) (lt : c < range r) : F i (.table t) c = t.eval r c := by
    simpa only [known lt, given, common c (.table t) rfl, common i (.table t) rfl] using ((holds c lt).2.1 t (mem_allTables t)).1
  have cells : F i .memory = memory x fun j => F 0 .memory (j + x.length) := funext fun j => by
    rw [memory, common i _ rfl]
    split_ifs with input
    · simpa only [known (show j < range r by omega), given, common j .memory rfl, Nat.mod_eq_of_lt input] using (holds j (by omega)).1.1
    · rw [Nat.sub_add_cancel (not_lt.1 input)]
  obtain ⟨-, -, ⟨result, zero, -⟩, gadgets⟩ := holds i lt
  rw [← sound (S := ⟨x, _, i⟩) pos (fun c small => (known lt _).trans (Nat.mod_eq_of_lt small)) (known lt _)
    ((known lt _).trans (Nat.mod_eq_of_lt inside)) tables cells _ (by omega) gadgets]
  exact result.1.symm.trans (zero.1.trans ((known lt _).trans (Nat.zero_mod _)))

/-- A guess that passes every check gives a solution. -/
theorem solvable_of_mem (room : (checks.term.weight + 1) * ((checks.M + checks.K + 1) * x.length) < r * r) (mem : x ∈ L) :
    (scheme checks.term).Solvable (range r) (given x r checks.K) := by
  obtain ⟨g, small, -, passes⟩ := checks.complete x mem
  have pos : 0 < x.length := Nat.zero_lt_of_lt x.two_le
  have sum : (checks.M + checks.K + 1) * x.length = checks.M * x.length + checks.K * x.length + x.length := by ring
  generalize (checks.M + checks.K + 1) * x.length = N at room sum
  rw [Nat.add_one_mul] at room
  let scene (i : ℕ) : Scene := ⟨x, g, i % (checks.K * x.length)⟩
  let val (i : ℕ) := trueValue r (scene i) fun k => given x r checks.K i (.known k)
  refine ⟨val, fun i => trueFunction r (memory x g) (val i), ?_, ?_, fun i lt => ?_⟩
  · rintro i - (k | _) known <;> first | rfl | cases known
  · rintro i (_ | _ | _) common <;> first | rfl | cases common
  have fits := given_lt (x := x) (K := checks.K) (by omega) i lt
  have inside := Nat.mod_lt i (Nat.mul_pos checks.pos pos)
  have faithful : Faithful r (scene i) (fun k => given x r checks.K i (.known k)) N :=
    ⟨fun _ => Nat.mod_eq_of_lt, rfl, rfl, by dsimp only [scene]; omega, by dsimp only [scene]; omega, fun j => (small j).trans (by omega)⟩
  have result : val i (atom checks.term) = 0 := (faithful.value _ (by omega)).1.trans (passes _ inside)
  have zero : val i (number 0) = 0 := Nat.zero_mod _
  simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  exact ⟨⟨ite_eq_left (Nat.mod_lt _ pos), fits (.known .position), fits (.known .input)⟩, fun t _ => ⟨rfl, lt, fits (.known (.entry t))⟩,
    by simp [implies, Holds, trueFunction, result, zero, Nat.zero_lt_of_lt lt], faithful.complete _ (by omega)⟩

theorem num_given {α : Type} {C : ConstTime α} {x : α → Input} {r i : α → ℕ} (hx : C.List fun a => (x a).entries) (hr : C.Num r)
    (hi : C.Num i) (u : Atom) : C.Num fun a => given (x a) (r a) K (i a) u := by
  rcases u with (_ | _ | _ | _ | (_ | _) | _) | _ <;> simp only [given, Fixed.eval, modulus, range] <;> const_time

end Gadgets

open Gadgets in
/-- Every language in `NTIME(n)` reduces to the reduction of automata. The automata have `Θ(n)` states and letters. -/
theorem reduces_automatonReduction {L : Language} (mem : L ∈ NTIME fun n => n) : WordReduces L AutomatonReduction := by
  obtain ⟨checks⟩ := OnAdditionRAM.nonempty_additiveChecks mem
  -- The values of the term are at most `B n < r²`.
  obtain ⟨B, hB⟩ : ∃ B, B = (checks.term.weight + 1) * (checks.M + checks.K + 1) := ⟨_, rfl⟩
  let r (x : Input) := (B * x.length).sqrt + 1
  have room (x : Input) : B * x.length < r x * r x := Nat.lt_succ_sqrt _
  have room' (x : Input) : checks.term.weight + checks.K * x.length + x.length < r x * r x := by
    refine lt_of_le_of_lt ?_ (room x)
    have := Nat.le_mul_of_pos_right checks.term.weight (show 0 < x.length from Nat.zero_lt_of_lt x.two_le)
    simp only [hB, add_mul, mul_add, one_mul, mul_one]
    omega
  let E (x : Input) := (scheme checks.term).repeated (D := range (r x)) (given := given x (r x) checks.K)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (given_lt (Nat.lt_of_add_left_lt (room' x)))
  refine ⟨fun x => (E x).input, fun x => ?correct, ?short, ?fast⟩
  case correct =>
    refine .trans ?_ ((E x).input_mem_iff.trans (Scheme.solvable_repeated_iff ..)).symm
    exact ⟨solvable_of_mem checks (by rw [← mul_assoc, ← hB]; exact room x), mem_of_solvable checks (room' x)⟩
  case short =>
    obtain ⟨copy, size⟩ : ∃ copy, ∀ x, (E x).size = range (r x) * copy := ⟨_, fun _ => rfl⟩
    refine ⟨15 * (16 * B + 9) * copy + 6, fun x => ?_⟩
    have linear : range (r x) ≤ (16 * B + 9) * (x.length + 1) := by
      simp only [range, r]
      linarith [Nat.sqrt_le (B * x.length), Nat.le_mul_self (B * x.length).sqrt, B.zero_le, x.length.zero_le]
    change (E x).automaton.code.length + 1 ≤ _
    rw [Equations.length_code, size]
    linarith [Nat.mul_le_mul_right copy linear, x.length.zero_le]
  case fast =>
    have hx := listed_input Input.entries Input.length
    have hr : Computed Input.entries Input.length r :=
      (Computed.sqrt (f := fun x : Input => B * x.length) (by const_time)
        ⟨B, fun _ => (Nat.sqrt_le_self _).trans (Nat.mul_le_mul_left B (Nat.le_succ _))⟩).add (ConstTime.const _ 1)
    exact (scheme checks.term).list_repeated _ _ (by const_time) fun u _ hi => num_given hx hr hi u

/-- **A natural problem is in `NTIME(n)` and is not easy.** -/
theorem naturalProblem : NaturalProblem :=
  let ⟨_, mem, hard⟩ := exists_hard
  ⟨automatonReduction_mem_NTIME, fun easy => hard ((reduces_automatonReduction mem).eventuallyEasy easy)⟩

end RamLinearTime
