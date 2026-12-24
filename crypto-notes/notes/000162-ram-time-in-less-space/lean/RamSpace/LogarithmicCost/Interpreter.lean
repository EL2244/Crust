import RamSpace.LogarithmicCost.Arithmetic
import RamSpace.LogarithmicCost.Statement

/-!
# A word RAM runs a RAM with logarithmic cost

Each instruction takes work in proportion to its cost. So time `t` becomes time `O(t)`, with numbers of size `O(t)` in the words.
The word RAM stops after a given number of instructions, so that its words cannot overflow.
-/

namespace RamSpace.LogarithmicCost

open Complexity.WordRAM

variable {x : List Bool} {v : View}

/-! ## One instruction -/

/-- `a := X[i]` -/
def fetch (i : ℤ) : Cmd Name := constant i ;; follow

theorem does_fetch (i : ℤ) : Does x (fetch i) i.natAbs v { v with a := v.X i } := ((does_constant i).seq does_follow :)

/-- `X[d] := a` -/
def assign (d : ℤ) : Cmd Name := save ;; constant d ;; write

theorem does_assign (d : ℤ) : Does x (assign d) d.natAbs v { v with a := d, b := v.a, X := Function.update v.X d v.a } :=
  (does_save.seq ((does_constant d).seq does_write)).mono (by omega)

def Instruction.code : Instruction → Cmd Name
  | const d z => constant z ;; assign d
  | add d i j => fetch j ;; save ;; fetch i ;; combine false ;; assign d
  | sub d i j => fetch j ;; save ;; fetch i ;; combine true ;; assign d
  | load d i => fetch i ;; follow ;; assign d
  | store i j => fetch j ;; save ;; fetch i ;; write
  | read d => constant 0 ;; append (symbol / .const 2) ;; append symbol ;; advance ;; assign d
  | jumpIfPositive i target => fetch i ;; .ite positive (goto target) .skip

/-- Between two instructions the registers are zero. -/
def Config.view (c : Config) (left : ℕ) : View := { pc := c.pc, X := c.X, position := c.position, left }

/-- The work that goes into the constants in the text of an instruction. -/
def Instruction.overhead : Instruction → ℕ
  | add d i j | sub d i j => d.natAbs + i.natAbs + j.natAbs
  | const i j | load i j | store i j => i.natAbs + j.natAbs
  | read d => d.natAbs
  | jumpIfPositive i target => i.natAbs + target

theorem does_code (i : Instruction) (c : Config) (l : ℕ) :
    ∃ a b, Does x i.code (i.overhead + 4 * i.cost c.X) { c.view l with pc := c.pc + 1 } { (i.exec x c).view l with a, b } := by
  cases i <;> simp only [Instruction.overhead, Instruction.cost, Instruction.code, Instruction.exec, Config.view, Config.assign]
  case const d z => exact ⟨_, _, ((does_constant z).seq (does_assign d)).mono (by omega)⟩
  case add d i j | sub d i j =>
    exact ⟨_, _, ((does_fetch j).seq <| does_save.seq <| (does_fetch i).seq <| (does_combine _ rfl).seq (does_assign d)).mono
      (by dsimp only; omega)⟩
  case load d i => exact ⟨_, _, ((does_fetch i).seq (does_follow.seq (does_assign d))).mono (by omega)⟩
  case store i j => exact ⟨_, _, ((does_fetch j).seq <| does_save.seq <| (does_fetch i).seq does_write).mono (by omega)⟩
  case read d =>
    have half {v z} (h : Gives x symbol v z) : Gives x (symbol / .const 2) v (z / 2) := fun _ _ _ shows => by simp [h shows]
    refine ⟨d, x[c.position]?.elim 0 fun b => b.toNat + 1, (((does_constant 0).seq <| (does_append (half gives_symbol)).seq <|
      (does_append gives_symbol).seq <| does_advance.seq (does_assign d)).mono (by omega)).cast ?_⟩
    dsimp only
    rcases x[c.position]? with _ | _ | _ <;> rfl
  case jumpIfPositive i target =>
    split
    next pos => exact ⟨_, _, ((does_fetch i).seq (.yes tests_positive (by exact pos) (does_goto target))).mono (by omega)⟩
    next neg => exact ⟨_, _, ((does_fetch i).seq (.no tests_positive (by exact neg) .skip)).mono (by omega)⟩

/-! ## The program -/

variable (p : List Instruction)

/-- Look for the current instruction among the first `n`, and carry it out. -/
def dispatch : (n : ℕ) → Cmd Name
  | 0 => .skip
  | n + 1 => .ite (.eq (.var .pc) (.const n)) (goto (n + 1) ;; p[n]?.elim .skip Instruction.code ;; constant 0 ;; save) (dispatch n)

/-- A bound on the work for each unit of cost. -/
def slowdown : ℕ := p.length + (p.map Instruction.overhead).sum + 5

def interpreter : Cmd Name := .while (running p.length) (dispatch p p.length ;; countDown)

variable {p}

theorem does_dispatch {c : Config} {i : Instruction} (current : p[c.pc]? = some i) {l n : ℕ} (lt : c.pc < n) :
    Does x (dispatch p n) (c.pc + 1 + (i.overhead + 4 * i.cost c.X)) (c.view l) ((i.exec x c).view l) := by
  induction n, lt using Nat.le_induction with
  | base =>
    obtain ⟨a, b, code⟩ := does_code (x := x) i c l
    rw [dispatch, current]
    exact .yes (tests_pc_eq _) rfl ((does_goto (v := c.view l) _).seq <| code.seq <| (does_constant 0).seq does_save :)
  | succ n lt ih => exact .no (tests_pc_eq n) (Nat.ne_of_lt lt) ih

theorem does_interpreter (n : ℕ) (c : Config) : ∃ t l, c.time + t = ((step p x)^[n] c).time ∧
    Does x (interpreter p) (slowdown p * t) (c.view n) (((step p x)^[n] c).view l) := by
  induction n generalizing c with
  | zero => exact ⟨0, 0, rfl, .done (tests_running _) fun h => h.2 rfl⟩
  | succ n ih =>
    rcases current : p[c.pc]? with _ | i
    · rw [Function.iterate_fixed (by simp only [step, current])]
      exact ⟨0, _, rfl, .done (tests_running _) fun h => (List.getElem?_eq_none_iff.1 current).not_gt h.1⟩
    obtain ⟨t, l, time, rest⟩ := ih (step p x c)
    rw [Function.iterate_succ_apply]
    generalize (step p x)^[n] (step p x c) = c' at time rest
    simp only [step, current] at time rest
    have lt := (List.getElem?_eq_some_iff.1 current).1
    refine ⟨i.cost c.X + t, l, by omega, (Does.again (tests_running _) ⟨lt, n.succ_ne_zero⟩
      ((does_dispatch current lt).seq does_countDown) rest).mono ?_⟩
    have overhead := List.le_sum_of_mem (List.mem_map_of_mem (f := Instruction.overhead) (List.mem_of_getElem? current))
    have pos : 0 < i.cost c.X := by cases i <;> simp [Instruction.cost]
    rw [slowdown]
    linarith [Nat.le_mul_of_pos_right (p.length + (p.map Instruction.overhead).sum) pos]

/-- Has the program halted with the answer `b`? The register `a` holds `X[0]`. -/
def verdict (p : List Instruction) (b : Bool) : Expr Name :=
  .not (.lt (.var .pc) (.const p.length)) * if b then .not (.not positive) else .not positive

/-- Draw a bound on the number of instructions, plant the roots of the trie, run the program, and print whether it has halted
with the answer `b`. -/
def simulator (p : List Instruction) (b : Bool) : Cmd Name :=
  (.draw .left (.const 0) ;; .set .count (.const 2) ;; .put .key (.const 1) (.const 3) ;; .put .child (.const 3) (.const 1) ;;
    .put .negative (.const 1) (.const 1)) ;;
  (interpreter p ;; follow) ;; .print (verdict p b)

/-- The simulator for `n` instructions takes time `O(n)` plus a multiple of their cost, and stores only numbers of that size. -/
theorem simulator_ends (b : Bool) (x : List Bool) {B n : ℕ} {r : List ℕ} {c : Config} (drawn : r.headD 0 = n)
    (run : (step p x)^[n] start = c) (room : 2 * (n + slowdown p * c.time) + 4 ≤ B) :
    (simulator p b).Ends B (.init (x.map Bool.toNat) r) fun s =>
      s.output = [(decide (p.length ≤ c.pc ∧ b = decide (0 < c.X 0))).toNat] ∧ s.time ≤ n + slowdown p * c.time := by
  obtain ⟨u, l, time, does⟩ := does_interpreter (p := p) (x := x) n start
  rw [run] at time does
  obtain rfl : u = c.time := (zero_add u).symm.trans time
  have planted : Shows x n (fun i => -i) (((((State.set (.init (x.map Bool.toNat) r.tail) Name.left n).set .count 2).put
      .key 1 3).put .child 3 1).put .negative 1 1) (start.view n) := by
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, n.zero_le, Nat.le_add_left .., n.zero_le, n.zero_le, le_rfl⟩ <;>
      simp [State.init, start, Config.view]
    exact .roots
  rw [simulator, Cmd.ends_seq]
  simp only [Cmd.ends_seq (c := .draw ..), Cmd.ends_seq (c := .set ..), Cmd.ends_seq (c := .put ..), Cmd.ends_draw, Cmd.ends_set,
    Cmd.ends_put, Expr.eval, Nat.mod_zero, show (State.init (N := Name) (x.map Bool.toNat) r).stream.headD 0 = n from drawn]
  refine ⟨by omega, by omega, by omega, by omega, by omega, Cmd.ends_seq.2 <| (does.seq does_follow planted (by omega)).mono ?_⟩
  rintro s ⟨val, shows⟩
  have accepts : positive.eval s ≠ 0 ↔ 0 < c.X 0 := tests_positive shows
  have pc : s.var .pc = c.pc := shows.pc
  refine Cmd.ends_print.2 ⟨?_, shows.time_le⟩
  rw [← not_iff_not, not_not] at accepts
  by_cases halted : p.length ≤ c.pc <;> by_cases pos : 0 < c.X 0 <;> cases b <;>
    simp [verdict, shows.output, pc, accepts, ← Nat.not_le, halted, pos]

/-! ## Runs that are cut off -/

theorem iterate_eq_of_halted {m n : ℕ} (hm : p.length ≤ ((step p x)^[m] start).pc) (le : m ≤ n) :
    (step p x)^[n] start = (step p x)^[m] start := by
  rw [← Nat.sub_add_cancel le, Function.iterate_add_apply,
    Function.iterate_fixed (by simp only [step, List.getElem?_eq_none hm])]

/-- A program that has not halted has paid for each of its instructions. -/
theorem le_time (k n : ℕ) (running : ((step p x)^[n] start).pc < p.length) : n ≤ ((step p x)^[k + n] start).time := by
  induction k with
  | zero =>
    rw [zero_add]
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have earlier : ((step p x)^[n] start).pc < p.length :=
        Nat.lt_of_not_le fun halted => halted.not_gt (iterate_eq_of_halted halted n.le_succ ▸ running)
      have := ih earlier
      rw [Function.iterate_succ_apply', step, List.getElem?_eq_getElem earlier]
      generalize p[((step p x)^[n] start).pc] = i
      cases i <;> simp only [Instruction.cost] <;> omega
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply', step]
    split
    exacts [le_add_right ih, ih]

variable {K : Complexity.Lang} {t : ℕ → ℕ} {n : ℕ}

open Classical in
theorem Decides.answer (h : Decides p K t) (halted : p.length ≤ ((step p x)^[n] start).pc) :
    ((step p x)^[n] start).time ≤ t x.length ∧ decide (0 < ((step p x)^[n] start).X 0) = decide (x ∈ K) := by
  obtain ⟨m, halted', fast, answer⟩ := h x
  rw [← iterate_eq_of_halted halted (le_max_left n m), iterate_eq_of_halted halted' (le_max_right n m)]
  exact ⟨fast, decide_eq_decide.2 answer⟩

theorem Decides.halted (h : Decides p K t) (lt : t x.length < n) : p.length ≤ ((step p x)^[n] start).pc := by
  obtain ⟨m, halted, fast, -⟩ := h x
  refine Nat.le_of_not_lt fun running => ?_
  have := le_time m n running
  rw [iterate_eq_of_halted halted (Nat.le_add_right ..)] at this
  omega

/-- An instruction makes the longest number longer by at most one bit, so `n` instructions cost `O(n²)`. -/
theorem time_le (n : ℕ) : (∀ i, (((step p x)^[n] start).X i).natAbs < 2 ^ (slowdown p + n)) ∧
    ((step p x)^[n] start).time ≤ n * (1 + 2 * (slowdown p + n)) := by
  induction n with
  | zero => exact ⟨fun _ => Nat.two_pow_pos _, Nat.zero_le _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← add_assoc, pow_succ]
    generalize (step p x)^[n] start = c at ih
    obtain ⟨short, time⟩ := ih
    have sizes (i) := Nat.size_le.2 (short i)
    have more : n * (1 + 2 * (slowdown p + n)) + (1 + 2 * (slowdown p + n)) ≤ (n + 1) * (1 + 2 * (slowdown p + n + 1)) := by
      nlinarith
    have longer (i) : (c.X i).natAbs < 2 ^ (slowdown p + n) * 2 := by have := short i; omega
    rcases current : p[c.pc]? with _ | i <;> simp only [step, current]
    · exact ⟨longer, by omega⟩
    have overhead : i.overhead + 5 ≤ 2 ^ (slowdown p + n) := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := Instruction.overhead) (List.mem_of_getElem? current))
      exact le_trans (by unfold slowdown; omega) Nat.lt_two_pow_self.le
    have assign (d z : ℤ) (lt : z.natAbs < 2 ^ (slowdown p + n) * 2) (j) :
        (Function.update c.X d z j).natAbs < 2 ^ (slowdown p + n) * 2 := by
      rw [Function.update_apply]
      split
      exacts [lt, longer j]
    refine ⟨?_, ?_⟩
    · cases i with
      | const d z => exact assign _ _ (by simp only [Instruction.overhead] at overhead; omega)
      | add d i j | sub d i j => exact assign _ _ (by have := short i; have := short j; omega)
      | load | store => exact assign _ _ (longer _)
      | read d => exact assign _ _ (by rcases x[c.position]? with _ | _ | _ <;> simp only [Option.elim, Bool.toNat, cond] <;> omega)
      | jumpIfPositive => exact longer
    · cases i with
      | const | read => simp only [Instruction.cost]; omega
      | add _ i j | sub _ i j | store i j => have := sizes i; have := sizes j; simp only [Instruction.cost]; omega
      | load _ i => have := sizes i; have := sizes (c.X i); simp only [Instruction.cost]; omega
      | jumpIfPositive i => have := sizes i; simp only [Instruction.cost]; omega

end RamSpace.LogarithmicCost
