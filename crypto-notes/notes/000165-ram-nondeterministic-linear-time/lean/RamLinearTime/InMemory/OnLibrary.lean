import RamLinearTime.Definitions.InMemory
import RamLinearTime.Separation

/-!
# The word RAM of Definition 4.1 on the library's machine

A machine with its input in memory is a register machine whose first register and first cells do not start at zero. So the library's
machine follows it step by step.
-/

namespace RamLinearTime.InMemory

/-- The operation of the library's machine with the same name. -/
def Op.library : Op → Complexity.WordRAM.Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .shiftLeft => .shiftLeft
  | .shiftRight => .shiftRight
  | .and => .and
  | .or => .or
  | .xor => .xor

theorem Op.eval_library {w : ℕ} (o : Op) (a b : BitVec w) : o.library.eval a b = o.eval a b := by cases o <;> rfl

namespace OnLibrary

def operands (p : Program) : Operands where
  length := p.length
  pointer k := match p.getD k .reject with
    | .load _ a | .store a _ => a
    | _ => 0
  target k := match p.getD k .reject with
    | .const d _ | .op _ d _ _ | .load d _ | .guess d => d
    | _ => 0

/-- The program as a register machine with `W` words, which uses the guess `g i` if step `i` guesses. -/
def machine (p : Program) (W : ℕ) (x : List ℕ) (g : ℕ → ℕ) : RegisterMachine (operands p) where
  reg₀ r := if r = 0 then x.length % W else 0
  mem₀ i := if i < W then x.getD i 0 % W else 0
  store k reg v := match p.getD k .reject with
    | .store _ b => reg b
    | _ => v
  value k i reg v := match p.getD k .reject with
    | .const _ c => c % W
    | .op o _ a b => Simulation.operate W (reg a) (reg b) o.library % W
    | .load .. => v
    | .guess _ => g i % W
    | _ => reg 0
  jump k reg _ := match p.getD k .reject with
    | .branchIfEq a b target => if reg a = reg b then target else k + 1
    | .branchIfLess a b target => if reg a < reg b then target else k + 1
    | .accept | .reject => k
    | _ => k + 1

variable {p : Program} {w : ℕ} {x : Input} {g : ℕ → ℕ}

theorem machine_below {W : ℕ} {x : List ℕ} (pos : 0 < W) : (machine p W x g).Below (W + 2) := by
  have word (n : ℕ) : n % W < W + 2 := Nat.lt_add_right 2 (Nat.mod_lt n pos)
  refine ⟨fun j => ?_, fun k i reg v small lt => ?_⟩ <;> simp only [machine] <;> constructor <;> split
  all_goals first | exact word _ | exact small _ | exact lt | omega

theorem machine_steps {α : Type} {C : ConstTime α} {W : α → ℕ} {x : α → List ℕ} {g : α → ℕ → ℕ} (hW : C.Num W)
    (hx : C.List x) (hg : C.Array g) : C.Steps fun a => (machine p (W a) (x a) (g a)).automaton (W a + 2) := by
  have arithmetic (o : Complexity.WordRAM.Op) {u v : α → ℕ} (_ : C.Num u) (_ : C.Num v) :
      C.Num fun a => Simulation.operate (W a) (u a) (v a) o := by
    cases o <;> simp only [Simulation.operate] <;> const_time
  refine RegisterMachine.steps (by const_time) (by simp only [machine]; const_time) (by simp only [machine]; const_time)
    fun k i v reg hi hv hreg => ?_
  simp only [machine]
  cases p.getD k .reject <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> const_time

/-- What the instruction in the current line is, can be read from the state. -/
theorem test_line {α : Type} {C : ConstTime α} {s : α → ℕ} (hs : C.Num s) (P : Instr → Prop) :
    C.Test fun a => P (p.getD (s a % (p.length + 1)) .reject) := by
  classical
  refine ⟨_, (hs.mod (C.const (p.length + 1))).cases (F := fun _ k => if P (p.getD k .reject) then 1 else 0)
    (p.length + 1) (fun _ _ => C.const _) hs, fun a => ?_⟩
  rw [ite_eq_left (Nat.mod_lt _ p.length.succ_pos), ne_eq, ite_eq_right_iff, Classical.not_imp]
  exact (and_iff_left one_ne_zero).symm

/-! ## The register machine follows the word RAM -/

def view (p : Program) (c : Config w) : AdditionRAM.Config where
  pc := min c.pc p.length
  reg r := (c.reg r).toNat
  mem α := if α < 2 ^ w then (c.mem (.ofNat w α)).toNat else 0

theorem getD_view (c : Config w) : p.getD (view p c).pc .reject = p.fetch c := by
  simp only [Program.fetch, view]
  grind

theorem step_view {i : ℕ} {c : Config w} (guess : ∀ d, p.fetch c = .guess d → g i % 2 ^ w = c.guesses.headD 0 % 2 ^ w) :
    (machine p (2 ^ w) x.entries g).step i (view p c) = view p ((p.fetch c).exec c) := by
  have inside : p.fetch c ≠ .reject → (view p c).pc = c.pc := fun ne =>
    min_eq_left (not_le.1 fun le => ne (by simp [Program.fetch, le])).le
  simp only [RegisterMachine.step, machine, operands, getD_view]
  have assign (d : ℕ) {u : ℕ} {v : BitVec w} (eq : u = v.toNat) :
      ⟨min (c.pc + 1) p.length, Function.update (view p c).reg d u, (view p c).mem⟩ = view p (c.assign d v) := by
    refine congrArg (AdditionRAM.Config.mk _ · _) (funext fun r => ?_)
    simp [view, Config.assign, Function.update_apply, apply_ite BitVec.toNat, eq]
  generalize p.fetch c = instr at inside guess
  cases instr <;> simp only [Function.update_eq_self]
  case reject => simp [view, Instr.exec]
  all_goals rw [inside (by simp)]
  case const d _ => exact assign d (BitVec.toNat_ofNat ..).symm
  case op o d _ _ => exact assign d ((Simulation.operate_mod ..).trans (congrArg _ (o.eval_library ..)))
  case load d a => exact assign d (by simp [view, (c.reg a).isLt])
  case guess d => exact assign d ((guess d rfl).trans (BitVec.toNat_ofNat ..).symm)
  case store a b =>
    refine congrArg (AdditionRAM.Config.mk _ _) (funext fun α => ?_)
    by_cases lt : α < 2 ^ w
    · simp [view, Instr.exec, Function.update_apply, lt, apply_ite BitVec.toNat, ← BitVec.toNat_inj, Nat.mod_eq_of_lt]
    · simp [view, Instr.exec, lt, show α ≠ (c.reg a).toNat by omega]
  case branchIfEq a b target => exact congrArg (fun k => AdditionRAM.Config.mk (min k _) _ _) (if_congr BitVec.toNat_inj rfl rfl)
  case branchIfLess a b target => exact congrArg (fun k => AdditionRAM.Config.mk (min k _) _ _) (if_congr BitVec.lt_def.symm rfl rfl)
  case accept => rfl

/-- A list of guesses gives a guess for each step: the word at its head. -/
theorem run_eq_view {r : List ℕ} {t : ℕ} (guess : ∀ i < t, g i = (p.run w x r i).guesses.headD 0 % 2 ^ w) :
    (machine p (2 ^ w) x.entries g).run t = view p (p.run w x r t) := by
  induction t with
  | zero =>
    refine (AdditionRAM.Config.mk.injEq ..).mpr ⟨by simp [Program.run], funext fun j => ?_, funext fun α => ?_⟩
    · simp [machine, Program.run, apply_ite BitVec.toNat]
    · by_cases lt : α < 2 ^ w <;> simp [machine, Program.run, lt, Nat.mod_eq_of_lt]
  | succ t ih =>
    rw [RegisterMachine.run, ih fun i _ => guess i (by omega)]
    exact step_view fun _ _ => by rw [guess t t.lt_succ_self, Nat.mod_mod]

theorem guesses_exec {c : Config w} {instr : Instr} (ne : ∀ d, instr ≠ .guess d) : (instr.exec c).guesses = c.guesses := by
  cases instr <;> first | rfl | exact absurd rfl (ne _)

/-- A guess for each step gives a list: those that are used, followed by anything. -/
theorem exists_guesses (t : ℕ) (rest : List ℕ) :
    ∃ r, (machine p (2 ^ w) x.entries g).run t = view p (p.run w x r t) ∧ (p.run w x r t).guesses = rest := by
  induction t generalizing rest with
  | zero => exact ⟨rest, run_eq_view nofun, rfl⟩
  | succ t ih =>
    by_cases draws : ∃ d, p.getD ((machine p (2 ^ w) x.entries g).run t).pc .reject = .guess d
    · obtain ⟨r, eq, stream⟩ := ih (g t :: rest)
      rw [eq, getD_view] at draws
      obtain ⟨d, current⟩ := draws
      exact ⟨r, (congrArg _ eq).trans (step_view (by simp [stream])), by simp [Program.run, current, Instr.exec, stream]⟩
    · obtain ⟨r, eq, stream⟩ := ih rest
      rw [eq, getD_view] at draws
      exact ⟨r, (congrArg _ eq).trans (step_view fun d h => absurd ⟨d, h⟩ draws),
        (guesses_exec fun d h => draws ⟨d, h⟩).trans stream⟩

theorem guesses_nil (t : ℕ) : (p.run w x [] t).guesses = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.run]
    cases p.fetch (p.run w x [] t) <;> simp [Instr.exec, Config.assign, ih]

/-- The line of the register machine, read from the state of its automaton. -/
theorem line_eq (t : ℕ) :
    ((machine p (2 ^ w) x.entries g).automaton (2 ^ w + 2)).state t % (p.length + 1) = ((machine p (2 ^ w) x.entries g).run t).pc :=
  congrArg (·.pc) (RegisterMachine.unpack_run (machine_below (Nat.two_pow_pos w)) t)

theorem line_nil (t : ℕ) : p.getD (((machine p (2 ^ w) x.entries fun _ => 0).automaton (2 ^ w + 2)).state t % (p.length + 1)) .reject =
    p.fetch (p.run w x [] t) := by
  rw [line_eq, run_eq_view (r := []) fun i _ => by simp [guesses_nil], getD_view]

/-- A machine that has halted stays as it is. -/
theorem run_of_halted {r : List ℕ} {t t' : ℕ} (halted : p.fetch (p.run w x r t) ∈ [.accept, .reject]) (le : t ≤ t') :
    p.run w x r t' = p.run w x r t := by
  induction t', le using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    obtain eq | eq : p.fetch (p.run w x r t) = .accept ∨ p.fetch (p.run w x r t) = .reject := by simpa using halted
    all_goals rw [Program.run, ih, eq, Instr.exec]

theorem computed_words {α : Type} {input : α → List ℕ} {T : α → ℕ} {x : α → Input} (h : Computed input T fun a => (x a).length) (c : ℕ) :
    Computed input T fun a => 2 ^ ((c + 1) * ((x a).length.log2 + 1)) :=
  (h.words ⟨[], c⟩).congr fun q => by simp only [Complexity.WordRAM.Machine.wordLength, Input.scale_eq]

end OnLibrary

open OnLibrary

variable {M : Machine} {L : Language} {T : ℕ → ℕ}

/-- **A deterministic machine is simulated with a constant number of steps for each step.** Its time bound need not be computable. -/
theorem Decides.library (h : Decides M L T) :
    ∃ (M' : Complexity.WordRAM.Machine) (K : ℕ), RamLinearTime.Decides M' L fun n => K * (T n + n.log2 + 1) := by
  let halting (x : Input) := {t | M.after x [] t ∈ [Instr.accept, .reject]}
  have halts (x : Input) : T x.length ∈ halting x := by
    change M.after x [] (T x.length) ∈ [Instr.accept, .reject]
    rw [h.2 x]
    split_ifs <;> simp
  have last (x : Input) : sInf (halting x) ∈ halting x := Nat.sInf_mem ⟨_, halts x⟩
  have answer (x : Input) : x ∈ L ↔ M.after x [] (sInf (halting x)) = .accept := by
    have same : M.after x [] (T x.length) = M.after x [] (sInf (halting x)) :=
      congrArg M.program.fetch (run_of_halted (last x) (Nat.sInf_le (halts x)))
    rw [← same, h.2 x]
    split_ifs with mem <;> simp [mem]
  have hx := listed_input Input.entries fun x => T x.length
  have words := computed_words (x := fun x => x) hx.length M.factor
  obtain ⟨state, -⟩ := computed_steady (input := Input.entries) (T := fun x => T x.length) (τ := fun x => sInf (halting x))
    (A := fun x => (machine M.program (2 ^ ((M.factor + 1) * (x.length.log2 + 1))) x.entries fun _ => 0).automaton
      (2 ^ ((M.factor + 1) * (x.length.log2 + 1)) + 2))
    (fun _ s => M.program.getD (s % (M.program.length + 1)) .reject ∈ [Instr.accept, .reject])
    (machine_steps words hx fun _ _ => ConstTime.const _ 0) (fun _ _ => ⟨rfl, rfl, rfl⟩) ((words.add (ConstTime.const _ 2)).pow _)
    (fun _ => RegisterMachine.automaton_below (Nat.le_add_left ..)) (test_line within_index (· ∈ [Instr.accept, .reject]))
    (fun x i le => by
      rw [line_nil]
      exact ⟨fun halted => le.antisymm (Nat.sInf_le (s := halting x) halted), fun eq => eq ▸ last x⟩)
    (Affords.allowance (.of_le fun x => Nat.sInf_le (halts x)))
  have decided : Decided Input.entries (fun x => T x.length) fun x => x ∈ L :=
    (test_line (p := M.program) state (· = .accept)).congr fun q => by rw [line_nil]; exact answer q.1
  obtain ⟨M', K, outputs⟩ := decided.exists_machine
  exact ⟨M', K, fun x => by simpa only [x.scale_eq] using outputs x⟩

theorem log2_add_one_le (x : Input) : x.length.log2 + 1 ≤ 2 * x.length := by
  have : 2 ≤ x.length := x.two_le
  have := x.length.log2_le_self
  omega

theorem Easy.library : Easy L → RamLinearTime.Easy L := by
  rintro ⟨M, T, decides, small⟩
  obtain ⟨M', K, decides⟩ := decides.library
  refine ⟨M', fun n => K * (T n + 2 * n), fun x => (decides x).mono (Nat.mul_le_mul_left K ?_),
    (Small.add small (small_id.const_mul 2)).const_mul K⟩
  have := log2_add_one_le x
  omega

theorem DTIME_subset : (DTIME fun n => n) ⊆ RamLinearTime.DTIME fun n => n := by
  rintro L ⟨M, C, decides⟩
  obtain ⟨M', K, decides⟩ := decides.library
  refine ⟨M', K * (C + 2), fun x => (decides x).mono ?_⟩
  have := log2_add_one_le x
  dsimp only
  rw [Nat.mul_assoc, Nat.add_mul]
  exact Nat.mul_le_mul_left K (by omega)

/-- **A nondeterministic machine is simulated by guessing a word for each step.** -/
theorem NTIME_subset : (NTIME fun n => n) ⊆ RamLinearTime.NTIME fun n => n := by
  rintro L ⟨M, K, accepts⟩
  let w (x : Input) := (M.factor + 1) * (x.length.log2 + 1)
  let final (x : Input) (r : List ℕ) := (machine M.program (2 ^ w x) x.entries (r.getD · 0)).run (K * x.length)
  obtain ⟨hx, hr⟩ := (listed_input (fun q : Input × List ℕ => join q.1.entries q.2) (·.1.length)).unjoin
  have words := computed_words (x := Prod.fst) hx.length M.factor
  obtain ⟨state, -⟩ := computed_run (τ := fun q : Input × List ℕ => K * q.1.length)
    (A := fun q : Input × List ℕ => (machine M.program (2 ^ w q.1) q.1.entries (q.2.getD · 0)).automaton (2 ^ w q.1 + 2))
    (machine_steps words hx hr.getD) ((words.add (ConstTime.const _ 2)).pow _)
    (fun _ => RegisterMachine.automaton_below (Nat.le_add_left ..)) ((ConstTime.const _ K).mul hx.length)
    ⟨K, fun _ => Nat.mul_le_mul_left K (Nat.le_succ _)⟩
  have decided : Decided (fun q : Input × List ℕ => join q.1.entries q.2) (·.1.length)
      fun q => M.program.getD (final q.1 q.2).pc .reject = .accept :=
    (test_line (p := M.program) state (· = .accept)).congr fun q => by rw [line_eq]
  suffices eq : L = _ from eq ▸ mem_NTIME_of_decided (c := 2 * (M.factor + 1)) (k := K)
    (R := fun x r => M.program.getD (final x r).pc .reject = .accept) decided
  refine Set.ext fun x => ((accepts x).2).trans ⟨fun ⟨r, accepted⟩ => ?_, fun ⟨r, _, accepted⟩ => ?_⟩
  · have room : 2 ^ w x ≤ x.length ^ (2 * (M.factor + 1)) := by
      have two : 2 ≤ x.length := x.two_le
      rw [pow_mul', pow_mul x.length, pow_succ 2, sq]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.log2_self_le (by omega)) two) _
    refine ⟨(List.range (K * x.length)).map fun i => (M.program.run (w x) x r i).guesses.headD 0 % 2 ^ w x,
      ⟨by simp, List.forall_mem_map.2 fun _ _ => (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le room⟩, ?_⟩
    dsimp only [final]
    rw [run_eq_view (r := r) fun i lt => by simp [lt], getD_view]
    exact accepted
  · obtain ⟨r', eq, -⟩ := exists_guesses (p := M.program) (w := w x) (x := x) (g := (r.getD · 0)) (K * x.length) []
    dsimp only [final] at accepted
    rw [eq, getD_view] at accepted
    exact ⟨r', accepted⟩

end RamLinearTime.InMemory
