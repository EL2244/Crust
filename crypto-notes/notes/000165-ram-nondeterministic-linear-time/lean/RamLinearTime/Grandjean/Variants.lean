import RamLinearTime.Automata

/-!
# Variants of the definitions (Remark 8.3)

The corollary also holds for reductions that are computed by word RAMs, and under these the reduction of automata is hard. The class
`NLIN` stays the same if guesses are `O(n)` and all computations have to be bounded.
-/

namespace RamLinearTime

open Complexity.WordRAM

/-! ## A machine prints what is listed -/

unseal within in
theorem Listed.exists_machine {α : Type} {input z : α → List ℕ} {T : α → ℕ} (h : Listed input T z)
    (short : Affords T fun a => (z a).length) : ∃ (M : Machine) (K : ℕ), ∀ a,
      M.Outputs (input a) (z a) (K * (T a + (scale (input a)).log2 + 1)) := by
  let S : Stage α := ⟨0, fun a s => s.input = input a, fun h eq _ => eq.trans h⟩
  obtain ⟨S', ⟨-, c, K, ends⟩, parts⟩ := within_prepare (T := T) [fun q => (z q.1).length, fun q => (z q.1).getD q.2 0]
    (by simp only [List.forall_mem_cons]; exact ⟨h.length, h.getD within_index, nofun⟩) (S := S) (Stage.list_input id)
  simp only [List.forall_mem_cons] at parts
  obtain ⟨limit, length⟩ := parts.1 (.const 0)
  obtain ⟨entry, getD⟩ := parts.2.1 (.var S'.names)
  obtain ⟨k, small⟩ := Computed.le_pow (f := fun a => (z a).length) h.length
  obtain ⟨C, short⟩ := short
  obtain ⟨M, K', compiled⟩ := (c ;; .for S'.names limit (.print entry)).exists_machine Function.injective_id (K + k)
  refine ⟨M, K' * (K + C + 1), fun a => (compiled (input a) (z a) (K * (allowance input T a + 1) + (z a).length) ?_).mono ?_⟩
  · refine Cmd.ends_seq.2 (((ends (a := a) ⟨rfl, rfl, fun _ _ => rfl⟩).of_le (Nat.pow_le_pow_right (by omega) (by omega))).mono ?_)
    rintro s ⟨ready, spent⟩
    refine .for (fun i s' => S'.Holds a s' ∧ s'.output = (z a).take i ∧ s'.time = s.time + i) (z a).length
      ((small a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      ⟨S'.stable ready.holds rfl fun v lt => by simp [lt.ne], ready.silent, rfl⟩ (fun _ _ h => length h.1) ?_ ?_
    · rintro i lt s' ⟨holds, output, time⟩ counter
      have holds' : S'.Holds a s'.tick := S'.stable holds rfl fun _ _ => ⟨rfl, rfl⟩
      rw [Cmd.ends_print, getD holds']
      refine ⟨counter, S'.stable holds rfl fun v lt => by simp [lt.ne], ?_, congrArg (· + 1) time⟩
      change s'.output ++ [(z a).getD (s'.var S'.names) 0] = _
      rw [output, counter, List.take_succ_eq_append_getElem lt, List.getD_eq_getElem _ _ lt]
    · rintro s' ⟨-, output, time⟩
      exact ⟨by simpa using output, time ▸ Nat.add_le_add_right (by simpa [State.init] using spent) _⟩
  · rw [allowance, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    nlinarith [short a, Nat.zero_le (C * (scale (input a)).log2), Nat.zero_le (T a + (scale (input a)).log2)]

/-! ## What a machine prints is listed -/

namespace Printing

open Simulation (operands operate operate_mod)

/-- A word RAM that keeps what it prints in the cells from `W` on. Register 0 points to the next of these cells. -/
def machine (p : Program) (W τ : ℕ) (x : List ℕ) : RegisterMachine (operands p) where
  reg₀ r := if r = 0 then W else 0
  mem₀ _ := 0
  store k reg v := match p[k]? with
    | some (.store _ b) | some (.print b) => reg (b + 1)
    | _ => v
  value k i reg v := match p[k]? with
    | some (.print _) => min (reg 0 + 1) (W + τ)
    | _ => (Simulation.machine p W x fun _ => 0).value k i reg v
  jump := (Simulation.machine p W x fun _ => 0).jump

variable {p : Program} {w τ : ℕ} {x : List ℕ}

theorem machine_below {W : ℕ} (pos : 0 < W) : (machine p W τ x).Below (W + τ + 2) := by
  refine ⟨fun j => ?_, fun k i reg v small lt => ?_⟩
  · simp only [machine]
    split <;> omega
  have word (n : ℕ) : n % W < W + τ + 2 := (Nat.mod_lt n pos).trans_le (by omega)
  simp only [machine, Simulation.machine]
  rcases p[k]? with _ | _ | _ <;> simp [word, small, lt, Nat.lt_succ_of_le]

theorem machine_steps {α : Type} {C : ConstTime α} {W τ : α → ℕ} {x : α → List ℕ} (hW : C.Num W) (hτ : C.Num τ) (hx : C.List x) :
    C.Steps fun a => (machine p (W a) (τ a) (x a)).automaton (W a + τ a + 2) := by
  have arithmetic (o : Op) {u v : α → ℕ} (_ : C.Num u) (_ : C.Num v) : C.Num fun a => operate (W a) (u a) (v a) o := by
    cases o <;> simp only [operate] <;> const_time
  refine RegisterMachine.steps (by const_time) (by simp only [machine]; const_time) (fun _ _ => C.const 0)
    fun k i v reg hi hv hreg => ?_
  simp only [machine, Simulation.machine]
  rcases p[k]? with _ | _ | _ <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> const_time

def view (p : Program) (c : Config w) : AdditionRAM.Config where
  pc := min c.pc p.length
  reg | 0 => 2 ^ w + c.output.length | r + 1 => (c.reg r).toNat
  mem α := if α < 2 ^ w then (c.mem (.ofNat w α)).toNat else c.output.getD (α - 2 ^ w) 0

theorem step_view {i : ℕ} {c : Config w} (silent : c.stream = []) (room : c.output.length < τ) :
    (machine p (2 ^ w) τ x).step i (view p c) = view p (p.next x c) := by
  have current : p[(view p c).pc]? = p[c.pc]? := Simulation.getElem?_view c
  simp only [RegisterMachine.step, machine, Simulation.machine, operands, current, Program.next]
  rcases current : p[c.pc]? with _ | instr
  · simp only [Function.update_eq_self]
    simp [view, List.getElem?_eq_none_iff.1 current]
  have pc : (view p c).pc = c.pc := min_eq_left (List.getElem?_eq_some_iff.1 current).1.le
  have assign (d : ℕ) {u : ℕ} {v : BitVec w} (eq : u = v.toNat) :
      ⟨min (c.pc + 1) p.length, Function.update (view p c).reg (d + 1) u, (view p c).mem⟩ = view p (c.assign d v) := by
    refine congrArg (AdditionRAM.Config.mk _ · _) (funext ?_)
    rintro (_ | r) <;> simp [view, Config.assign, Function.update_apply, apply_ite BitVec.toNat, eq]
  cases instr <;> simp only [Function.update_eq_self, pc]
  case const d _ | input d _ | length d => exact assign d (BitVec.toNat_ofNat ..).symm
  case op o d _ _ => exact assign d (operate_mod o ..)
  case load d a => exact assign d (by simp [view, (c.reg a).isLt])
  case draw d => exact assign d (v := .ofNat w (c.stream.headD 0)) (by simp [silent])
  case store a b =>
    refine congrArg (AdditionRAM.Config.mk _ _) (funext fun α => ?_)
    by_cases lt : α < 2 ^ w
    · simp [view, Instr.exec, Function.update_apply, lt, apply_ite BitVec.toNat, ← BitVec.toNat_inj, Nat.mod_eq_of_lt]
    · simp [view, Instr.exec, lt, show α ≠ (c.reg a).toNat by omega]
  case print a =>
    refine congrArg₂ (AdditionRAM.Config.mk _) (funext ?_) (funext fun α => ?_)
    · rintro (_ | r) <;> simp [view, Instr.exec]
      omega
    · simp only [view, Instr.exec, Function.update_apply]
      grind
  case jumpIfZero a target =>
    exact congrArg (fun k => AdditionRAM.Config.mk (min k _) _ _) (if_congr (BitVec.toNat_inj (x := c.reg a) (y := 0)) rfl rfl)

theorem run_eq_view {t : ℕ} (le : t ≤ τ) : (machine p (2 ^ w) τ x).run t = view p (p.run w x [] t) := by
  induction t with
  | zero =>
    refine (AdditionRAM.Config.mk.injEq ..).mpr ⟨by simp [Program.run], funext ?_, by simp [machine, Program.run, funext_iff]⟩
    rintro (_ | r) <;> rfl
  | succ t ih =>
    rw [RegisterMachine.run, ih (by omega), Program.run_succ]
    exact step_view (Simulation.stream_nil t) ((p.length_output_le ..).trans_lt le)

end Printing

open Printing in
/-- **A program as a subroutine that returns a list.** -/
theorem listed_output {α : Type} {input z : α → List ℕ} {T w τ : α → ℕ} (p : Program) (words : Computed input T fun a => 2 ^ w a)
    (hz : Listed input T z) (clock : Computed input T τ) (time : Affords T τ) :
    Listed input T fun a => (p.run (w a) (z a) [] (τ a)).output := by
  let M (a : α) := machine p (2 ^ w a) (τ a) (z a)
  let B (a : α) := 2 ^ w a + τ a + 2
  have hB : Computed input T B := by simp only [B]; const_time
  obtain ⟨state, memory⟩ := computed_run (A := fun a => (M a).automaton (B a)) (τ := τ) (machine_steps words clock hz) (hB.pow _)
    (fun a => RegisterMachine.automaton_below (Nat.le_add_left ..)) clock time
  have unpack (a) := ((M a).unpack_run (machine_below (Nat.two_pow_pos _)) (τ a)).trans (run_eq_view le_rfl)
  refine .of_entries (f := fun q => (M q.1).register (B q.1) (((M q.1).automaton (B q.1)).state (τ q.1)) 0 - 2 ^ w q.1)
    (F := fun q i => ((M q.1).automaton (B q.1)).memory (τ q.1) (2 ^ w q.1 + i) % B q.1) ?_ (by const_time)
    (fun q => ?_) fun q i lt => ?_
  · have start (a) : (M a).reg₀ 0 = 2 ^ w a := rfl
    simp only [RegisterMachine.register, start]
    const_time
  · exact (Nat.sub_eq_of_eq_add ((congrArg (·.reg 0) (unpack q.1)).trans (Nat.add_comm ..))).symm
  · have := congrArg (·.mem (2 ^ w q.1 + i)) (unpack q.1)
    refine .symm (.trans this ?_)
    simp [view, lt]

/-! ## Reductions by word RAMs -/

variable {L L' : Language}

theorem reducesOnWordRAM_iff : ReducesOnWordRAM L L' ↔ WordReduces L L' := by
  constructor
  · rintro ⟨M, K, h⟩
    choose f outputs iff using h
    have hx := listed_input Input.entries Input.length
    refine ⟨f, iff, ⟨K, fun x => ?_⟩, (listed_output M.program (τ := fun x : Input => K * x.length)
      (Computed.words (x := fun x => x) hx.length M) hx (by const_time)
      ⟨K, fun _ => Nat.mul_le_mul_left K (Nat.le_succ _)⟩).congr fun q => (outputs q.1).2.symm⟩
    exact ((outputs x).2 ▸ M.program.length_output_le ..).trans (Nat.mul_le_mul_left K (Nat.le_succ _))
  · rintro ⟨f, iff, short, listed⟩
    obtain ⟨M, K, outputs⟩ := listed.exists_machine short
    refine ⟨M, K * 3, fun x => ⟨f x, (outputs x).mono ?_, iff x⟩⟩
    rw [x.scale_eq, Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (by linarith [x.length.log2_le_self, show 2 ≤ x.length from x.two_le])

/-- **Remark 8.3, on reductions.** -/
theorem wordRAMReductions : WordRAMReductions :=
  let ⟨L, mem, hard⟩ := exists_hard
  ⟨fun _ reduces easy => hard ((reducesOnWordRAM_iff.1 (reduces L (NTIME_subset_NLIN mem))).eventuallyEasy easy),
    fun _ _ h => reducesOnWordRAM_iff.2 h.wordReduces,
    fun _ mem => reducesOnWordRAM_iff.2 (reduces_automatonReduction (NLIN_subset_NTIME mem))⟩

/-! ## All computations bounded -/

open OnAdditionRAM in
theorem NTIME_subset_StrictNLIN : (NTIME fun n => n) ⊆ StrictNLIN := by
  intro L mem
  obtain ⟨e, K, M, -, complete, sound⟩ := nonempty_additiveChecks mem
  have passes (S : Scene) : (Term.ifEq e (.const 0) (.const 0) (.const 1)).eval S = 0 ↔ e.eval S = 0 := by
    by_cases h : e.eval S = 0 <;> simp [h]
  obtain ⟨p, runs⟩ := exists_guessAndCheck (e := .ifEq e (.const 0) (.const 0) (.const 1)) (by grind [Term.eval]) M K
  simp only [passes] at runs
  obtain ⟨K', honest⟩ := runs M
  replace honest (x : Input) (guesses : ℕ → ℕ) (small : ∀ i, guesses i ≤ M * x.length) := honest x guesses fun j => by
    unfold guessed
    split_ifs
    exacts [small _, Nat.zero_le _]
  refine ⟨p, M, K', fun x => ⟨fun guesses small => (honest x guesses small).1, fun mem => ?_,
    fun ⟨guesses, small, accepts⟩ => sound x _ ((honest x guesses small).2.1 accepts)⟩⟩
  obtain ⟨g, small, finite, pass⟩ := complete x mem
  have same : guessed M (fun t => g ((t - roundTime M 3 0) / 7)) (M * x.length) = g :=
    funext fun j => by simpa [guessed, roundTime] using fun le => (finite j le).symm
  exact ⟨_, fun _ => small _, (honest x _ fun _ => small _).2.2 (same.symm ▸ pass)⟩

open Capped in
theorem StrictNLIN_subset_NTIME : StrictNLIN ⊆ NTIME fun n => n := by
  rintro L ⟨p, G, K, h⟩
  obtain ⟨input, guesses⟩ := (listed_input (fun q : Input × List ℕ => join q.1.entries q.2) (·.1.length)).unjoin
  obtain ⟨c, decided, -, sound, follows⟩ := exists_config p K Prod.fst (fun q i => min (q.2.getD i 0) (G * q.1.length)) input
    (by const_time)
  suffices eq : L = _ from eq ▸ mem_NTIME_of_decided (c := G + 1) (k := K) (R := fun x r => p.fetch (c (x, r)) = .accept) decided
  refine Set.ext fun x => ⟨fun mem => ?_, fun ⟨r, _, accepts⟩ => (h x).2.2 ⟨_, fun _ => min_le_right .., sound (x, r) accepts⟩⟩
  obtain ⟨g, small, accepts⟩ := (h x).2.1 mem
  have bounded := (h x).1 g small
  have room : G * x.length < x.length ^ (G + 1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self x.two_le) (Nat.zero_lt_of_lt x.two_le)
  let r := (List.range (K * x.length)).map g
  have same (t) (le : t ≤ K * x.length) : p.run x (fun i => min (r.getD i 0) (G * x.length)) t = p.run x g t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [AdditionRAM.Program.run, ih (by omega), AdditionRAM.Program.run]
      simp [r, show t < K * x.length from le, small]
  refine ⟨r, ⟨by simp [r], List.forall_mem_map.2 fun i _ => (small i).trans_lt room⟩, ?_⟩
  rwa [follows (x, r) ((h x).1 _ fun _ => min_le_right ..), fetch_view, same _ le_rfl, ← accepts_iff bounded]

/-- **Remark 8.3, on `NLIN`.** -/
theorem allComputationsBounded : AllComputationsBounded :=
  (StrictNLIN_subset_NTIME.trans NTIME_subset_NLIN).antisymm (NLIN_subset_NTIME.trans NTIME_subset_StrictNLIN)

end RamLinearTime
