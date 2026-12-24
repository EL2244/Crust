import OneWayToHiding.Memory.Resources

/-! # The walk with quantum random-access memory (Proposition 11.1)

Her circuit is stored in tables that the clock addresses, with her own qubits as entries. The program prepares its registers,
repeats one step, and measures. Throughout, its qubits hold exactly the state of the walk (`run_zeros`).

Unlike the paper, we let her make queries on any wires, and fetch their registers like the qubits of a gate. This takes
2a + 4b ≤ 2h more look-ups in a step. We save as many by spending eleven gates, not thirteen, on each of hers. In exchange,
her own array gets two more address bits and not one. We also let her use other gates than those of the paper. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m k h n l : ℕ} {A : Attacker a b} (B : Blocks A h n) (code : ClockCode n m) (R : Repertoire A.Qubit)

/-! ## The programs -/

def step (u : ℝ) (raise : Bool) : Program a b (A.Qubit ⊕ Work a b m) :=
  crossQueries B code u raise ++ crossBlocks B code R

def run (u : ℝ) (raise : Bool) (t : ℕ) : Program a b (A.Qubit ⊕ Work a b m) :=
  prepare (code.registers a (.startOf 0) (true, false)) ++ (List.replicate t (step B code R u raise)).flatten

/-- Make `t` steps, and report if the flag is up. -/
def detect (t : ℕ) : Program a b (A.Qubit ⊕ Work a b m) :=
  run B code R 0 true t ++ [.outputIf (.inr (.control .flag)) fun i => .inr (.bench (.input i))]

/-- Make `t` steps, and output the input of the query next to the clock. -/
def find (t : ℕ) (u : ℝ) : Program a b (A.Qubit ⊕ Work a b m) :=
  run B code R u false t ++ (fetchAdjacent B code).program ++
    [.outputIf (.inr (.one (.gate .target))) fun i => .inr (.bench (.input i))]

theorem within_run (p : Prices) (u : ℝ) (raise : Bool) (t : ℕ) :
    Within p (herAccess a b m R.array) (run B code R u raise t)
      (2 * (a + b) + 3 * m + 11 + t * (R.gates * h + 2 * a + 4 * b + 6 * m + 15 + (p.query + p.side + 2 * p.test)))
      (2 ^ m * (2 * (R.tables * h) + 2 * a + 8 * b + 8 * m + 18)) :=
  (within_prepare.append
    (((within_crossQueries B code p _ u raise).append (within_crossBlocks B code p R)).replicate t)).mono
    (by linarith) (by linarith)

/-! ## They carry out the walk -/

section Correct
variable {R} (plays : ∀ i, R.Plays (B.block i)) (s : Setting A)
include plays

theorem run_zeros (u : ℝ) (raise : Bool) (t : ℕ) :
    (run B code R u raise t).op s.O s.side s.S *ᵥ sideBySide s.start zeros =
      code.stored a b ((B.setting s).walk n (mirror u raise) t) := by
  rw [run, Program.op_append, ← mulVec_mulVec, prepare_zeros]
  induction t with
  | zero =>
    rw [ClockCode.stored, Finset.sum_eq_single (.startOf 0) _ fun h => (h (startOf_mem_clocks.2 B.pos)).elim]
    · simp [ClockCode.storedAt, Fintype.sum_prod_type, BlockSetting.walk, Blocks.setting]
    · rintro ((_ | i) | i) _ <;> simp [ClockCode.storedAt, BlockSetting.walk]
  | succ t ih =>
    rw [List.replicate_succ', List.flatten_concat, Program.op_append, ← mulVec_mulVec, ih, step, Program.op_append,
      ← mulVec_mulVec, crossQueries_stored, crossBlocks_stored B code plays]
    rfl

theorem outputs_detect (t : ℕ) :
    (detect B code R t).outputs s.O s.side s.S Set.univ (sideBySide s.start zeros) = (B.setting s).flagProb n t := by
  rw [detect, (within_run B code R ⟨0, 0, 0⟩ 0 true t).outputs_append, run_zeros B code plays, mirror_true,
    code.outcomeProb_stored _ (fun _ x _ => x.2 = true) (by simp [Registers.ancillas]), sum_clocks, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fintype.sum_prod_type]; ring

theorem le_outputs_find (t : ℕ) (u : ℝ) :
    (B.setting s).findProb n u t ≤ (find B code R t u).outputs s.O s.side s.S s.S (sideBySide s.start zeros) := by
  have flip := (fetchAdjacent B code).apply_involutive
  have fetched (Ψ : Ket (A.Qubit ⊕ Work a b m → Bool)) (E) :
      outcomeProb (Ψ ∘ (fetchAdjacent B code).apply) E = outcomeProb Ψ fun x => E ((fetchAdjacent B code).apply x) := by
    simpa only [Involutive.coe_toPerm, flip _] using
      outcomeProb_comp_equiv Ψ (fun x => E ((fetchAdjacent B code).apply x)) flip.toPerm
  rw [find, ((within_run B code R ⟨0, 0, 0⟩ u false t).append (Fetch.within_program _ le_rfl)).outputs_append,
    Program.op_append, ← mulVec_mulVec, run_zeros B code plays, mirror_false, Fetch.op_program, basisMap_mulVec_of_involutive flip,
    fetched, code.outcomeProb_stored _ fun c _ z => content (inputOf (adjacent B c)) z ∈ s.S, sum_clocks]
  swap
  · intro c hc x y z
    rw [fetchAdjacent_apply B code hc]; exact and_iff_right rfl
  -- The two ends of the line can only add to the probability.
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 B.pos
  rw [Finset.sum_range_succ', Finset.sum_range_succ, add_add_add_comm, ← Finset.sum_add_distrib]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i hi => ?_)
    (add_nonneg (Finset.sum_nonneg fun _ _ => outcomeProb_nonneg ..) (Finset.sum_nonneg fun _ _ => outcomeProb_nonneg ..))
  rw [Finset.sum_add_distrib, add_comm]
  rw [show adjacent B (.endOf i) = B.query i from ite_eq_left (Nat.add_lt_add_right (Finset.mem_range.1 hi) 1)]
  refine add_le_add ?_ ?_ <;>
    exact Finset.sum_le_sum fun x _ => outcomeProb_mono _ fun z h => ((crucial_iff s.S (B.query i) z).1 h).1

end Correct

/-! ## The count -/

theorem exists_repertoire (fits : A.Fits k h n) : ∃ R : Repertoire A.Qubit,
    (∀ i, R.Plays (B.block i)) ∧ R.others.length ≤ 2 * k ∧ 2 ^ R.array.bits ≤ A.circuit.memory + 1 := by
  classical
  obtain ⟨slope, listed, few, gates⟩ := fits.gates
  obtain ⟨array, only, small⟩ : ∃ array : Access A.Qubit,
      (∀ t, .access t ∈ A.circuit → t = array) ∧ 2 ^ array.bits ≤ A.circuit.memory + 1 := by
    by_cases some : ∃ t, .access t ∈ A.circuit
    · obtain ⟨array, mem⟩ := some
      exact ⟨array, fun t ht => fits.oneArray t array ht mem, Nat.le_succ_of_le (Circuit.le_memory mem)⟩
    · exact ⟨⟨0, fun _ => A.output, Fin.elim0, A.output⟩, fun t ht => (some ⟨t, ht⟩).elim, Nat.le_add_left 1 _⟩
  let others : List SmallGate := listed.filterMap fun g => if h : g ∈ gatesOn 3 then some ⟨g, h⟩ else none
  have : others.length ≤ listed.length := List.length_filterMap_le ..
  refine ⟨⟨slope, array, others ++ others.map .inv⟩, fun i o ho => ?_,
    by simp only [List.length_append, List.length_map]; omega, small⟩
  obtain ⟨mem, ⟨g, rfl⟩ | ⟨t, rfl⟩⟩ := B.mem_block i o ho
  · rcases gates g mem with usual | other
    · have shape : Shape slope array g.op := shape_of_gate g usual
      exact ⟨fun _ _ => rfl, .inl shape, .inl (shape.conjTranspose.symm ▸ shape :)⟩
    · have other : ⟨g.gate, g.mem⟩ ∈ others := List.mem_filterMap.2 ⟨_, other, dite_eq_left g.mem⟩
      exact ⟨fun _ _ => rfl, .inr ⟨_, List.mem_append_left _ other, g.wires, rfl⟩,
        .inr ⟨_, List.mem_append_right _ (List.mem_map_of_mem other), g.wires, conjTranspose_onWires ..⟩⟩
  · rw [only t mem]
    exact ⟨fun _ _ => rfl, .inl .access, .inl (Operation.op_inv _ _ (.access array) ▸ .access)⟩

/-- **Proposition 11.1.** -/
theorem exists_programs (fits : A.Fits k h n) (le : n ≤ 2 ^ l) (t : ℕ) : ∃ K : B.Programs t, ∀ p,
    K.Uses p ((t + 1) * stepGates k h l + t * (p.query + p.side + 2 * p.test))
      (4 * n * stepGates k h l + 4 * A.circuit.memory) := by
  obtain ⟨R, plays, few, small⟩ := exists_repertoire B fits
  obtain ⟨m, bits, rows, ⟨code⟩⟩ := exists_clockCode B.pos le
  refine ⟨⟨Work a b m, detect B code R t, find B code R t, fun s => outputs_detect B code plays s t,
    fun u s => le_outputs_find B code plays s t u⟩, fun p => ?_⟩
  have width := fits.width
  have others := Nat.mul_le_mul_right h few
  have gates : R.gates * h + 2 * h + 12 * l + 47 ≤ stepGates k h l := by rw [Repertoire.gates, stepGates]; linarith only [others]
  have tables : 2 * (R.tables * h) + 5 * h + 12 * l + 47 ≤ stepGates k h l := by
    rw [Repertoire.tables, stepGates]; linarith only [others, Nat.zero_le (k * h)]
  have enough {P : Program a b (A.Qubit ⊕ Work a b m)} (q register) (within : Within p (herAccess a b m R.array) P
      (2 * (a + b) + 3 * m + 11 + t * (R.gates * h + 2 * a + 4 * b + 6 * m + 15 + (p.query + p.side + 2 * p.test)) + a)
      (2 ^ m * (2 * (R.tables * h) + 2 * a + 8 * b + 8 * m + 18) + a * 2 ^ code.short.bits)) :
      (Program.cost p (P ++ [.outputIf q register]) : ℝ) ≤ (t + 1) * stepGates k h l + t * (p.query + p.side + 2 * p.test) ∧
      Program.memory (P ++ [.outputIf q register]) ≤ 4 * n * stepGates k h l + 4 * A.circuit.memory := by
    constructor
    · have steps := Nat.mul_le_mul_left t (by omega : R.gates * h + 2 * a + 4 * b + 6 * m + 15 ≤ stepGates k h l)
      have ends : 2 * (a + b) + 3 * m + 11 + a + 1 ≤ stepGates k h l := by omega
      have : Program.cost p (P ++ [.outputIf q register]) ≤ (t + 1) * stepGates k h l + t * (p.query + p.side + 2 * p.test) := by
        simp only [Program.cost_append, Program.cost_cons, Program.cost_nil, Instruction.cost]
        linarith only [within.cost_le, steps, ends]
      exact_mod_cast this
    · have entries := Nat.mul_le_mul rows (by omega : 2 * (R.tables * h) + 4 * a + 8 * b + 8 * m + 22 ≤ stepGates k h l)
      have memory := within.memory_le q register
      rw [code.entries_short, show 2 ^ (herAccess a b m R.array).bits = 2 ^ R.array.bits * 4 from pow_add 2 _ 2] at memory
      linarith only [memory, entries, small, Nat.succ_le_of_lt (Nat.two_pow_pos m)]
  exact ⟨enough _ _ ((within_run B code R p 0 true t).mono (Nat.le_add_right ..) (Nat.le_add_right ..)),
    fun u => enough _ _ ((within_run B code R p u false t).append ((fetchAdjacent B code).within_program (by simp)))⟩

end OneWayToHiding.Memory
