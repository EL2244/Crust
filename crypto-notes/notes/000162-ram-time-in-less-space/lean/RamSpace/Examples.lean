import RamSpace.GridTapes
import RamSpace.Hierarchy
import RamSpace.IndexTapes.Statement
import RamSpace.LogarithmicCost.Statement
import RamSpace.Programs

/-!
# The hypotheses can be met

A program of eleven instructions decides parity in linear time with logarithmic words. So some word RAM in the sense of
Definition 3.3 does too. A machine decides at most one language, and the hypotheses on the word length in Theorems 1.1 and 1.2
cannot be left out.

Random-access Turing machines include the ordinary ones, and they reach any address that their input names in the time to copy
it. A RAM with logarithmic cost decides parity in linear time, and it looks up a bit at a position that it has computed.
-/

namespace RamSpace

open Complexity Filter Shared WordRAM

/-- The strings with an odd number of ones. -/
def parity : Lang := {x | x.count true % 2 = 1}

theorem parity_drop {x : List Bool} {i : ℕ} (lt : i < x.length) :
    (x.drop i).count true % 2 = (x.drop (i + 1)).count true % 2 ^^^ x[i].toNat := by
  rw [List.drop_eq_getElem_cons lt, List.count_cons, ← Nat.mod_add_mod]
  rcases Nat.mod_two_eq_zero_or_one ((x.drop (i + 1)).count true) with h | h <;> rw [h] <;> cases x[i] <;> rfl

/-- The register 0 counts down through the input, and the parity so far is kept in memory. The register 4 stays zero. -/
def parityProgram : Program :=
  [.length 0, .const 1 1,
   .jumpIfZero 0 9, .op .sub 0 0 1, .input 2 0, .load 3 4, .op .xor 3 3 2, .store 4 3, .jumpIfZero 4 2,
   .load 3 4, .print 3]

/-- After `k` rounds, the program has the parity of the last `k` bits. -/
theorem parityProgram_rounds {w : ℕ} (x : List Bool) (fits : x.length < 2 ^ w) (k i : ℕ) (sum : i + k = x.length) :
    ∃ reg mem, parityProgram.run w (x.map Bool.toNat) [] (2 + 7 * k) = ⟨2, reg, mem, [], []⟩ ∧
      reg 0 = .ofNat w i ∧ reg 1 = 1#w ∧ reg 4 = 0#w ∧ mem 0#w = .ofNat w ((x.drop i).count true % 2) := by
  induction k generalizing i with
  | zero => exact ⟨_, _, rfl, by simp_all [Program.run, parityProgram, Instr.exec, Config.assign]⟩
  | succ k ih =>
    obtain ⟨reg, mem, run, counter, one, zero, cell⟩ := ih (i + 1) (by omega)
    have lt : i < x.length := by omega
    have positive : BitVec.ofNat w (i + 1) ≠ 0#w := by
      simp [BitVec.toNat_eq, Nat.mod_eq_of_lt (show i + 1 < 2 ^ w by omega)]
    have down : BitVec.ofNat w (i + 1) - 1#w = .ofNat w i := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    rw [show 2 + 7 * (k + 1) = 2 + 7 * k + 7 by omega]
    generalize 2 + 7 * k = t at run
    unfold parityProgram at run ⊢
    simp [Program.run, Instr.exec, Config.assign, Op.eval, run, counter, one, zero, cell, positive, down, parity_drop lt, lt,
      Nat.mod_eq_of_lt (lt.trans fits), and_assoc]

theorem parityProgram_decides : ProgramDecides parityProgram .bitwise (fun n => n.log2 + 1) parity fun n => 7 * n + 5 := by
  refine ⟨fun n => ⟨Nat.succ_pos _, Nat.lt_log2_self.le⟩, fun x => ?_⟩
  obtain ⟨reg, mem, run, counter, -, zero, cell⟩ := parityProgram_rounds x Nat.lt_log2_self _ 0 (zero_add _)
  simp only [InputFormat.words, show 7 * x.length + 5 = 2 + 7 * x.length + 3 by omega]
  generalize 2 + 7 * x.length = t at run
  unfold parityProgram at run ⊢
  rcases Nat.mod_two_eq_zero_or_one (x.count true) with h | h <;>
    simp [Program.Outputs, Program.run, Instr.exec, Config.assign, run, counter, zero, cell, parity, h]

theorem exists_ram_decides_parity :
    ∃ (R : RAM) (c : ℕ), (∀ n, R.w n = c * (n.log2 + 1)) ∧ SpaceConstructible R.w ∧ R.Decides parity fun n => 7 * n + 5 := by
  obtain ⟨c, ram⟩ := programs_are_rams parityProgram .bitwise
  obtain ⟨R, words, decides⟩ := ram _ _ _ parityProgram_decides
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_mul_pos_right (words 0 ▸ Nat.zero_lt_of_lt (R.two_le 0)))
  exact ⟨R, _, words, funext words ▸ spaceConstructible_log k, decides⟩

/-- The hypotheses of Theorem 1.2 on the word length and on the time hold for this word RAM, with `ε = 1/2`. -/
theorem exists_fast_ram : ∃ (R : RAM) (t : ℕ → ℕ), ExponentAtMost R.w 0 ∧
    (fun n => (t n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (3 / 2 - 1 / 2 : ℝ)) ∧ R.Decides parity t := by
  obtain ⟨R, c, words, -, decides⟩ := exists_ram_decides_parity
  simp only [Nat.log2_eq_log_two] at words
  refine ⟨R, _, funext words ▸ (ExponentAtMost.id.log.add_const le_rfl 1).const_mul c, .of_bound 12 ?_, decides⟩
  filter_upwards [eventually_ge_atTop 1] with n pos
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 pos
  rw [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.norm_natCast, Real.norm_natCast]
  push_cast
  linarith

/-- With words of about `n` bits, every language in linear space is decided in one step. -/
theorem exists_ram_one_step {K : Lang} (h : K ∈ DSPACE fun n => n) :
    ∃ R : RAM, (∀ n, R.w n = n + Nat.log 2 n + 2) ∧ R.Decides K fun _ => 1 := exists_ram_of_mem_DSPACE h

open Classical Context in
/-- Theorem 1.1 needs its hypothesis on the word length: the parity of `w(n)` can hold the answer to an undecidable question. -/
theorem exists_ram_undecidable :
    ∃ (R : RAM) (K : Lang), (R.Decides K fun _ => 1) ∧ (∀ S, K ∉ DSPACE S) ∧ ¬ SpaceConstructible R.w := by
  let rejects (n : ℕ) : Prop := ∃ s, universal n (.replicate n false) s = some [false]
  let w (n : ℕ) := 2 * (n + 1) + (decide (rejects n)).toNat
  have addresses (n) : n ≤ 2 ^ w n := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by simp only [w]; omega))
  let M (x : List Bool) : Machine (w x.length) := .ofAnswers fun _ _ _ => .ofNat _ (2 * (w x.length % 2) + 1)
  have two (n) : 2 ≤ w n := by simp only [w]; omega
  let R : RAM := ⟨w, two, addresses, M, uniform_of_computes (fun n => Nat.zero_lt_of_lt (two n)) addresses M
    fun _ _ hw fits _ _ => by simp only [M, Machine.answer_ofAnswers]; space⟩
  have decides : R.Decides {x | rejects x.length} fun _ => 1 := fun x => by
    have : 1 < w x.length := two _
    refine ⟨0, one_pos, ?_, nofun, ?_⟩ <;>
      simp only [Machine.state_succ, R, M, Machine.ofAnswers, BitVec.getLsbD_ofNat, Set.mem_setOf_eq] <;>
      by_cases h : rejects x.length <;> simp [w, h, Nat.add_mod] <;> first | omega | decide | exact fun _ => rfl
  have hard (S) : {x : List Bool | rejects x.length} ∉ DSPACE S := fun ⟨T, c, run⟩ => by
    obtain ⟨C, enough⟩ := Universal.exists_budget T
    have run := run (.replicate (Universal.description T) false)
    simp only [Set.mem_setOf_eq, List.length_replicate] at run
    by_cases h : rejects (Universal.description T) <;> simp only [h, decide_true, decide_false] at run
    · exact nomatch Universal.eq_of_universal run.1.choose_spec h.choose_spec
    · exact h ⟨_, enough _ _ _ _ run le_rfl⟩
  exact ⟨R, _, decides, hard, fun h => hard _ (simulation R _ _ h decides)⟩

theorem RAM.Decides.unique {R : RAM} {K K' : Lang} {t t' : ℕ → ℕ} (h : R.Decides K t) (h' : R.Decides K' t') : K = K' :=
  Set.ext fun x => by
    rcases le_total (t x.length) (t' x.length) with le | le
    exacts [decide_eq_decide.1 (((h x).iff le).1 (h' x)), (decide_eq_decide.1 (((h' x).iff le).1 (h x))).symm]

/-- An address is read from the whole index tape: after `t` steps all cells from the number `t` on are blank. -/
theorem RandomAccessTM.index_blank (T : RandomAccessTM) (x : List Bool) (t : ℕ) (k : Fin T.tapes) :
    (T.run x t).indexHead k ≤ t ∧ ∀ i ≥ t, (T.run x t).index k i = none := by
  induction t with
  | zero => exact ⟨le_rfl, fun _ _ => rfl⟩
  | succ t ih =>
    simp only [RandomAccessTM.run]
    split
    · exact ⟨by omega, fun i le => ih.2 i (by omega)⟩
    dsimp only
    generalize RandomAccessTM.Action.indexMove _ k = move
    rcases move with _ | m
    · exact ⟨Nat.zero_le _, fun _ _ => rfl⟩
    · exact ⟨by cases m <;> simp only [Move.offset] <;> omega, fun i le =>
        (Function.update_of_ne (show i ≠ (T.run x t).indexHead k by omega) ..).trans (ih.2 i (by omega))⟩

/-- It writes the address 2 on its index tape, with a fourth symbol in place of 0. It jumps there and answers with the bit that it
finds. -/
abbrev jumper : RandomAccessTM where
  states := 4
  tapes := 1
  symbols := 1
  start := 0
  input := 0
  highFirst := false
  action q cells _ :=
    { next := if q = 3 then .inr (cells 0 = some (.inl true)) else .inl (q + 1)
      write := cells
      move := fun _ => if q = 2 then none else some .stay
      indexWrite := fun _ => some (if q = 1 then .inl true else .inr 0)
      indexMove := fun _ => some .right }

theorem jumper_decides : jumper.Decides {x | x[2]? = some true} fun n => n + 4 := by
  intro x
  dsimp only
  induction x.length with
  | zero => simp [RandomAccessTM.run, RandomAccessTM.target, RandomAccessTM.address, Move.offset, Nat.ofBits_succ]
  | succ n ih => rw [Nat.add_right_comm, RandomAccessTM.run]; simp only [ih]

theorem jumper_needs_four_steps (K : Lang) : ¬ jumper.Decides K fun _ => 3 := fun h => by
  simpa [RandomAccessTM.run] using h []

/-- It writes 1, 1, 0 on its index tape and jumps. With the most significant bit first the address is 6, and otherwise 3. -/
abbrev orderedJumper (highFirst : Bool) : RandomAccessTM where
  states := 5
  tapes := 1
  symbols := 0
  start := 0
  input := 0
  highFirst := highFirst
  action q cells _ :=
    { next := if q = 4 then .inr (cells 0 = some (.inl true)) else .inl (q + 1)
      write := cells
      move := fun _ => if q = 3 then none else some .stay
      indexWrite := fun _ => some (.inl (q < 2))
      indexMove := fun _ => some .right }

theorem orderedJumper_decides (b : Bool) : (orderedJumper b).Decides {x | x[if b then 6 else 3]? = some true} fun n => n + 5 := by
  intro x
  dsimp only
  induction x.length with
  | zero => cases b <;> simp [RandomAccessTM.run, RandomAccessTM.target, RandomAccessTM.address, RandomAccessTM.highAddress,
      RandomAccessTM.leadingBits, List.range_succ, Function.update, Move.offset, Nat.ofBits_succ]
  | succ n ih => rw [Nat.add_right_comm, RandomAccessTM.run]; simp only [ih]

/-- The input begins with the bits of an address, each after a 1, and a 0 ends them. The machine copies the address to its index
tape, jumps, and answers with the bit that it finds. -/
abbrev indexer : RandomAccessTM where
  states := 3
  tapes := 1
  symbols := 0
  start := 0
  input := 0
  highFirst := false
  action q cells index :=
    { next := if q = 2 then .inr (cells 0 = some (.inl true))
        else .inl (if q = 1 then 0 else if cells 0 = some (.inl true) then 1 else 2)
      write := cells
      move := fun _ => if q = 0 ∧ cells 0 ≠ some (.inl true) then none else some .right
      indexWrite := if q = 1 then cells else index
      indexMove := fun _ => some (if q = 1 then .right else .stay) }

theorem indexer_copies (a z : List Bool) :
    let x := a.flatMap (fun b => [true, b]) ++ z
    let c := indexer.run x (2 * a.length)
    c.state = .inl 0 ∧ c.tape = (indexer.run x 0).tape ∧ c.head 0 = ↑(2 * a.length) ∧ c.indexHead 0 = a.length ∧
      c.index 0 = fun i => a[i]?.map .inl := by
  induction a using List.reverseRecOn generalizing z with
  | nil => simp [RandomAccessTM.run]
  | append_singleton a b ih =>
    obtain ⟨state, tape, head, indexHead, index⟩ := ih (true :: b :: z)
    have length : (a.flatMap fun b => [true, b]).length = 2 * a.length := by simp [mul_comm]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc, List.cons_append, List.nil_append,
      List.length_append, List.length_singleton, Nat.mul_succ]
    generalize hx : a.flatMap (fun b => [true, b]) ++ true :: b :: z = x at *
    have mark : x[2 * a.length]? = some true := by simp [← hx, ← length]
    have bit : x[2 * a.length + 1]? = some b := by simp [← hx, ← length, List.getElem?_append_right]
    have cell (i : ℕ) : (indexer.run x (2 * a.length)).tape 0 i = x[i]?.map .inl := by simp [tape, RandomAccessTM.run]
    have next := (cell _).trans (congrArg _ bit)
    simp only [RandomAccessTM.run, state, head, cell, mark] at tape ⊢
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at next
    simp [Move.offset, head, indexHead, index, next, ← tape, add_assoc, funext_iff, Function.update_apply]
    grind

/-- The bit at any address that the input names is found in time proportional to the length of the address. -/
theorem indexer_reads (a z : List Bool) :
    let x := a.flatMap (fun b => [true, b]) ++ false :: z
    (indexer.run x (2 * a.length + 2)).state = .inr (x[Nat.ofBits a.get]? = some true) := by
  intro x
  obtain ⟨state, tape, head, -, index⟩ := indexer_copies a (false :: z)
  have cell (i : ℕ) : (indexer.run x (2 * a.length)).tape 0 i = x[i]?.map .inl := by simp [x, tape, RandomAccessTM.run]
  have mark : x[2 * a.length]? = some false := by
    have length : (a.flatMap fun b => [true, b]).length = 2 * a.length := by simp [mul_comm]
    simp [x, ← length]
  have address : indexer.target (fun i => a[i]?.map .inl) (2 * a.length) = Nat.ofBits a.get := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp [RandomAccessTM.target, RandomAccessTM.address, Nat.testBit_ofBits]
    by_cases lt : i < a.length
    · simp [lt, show i < 2 * a.length by omega]
    · simp [lt]
  simp only [RandomAccessTM.run, x, state, head, index, address] at cell mark ⊢
  have here := (cell _).trans (congrArg _ mark)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Option.map_some] at here
  simp [here]
  simp [← here, cell]

/-- The first tape holds the input. The control remembers the last direction of its head, which tells the two ends of the input
apart, and the first bit that was printed. -/
noncomputable abbrev RandomAccessTM.ofTuring (M : TuringMachine) : RandomAccessTM where
  states := Fintype.card (Fin M.states × Bool × Option Bool)
  tapes := M.tapes + 1
  symbols := 0
  start := Fintype.equivFin _ (M.start, false, none)
  input := 0
  highFirst := false
  action q cells _ :=
    let bit (k) : Option Bool := (cells k).bind Sum.getLeft?
    let q := (Fintype.equivFin _).symm q
    let a := M.action q.1 (bit 0) fun k => bit k.succ
    let back := match a.inputMove with | .left => true | .stay => q.2.1 | .right => false
    let first := q.2.2.or a.print
    { next := a.next.elim (.inr (first = some true)) fun s => .inl (Fintype.equivFin _ (s, back, first))
      write := Fin.cons (cells 0) fun k => (a.write k).map .inl
      move := Fin.cons (some (if bit 0 = none ∧ back = q.2.1 then .stay else a.inputMove)) fun k => some (a.move k)
      indexWrite := fun _ => none
      indexMove := fun _ => none }

theorem RandomAccessTM.run_ofTuring (M : TuringMachine) (x : List Bool) (t : ℕ) :
    let c := M.run x t
    let d := (ofTuring M).run x t
    ∃ back, d.state = c.state.elim (.inr (c.output.head? = some true))
        (fun s => .inl (Fintype.equivFin _ (s, back, c.output.head?))) ∧
      (c.inputHead = 0 → back = true) ∧ (c.inputHead = x.length + 1 → back = false) ∧ c.inputHead ≤ x.length + 1 ∧
      d.head 0 + 1 = c.inputHead ∧ (∀ k : Fin M.tapes, d.head k.succ = c.head k) ∧
      (d.tape 0 = fun i => if 0 ≤ i then x[i.toNat]?.map .inl else none) ∧
      ∀ (k : Fin M.tapes) i, d.tape k.succ i = (c.tape k i).map .inl := by
  induction t with
  | zero => exact ⟨false, rfl, nofun, fun _ => rfl, Nat.le_add_left .., rfl, fun _ => rfl, by simp [run], by
      simp [run, TuringMachine.run]⟩
  | succ t ih =>
    obtain ⟨back, state, low, high, le, head, heads, tape, tapes⟩ := ih
    dsimp only
    rw [TuringMachine.run, run]
    generalize M.run x t = c, (ofTuring M).run x t = d at *
    rcases now : c.state with _ | s <;> simp only [now, Option.elim] at state <;> simp only [state, TuringMachine.step, now]
    · exact ⟨back, by simp, low, high, le, head, heads, tape, tapes⟩
    have input : (d.tape 0 (d.head 0)).bind Sum.getLeft? = TuringMachine.inputCell x c.inputHead := by
      rw [tape, eq_sub_of_add_eq head]
      cases c.inputHead <;> simp [run, TuringMachine.inputCell, Option.bind_map, Function.comp_def]
    have work (k : Fin M.tapes) : (d.tape k.succ (d.head k.succ)).bind Sum.getLeft? = c.tape k (c.head k) := by
      simp [heads, tapes, Option.bind_map, Function.comp_def]
    have blank : TuringMachine.inputCell x c.inputHead = none ↔ c.inputHead = 0 ∨ c.inputHead = x.length + 1 := by
      rcases h : c.inputHead with _ | i <;> simp [TuringMachine.inputCell]
      omega
    simp only [Equiv.symm_apply_apply, input, work, blank, Fin.cons_zero, Fin.cons_succ, Function.update_eq_self]
    generalize M.action s _ _ = a
    refine ⟨match a.inputMove with | .left => true | .stay => back | .right => false,
      ?_, ?_, ?_, min_le_right .., ?_, ?_, tape, ?_⟩
    · cases a.next <;> cases a.print <;> simp
    · cases a.inputMove <;> simp only [Move.offset] <;> grind
    · cases a.inputMove <;> simp only [Move.offset] <;> grind
    · cases a.inputMove <;> cases back <;> split_ifs <;> simp only [Move.offset] <;> grind
    · simp [heads]
    · simp [heads, tapes, Function.update_apply, apply_ite (Option.map _)]

/-- A random-access Turing machine does in the same time whatever a Turing machine does. -/
theorem exists_randomAccessTM_of_mem_DTIME {K : Lang} {t : ℕ → ℕ} (h : K ∈ DTIME t) :
    ∃ (T : RandomAccessTM) (c : ℕ), T.Decides K fun n => c * t n + c := by
  obtain ⟨M, c, run⟩ := h
  refine ⟨.ofTuring M, c, fun x => ?_⟩
  obtain ⟨_, state, -⟩ := RandomAccessTM.run_ofTuring M x (c * t x.length + c)
  rw [(run x).1, (run x).2] at state
  exact state.trans (by by_cases mem : x ∈ K <;> simp [mem])

/-- If its input begins with 1, it marks a neighbouring cell off the axis of the input. Then it goes around a triangle and
answers whether it finds the mark. -/
abbrev cornerer : GridTM where
  states := 6
  tapes := 1
  symbols := 1
  dimension := 2
  start := 0
  input := 0
  axis := 0
  action q cells :=
    { next := if q = 0 then .inl (if cells 0 = some (.inl true) then 1 else 2)
        else if q = 5 then .inr (cells 0 = some (.inr 0)) else .inl (if q = 1 then 3 else q + 1)
      write := if q = 1 then fun _ => some (.inr 0) else cells
      move := fun _ => if q = 0 then ![.stay, .left] else if q ≤ 2 then ![.right, .stay] else if q = 3 then ![.stay, .left]
        else ![.left, .right] }

theorem cornerer_decides : cornerer.Decides {x | x[0]? = some true} fun n => n + 5 := by
  intro x
  refine GridTM.state_run_of_le (t := 5) ?_ (Nat.le_add_left ..)
  rcases x with _ | ⟨_ | _, x⟩ <;> simp [GridTM.run, Move.offset, Function.update_apply, funext_iff, Fin.forall_fin_two]

/-- The cell 0 holds the parity so far, the cell 1 the constant 1, and the cell 2 the symbol that was read. -/
def LogarithmicCost.parityProgram : List LogarithmicCost.Instruction :=
  [.const 1 1,
   .read 2, .jumpIfPositive 2 4, .jumpIfPositive 1 9,
   .sub 2 2 1, .jumpIfPositive 2 7, .jumpIfPositive 1 1,
   .sub 0 1 0, .jumpIfPositive 1 1]

open LogarithmicCost (step start) in
/-- After `k` rounds, it has the parity of the first `k` bits. -/
theorem LogarithmicCost.parityProgram_rounds (x : List Bool) (k : ℕ) (le : k ≤ x.length) :
    ∃ n X t, (step parityProgram x)^[n] start = ⟨1, X, k, t⟩ ∧
      X 0 = ((x.take k).count true % 2 : ℕ) ∧ X 1 = 1 ∧ t ≤ 15 * k + 1 := by
  induction k with
  | zero => exact ⟨1, _, _, rfl, rfl, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨n, X, t, run, sofar, one, time⟩ := ih (by omega)
    refine ⟨5 + x[k].toNat + n, ?_⟩
    have symbol := List.getElem?_eq_getElem le
    rw [Function.iterate_add_apply, run, List.take_succ_eq_append_getElem le, List.count_append, ← Nat.mod_add_mod]
    generalize x[k] = b at symbol
    have two : Nat.size 2 = 2 := Nat.size_pow (n := 1)
    rcases Nat.mod_two_eq_zero_or_one ((x.take k).count true) with h | h <;> rw [h] at sofar ⊢ <;> cases b <;>
      simp [step, parityProgram, Instruction.exec, Instruction.cost, Config.assign, symbol, sofar, one, two, and_assoc] <;> omega

theorem LogarithmicCost.parityProgram_decides : Decides parityProgram parity fun n => 15 * n + 5 := by
  intro x
  obtain ⟨n, X, t, run, sofar, one, time⟩ := parityProgram_rounds x _ le_rfl
  refine ⟨3 + n, ?_⟩
  rw [Function.iterate_add_apply, run]
  simp [step, parityProgram, Instruction.exec, Instruction.cost, Config.assign, sofar, one, parity]
  omega

/-- It stores the input in the cells 0, 1, 2, … and counts its ones. Then it loads the bit whose position is that count. -/
def LogarithmicCost.lookupProgram : List LogarithmicCost.Instruction :=
  [.const (-1) 1,
   .read (-3), .jumpIfPositive (-3) 4, .jumpIfPositive (-1) 9,
   .sub (-3) (-3) (-1), .store (-2) (-3), .add (-4) (-4) (-3), .add (-2) (-2) (-1), .jumpIfPositive (-1) 1,
   .load 0 (-4)]

open LogarithmicCost (step start) in
/-- After `k` rounds, it has stored the first `k` bits and counted their ones. -/
theorem LogarithmicCost.lookupProgram_rounds (x : List Bool) (k : ℕ) (le : k ≤ x.length) :
    ∃ X t, (step lookupProgram x)^[7 * k + 1] start = ⟨1, X, k, t⟩ ∧ X (-1) = 1 ∧ X (-2) = k ∧
      X (-4) = (x.take k).count true ∧ (∀ i : ℕ, X i = if i < k then (x[i]?.getD false).toNat else 0) ∧
      t ≤ k * (3 * x.length.size + 16) + 1 := by
  induction k with
  | zero => exact ⟨_, _, rfl, rfl, rfl, rfl, fun i => Function.update_of_ne (show (i : ℤ) ≠ -1 by omega) 1 0, by
      simp [start, Instruction.cost]⟩
  | succ k ih =>
    obtain ⟨X, t, run, one, pointer, count, cells, time⟩ := ih (by omega)
    have symbol := List.getElem?_eq_getElem le
    rw [show 7 * (k + 1) + 1 = 7 + (7 * k + 1) by omega, Function.iterate_add_apply, run, List.take_succ_eq_append_getElem le]
    generalize x[k] = b at symbol
    have two : Nat.size 2 = 2 := Nat.size_pow (n := 1)
    have := Nat.size_le_size (Nat.le_of_succ_le le)
    have := Nat.size_le_size ((List.count_le_length (a := true)).trans (List.length_take_le' k x))
    cases b <;>
      simp [step, lookupProgram, Instruction.exec, Instruction.cost, Config.assign, symbol, one, pointer, count, two, and_assoc,
        Function.update_apply,
        show (k : ℤ) ≠ -1 ∧ (k : ℤ) ≠ -2 ∧ (k : ℤ) ≠ -3 ∧ (k : ℤ) ≠ -4 by omega, eq_comm (b := (k : ℤ))]
    all_goals
      refine ⟨fun i => ?_, by rw [Nat.succ_mul]; omega⟩
      rw [cells]
      rcases lt_trichotomy i k with lt | rfl | lt
      · simp [lt, lt.ne', lt.le]
      · simp [symbol]
      · simp [lt.ne, lt.not_gt, lt.not_ge]

theorem LogarithmicCost.lookupProgram_decides :
    Decides lookupProgram {x | x[x.count true]? = some true} fun n => (n + 1) * (3 * n.size + 16) := by
  intro x
  obtain ⟨X, t, run, one, -, count, cells, time⟩ := lookupProgram_rounds x _ le_rfl
  refine ⟨4 + (7 * x.length + 1), ?_⟩
  have := Nat.size_le_size (List.count_le_length (a := true) (l := x))
  rw [List.take_length] at count
  replace cells (i : ℕ) : X i = (x[i]?.getD false).toNat := by rw [cells]; split <;> simp_all
  rw [Function.iterate_add_apply, run]
  rcases h : x[x.count true]? with _ | _ | _ <;>
    simp [step, lookupProgram, Instruction.exec, Instruction.cost, Config.assign, one, count, cells, h, Function.update_apply,
      add_one_mul] <;> omega

/-- The constant costs 1, and the sum costs 1 and twice the three digits of 4. -/
theorem LogarithmicCost.time_double : ((step [.const 0 4, .add 0 0 0] [])^[2] start).time = 8 := by
  have four : Nat.size 4 = 3 := Nat.size_pow (n := 2)
  simp [step, start, Instruction.exec, Instruction.cost, Config.assign, four]

end RamSpace
