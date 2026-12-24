import Shared.Sanity.WordRAMWords

/-!
# Time and space on the word RAM

This file tests `Program.run`, `Program.Outputs`, `Machine.Outputs` and `Program.UsesSpace`. Known programs take the expected
number of steps, reading is paid for, a loop has no output, and machines hold no advice. Space is measured by the largest address
that ever holds a nonzero word, and registers, input and output are free. The library also proves that polynomial time is the same as on Turing machines
(`polyTime_iff_machine`), that a Turing machine is simulated in nearly the same time (`Fast.turing`), and a time hierarchy
(`time_hierarchy`).
-/

noncomputable section

namespace Complexity.Sanity.WordRAMCosts

open WordRAM WordRAMWords Finset

variable {w t s : ℕ} {p : Program} {M : Machine} {x r y : List ℕ}

/-! ## Time -/

/-- The sum of the input. Register 0 stays zero, 1 holds one, 2 counts down and 4 holds the sum. -/
def total : Program :=
  [.const 1 1, .length 2, .jumpIfZero 2 7, .op .sub 2 2 1, .input 3 2, .op .add 4 4 3, .jumpIfZero 0 2, .print 4]

/-- The time is the number of instructions carried out: 19 on three numbers, and not 18. The sum wraps around. -/
theorem total_example : total.Outputs 4 [5, 7, 9] [] [5] 19 ∧ ¬ ∃ y, total.Outputs 4 [5, 7, 9] [] y 18 :=
  ⟨⟨by decide, by decide⟩, fun ⟨_, h⟩ => absurd h.1 (by decide)⟩

/-- Repeated entries are found by using the entries as addresses. -/
def repeats : Program :=
  [.const 1 1, .length 2, .jumpIfZero 2 10, .op .sub 2 2 1, .input 3 2, .load 4 3, .store 3 1, .jumpIfZero 4 2,
    .print 1, .jumpIfZero 0 11, .print 0]

/-- Loads see earlier stores, and the memory starts at zero. -/
theorem repeats_example : repeats.Outputs 3 [6, 1, 6] [] [1] 22 ∧ repeats.Outputs 3 [6, 1, 2] [] [0] 22 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩

/-- One machine adds up its input in linear time. -/
theorem sum_in_linear_time (x : List ℕ) : Machine.Outputs ⟨total, 1⟩ x [x.sum] (5 * x.length + 4) := by
  have fits := (input_fits ⟨total, 1⟩ x).1
  have small : x.sum < 2 ^ Machine.wordLength ⟨total, 1⟩ x := by
    have lt : scale x < 2 ^ ((scale x).log2 + 1) := Nat.lt_log2_self
    rw [Machine.wordLength, pow_mul']
    exact (List.sum_le_length_nsmul x (scale x) fun _ => le_scale).trans_lt
      ((Nat.mul_lt_mul'' ((length_le_scale x).trans_lt lt) lt).trans_eq (pow_two _).symm)
  have pos := Machine.wordLength_pos ⟨total, 1⟩ x
  rw [Machine.Outputs]
  generalize Machine.wordLength ⟨total, 1⟩ x = w at *
  have loop (k) (le : k ≤ x.length) : ∃ reg, total.run w x [] (5 * k + 2) = ⟨2, reg, fun _ => 0, [], []⟩ ∧ reg 0 = 0 ∧ reg 1 = 1 ∧
      reg 2 = .ofNat w (x.length - k) ∧ reg 4 = .ofNat w (x.drop (x.length - k)).sum := by
    induction k with
    | zero => exact ⟨_, rfl, rfl, rfl, rfl, by simp; rfl⟩
    | succ k ih =>
      obtain ⟨reg, run, zero, one, count, sum⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, x.length - k = i + 1 := ⟨x.length - (k + 1), by omega⟩
      have lt : i < x.length := by omega
      rw [hi] at count sum
      have more : reg 2 ≠ 0#w := fun e => by
        have := congrArg BitVec.toNat (count.symm.trans e)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this
      have less : reg 2 - reg 1 = .ofNat w i := by rw [count, one, BitVec.ofNat_add]; exact BitVec.add_sub_cancel ..
      rw [show 5 * (k + 1) + 2 = 5 * k + 2 + 5 by ring, Program.run_add, run, show x.length - (k + 1) = i by omega]
      refine ⟨fun r => if r = 4 then reg 4 + .ofNat w x[i] else if r = 3 then .ofNat w x[i] else if r = 2 then .ofNat w i else reg r,
        ?_, zero, one, rfl, ?_⟩
      · simp [total, Program.next, Instr.exec, Config.assign, Op.eval, more, less, zero, lt, Nat.mod_eq_of_lt (lt.trans fits)]
      · rw [List.drop_eq_getElem_cons lt, List.sum_cons, BitVec.ofNat_add, ← sum, BitVec.add_comm]
        rfl
  obtain ⟨reg, run, -, -, count, sum⟩ := loop _ le_rfl
  rw [Program.Outputs, Program.run_add (t := 5 * x.length + 2) 2, run]
  simp [total, Program.next, Instr.exec, count, sum, Nat.mod_eq_of_lt small]

/-- Print the input. -/
def copy : Program :=
  [.length 2, .const 4 1, .op .less 3 1 2, .jumpIfZero 3 8, .input 3 1, .print 3, .op .add 1 1 4, .jumpIfZero 0 2]

/-- A machine with the shortest words prints every input in linear time. -/
theorem copy_outputs (x : List ℕ) : Machine.Outputs ⟨copy, 0⟩ x x (6 * x.length + 4) := by
  have fits := scale_lt ⟨copy, 0⟩ x
  have pos := Machine.wordLength_pos ⟨copy, 0⟩ x
  unfold Machine.Outputs
  generalize Machine.wordLength ⟨copy, 0⟩ x = w at *
  have short := (length_le_scale x).trans_lt fits
  have loop (i) (le : i ≤ x.length) : let c := copy.run w x [] (6 * i + 2)
      c.pc = 2 ∧ c.reg 0 = 0 ∧ c.reg 1 = .ofNat w i ∧ c.reg 2 = .ofNat w x.length ∧ c.reg 4 = 1 ∧ c.output = x.take i := by
    induction i with
    | zero => simp [Program.run, copy, Instr.exec, Config.assign]
    | succ i ih =>
      have lt : i < x.length := le
      have ih := ih lt.le
      rw [show 6 * (i + 1) + 2 = 6 * i + 2 + 6 by omega, Program.run_add]
      generalize copy.run w x [] (6 * i + 2) = c at ih
      obtain ⟨pc, reg, mem, stream, out⟩ := c
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
      dsimp only at h₁ h₂ h₃ h₄ h₅ h₆
      subst h₁ h₆
      have index : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
      have entry : x[i] % 2 ^ w = x[i] := Nat.mod_eq_of_lt ((le_scale (List.getElem_mem lt)).trans_lt fits)
      have less : BitVec.ofNat w i < BitVec.ofNat w x.length := by
        simp [BitVec.lt_def, index, Nat.mod_eq_of_lt short, lt]
      simp [Program.next, copy, Instr.exec, Config.assign, Op.eval, h₂, h₃, h₄, h₅, less, pos.ne', index, entry, lt,
        BitVec.ofNat_add]
  have last := loop _ le_rfl
  rw [Program.Outputs, show 6 * x.length + 4 = 6 * x.length + 2 + 2 by omega, Program.run_add]
  generalize copy.run w x [] (6 * x.length + 2) = c at last
  obtain ⟨pc, reg, mem, stream, out⟩ := c
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := last
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆
  subst h₁ h₆
  simp [Program.next, copy, Instr.exec, Config.assign, Op.eval, h₃, h₄]

/-- Reading is paid for: a run of `t` steps depends on the length of the input and on at most `t` of its entries. -/
theorem reading_is_paid (p : Program) (w : ℕ) (x r : List ℕ) (t : ℕ) : ∃ S : Finset ℕ, S.card ≤ t ∧
    ∀ x' : List ℕ, x'.length = x.length → (∀ i ∈ S, x'.getD i 0 = x.getD i 0) → p.run w x' r t = p.run w x r t := by
  induction t with
  | zero => exact ⟨∅, le_rfl, fun _ _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨S, card, same⟩ := ih
    have step (a : ℕ) (h : ∀ x' : List ℕ, x'.length = x.length → x'.getD a 0 = x.getD a 0 →
        p.next x' (p.run w x r t) = p.next x (p.run w x r t)) : ∃ S : Finset ℕ, S.card ≤ t + 1 ∧
        ∀ x' : List ℕ, x'.length = x.length → (∀ i ∈ S, x'.getD i 0 = x.getD i 0) → p.run w x' r (t + 1) = p.run w x r (t + 1) :=
      ⟨insert a S, (Finset.card_insert_le ..).trans (by omega), fun x' len agree => by
        rw [Program.run_succ, Program.run_succ, same x' len fun i mem => agree i (Finset.mem_insert_of_mem mem),
          h x' len (agree a (Finset.mem_insert_self ..))]⟩
    generalize p.run w x r t = c at step
    rcases eq : p[c.pc]? with _ | i
    · exact step 0 fun _ _ _ => by simp only [Program.next, eq]
    cases i with
    | input d a => exact step (c.reg a).toNat fun _ _ h => by simp only [Program.next, eq, Instr.exec, h]
    | _ => exact step 0 fun _ len _ => by simp only [Program.next, eq, Instr.exec, len]

/-- To tell a string of `n` zeros from the strings with a single 1 takes `n` steps. -/
theorem or_needs_linear_time (M : Machine) (n t : ℕ) (zero : M.Outputs (List.replicate n 0) [0] t)
    (one : ∀ i < n, ∃ t', M.Outputs ((List.replicate n 0).set i 1) [1] t') : n ≤ t := by
  by_contra lt
  obtain ⟨S, card, same⟩ := reading_is_paid M.program (M.wordLength (List.replicate n 0)) (List.replicate n 0) [] t
  obtain ⟨i, mem, unread⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.range n) (by simp; omega)
  have hi := Finset.mem_range.1 mem
  obtain ⟨t', out⟩ := one i hi
  have size (z : List ℕ) (len : z.length = n) (small : ∀ a ∈ z, a ≤ 1) : scale z = n :=
    le_antisymm (scale_le_iff.2 ⟨len.le, fun a h => (small a h).trans (by omega)⟩) (len ▸ length_le_scale z)
  have words : M.wordLength ((List.replicate n 0).set i 1) = M.wordLength (List.replicate n 0) := by
    rw [Machine.wordLength, Machine.wordLength, size _ (by simp) fun a h => ?_, size _ (by simp) fun a h => ?_]
    · rw [List.eq_of_mem_replicate h]; omega
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      · rw [List.eq_of_mem_replicate h]; omega
      · rfl
  rw [Machine.Outputs, words] at out
  have run := same ((List.replicate n 0).set i 1) (by simp) fun j hj => by
    have ne : i ≠ j := fun eq => unread (eq ▸ hj)
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne ne]
  have also : M.program.Outputs (M.wordLength (List.replicate n 0)) ((List.replicate n 0).set i 1) [] [0] t := by
    rw [Program.Outputs, run]
    exact zero
  simpa using also.unique out

/-- No machine adds up `n` bits in fewer than `n` steps. -/
theorem sum_needs_reading {n : ℕ} (h : ∀ x : List ℕ, x.length = n → (∀ a ∈ x, a ≤ 1) → M.Outputs x [x.sum] t) : n ≤ t := by
  refine or_needs_linear_time M n t (by simpa using h (List.replicate n 0) (by simp) (by simp)) fun i hi => ⟨t, ?_⟩
  have bits (a) (mem : a ∈ (List.replicate n 0).set i 1) : a ≤ 1 := by
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    exacts [by simp [List.eq_of_mem_replicate mem], le_rfl]
  simpa [List.sum_set, hi] using h ((List.replicate n 0).set i 1) (by simp) bits

/-- A program that loops has no output, at any time. -/
theorem loop_has_no_output : ¬ Program.Outputs [.jumpIfZero 0 0] w x r y t := by
  have : (Program.run [.jumpIfZero 0 0] w x r t).pc = 0 ∧ (Program.run [.jumpIfZero 0 0] w x r t).reg 0 = 0 := by
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih => simp [Program.run_succ, Program.next, ih, Instr.exec]
  simp [Program.Outputs, this]

deriving instance Countable for Op, Instr, Machine

/-- A machine has no advice: some function of a number is computed by none, in any time. -/
theorem exists_uncomputable : ∃ f : ℕ → Bool, ∀ M : Machine, ¬ ∀ n, ∃ t, M.Outputs [n] [(f n).toNat] t := by
  classical
  have : Nonempty Machine := ⟨⟨[], 0⟩⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat Machine
  refine ⟨fun n => decide (¬ ∃ t, (e n).Outputs [n] [1] t), fun M all => ?_⟩
  obtain ⟨n, rfl⟩ := onto M
  obtain ⟨t, out⟩ := all n
  by_cases h : ∃ t, (e n).Outputs [n] [1] t
  · obtain ⟨t', out'⟩ := h
    have := Program.Outputs.unique out out'
    simp [show ∃ t, (e n).Outputs [n] [1] t from ⟨t', out'⟩] at this
  · exact h ⟨t, by simpa [h] using out⟩

/-! ## Space -/

/-- After `t` steps, at most `t` cells are nonzero. -/
theorem exists_cells_written (p : Program) (w : ℕ) (x r : List ℕ) (t : ℕ) :
    ∃ Q : Finset (BitVec w), #Q ≤ t ∧ ∀ i ∉ Q, (p.run w x r t).mem i = 0 := by
  induction t with
  | zero => exact ⟨∅, le_rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨Q, few, zero⟩ := ih
    rw [Program.run]
    rcases p[(p.run w x r t).pc]? with _ | i
    · exact ⟨Q, few.trans t.le_succ, zero⟩
    · cases i
      case store a b =>
        exact ⟨insert ((p.run w x r t).reg a) Q, (card_insert_le ..).trans (Nat.succ_le_succ few), fun i out =>
          (ite_eq_right fun e => out (mem_insert.2 (.inl e))).trans (zero i fun mem => out (mem_insert_of_mem mem))⟩
      all_goals exact ⟨Q, few.trans t.le_succ, zero⟩

/-- Registers, the input and the output are not counted: a program without stores, such as `total`, uses no space. -/
theorem usesSpace_zero (h : ∀ a b, .store a b ∉ p) : p.UsesSpace w x r 0 := fun t i _ => by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.run]
    cases fetch : p[(p.run w x r t).pc]? with
    | none => exact ih
    | some instruction =>
      cases instruction
      case store a b => exact absurd (List.mem_of_getElem? fetch) (h a b)
      all_goals exact ih

/-- In space `s`, at most `s` cells are nonzero at any time. -/
theorem ncard_nonzero_le (h : p.UsesSpace w x r s) (t : ℕ) : {i | (p.run w x r t).mem i ≠ 0}.ncard ≤ s := by
  have := Set.ncard_le_ncard_of_injOn (s := {i | (p.run w x r t).mem i ≠ 0}) (t := Set.Iio s) BitVec.toNat
    (fun i mem => not_le.1 fun le => mem (h t i le)) (fun _ _ _ _ => BitVec.toNat_inj.1) (Set.finite_Iio s)
  simpa using this

/-- Space is measured by the largest address that holds a nonzero word, and not by the number of cells. The search for repeated
entries marks the cell 6, and so uses more than six words on three entries. -/
theorem space_counts_addresses : ¬ repeats.UsesSpace 3 [6, 1, 6] [] 6 := fun h => absurd (h 7 6 (by decide)) (by decide)

/-- The search for repeated entries in 6, 1, 6 keeps to seven words. -/
theorem repeats_usesSpace : repeats.UsesSpace 3 [6, 1, 6] [] 7 := fun t i le => by
  obtain rfl : i = 7 := by revert i; decide
  rcases le_total t 22 with le | le
  · revert t; decide
  · rw [Program.run_of_halted repeats_example.1.1 le]; decide

/-- Space is not bounded by time: three steps can write to the last cell of the memory. -/
theorem space_can_exceed_time (k : ℕ) : ∃ p : Program, p.Outputs (k + 1) [] [] [] 3 ∧ ¬ p.UsesSpace (k + 1) [] [] (2 ^ (k + 1) - 1) := by
  refine ⟨[.const 1 1, .op .sub 2 0 1, .store 2 1], ⟨le_rfl, rfl⟩, fun h => ?_⟩
  have pos := Nat.two_pow_pos k
  have zero := h 3 (0 - BitVec.ofNat (k + 1) 1) (by
    rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by simp)]
    simp)
  simp [Program.run, Instr.exec, Config.assign, Op.eval] at zero

end Complexity.Sanity.WordRAMCosts
