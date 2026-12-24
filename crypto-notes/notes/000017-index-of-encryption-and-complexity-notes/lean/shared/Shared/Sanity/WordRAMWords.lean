import Shared.Complexity.WordRAM.Fast.Machine
import Shared.Complexity.WordRAM.Fast.Step
import Shared.Complexity.WordRAM.Random

/-!
# The words of the word RAM

This file tests `Op.eval`, `Instr.exec`, `scale` and `Machine.wordLength`. Each operation is the usual one on unsigned numbers
modulo `2 ^ w`, and the words of a machine hold its input and address a memory of polynomial size. A program can find out
its word length, so a word length that is chosen freely is advice, long words compute too much, and the word length of a
machine can show the size of the largest entry.
-/

noncomputable section

namespace Complexity.Sanity.WordRAMWords

open WordRAM

variable {w t : ℕ} {M : Machine} {x y : List ℕ}

/-! ## Operations -/

/-- Each operation is the operation on natural numbers, reduced modulo `2 ^ w`, except that subtraction wraps around. Words
are unsigned. -/
theorem op_toNat (a b : BitVec w) :
    (Op.add.eval a b).toNat = (a.toNat + b.toNat) % 2 ^ w ∧
    ((Op.sub.eval a b).toNat + b.toNat) % 2 ^ w = a.toNat ∧
    (Op.mul.eval a b).toNat = a.toNat * b.toNat % 2 ^ w ∧
    (Op.div.eval a b).toNat = a.toNat / b.toNat ∧
    (Op.mod.eval a b).toNat = a.toNat % b.toNat ∧
    (Op.and.eval a b).toNat = a.toNat &&& b.toNat ∧
    (Op.or.eval a b).toNat = a.toNat ||| b.toNat ∧
    (Op.xor.eval a b).toNat = a.toNat ^^^ b.toNat ∧
    (Op.shiftLeft.eval a b).toNat = a.toNat * 2 ^ b.toNat % 2 ^ w ∧
    (Op.shiftRight.eval a b).toNat = a.toNat / 2 ^ b.toNat ∧
    (Op.less.eval a b).toNat = (if a.toNat < b.toNat then 1 else 0) % 2 ^ w := by
  refine ⟨BitVec.toNat_add .., ?_, BitVec.toNat_mul .., BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_and ..,
    BitVec.toNat_or .., BitVec.toNat_xor .., ?_, ?_, ?_⟩
  · rw [← BitVec.toNat_add, Op.eval, BitVec.sub_add_cancel]
  · rw [Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · rw [Op.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · simp only [Op.eval, BitVec.lt_def]; split_ifs <;> rfl

/-- The corner cases on bytes: wrapping, division by zero, long shifts, and comparison without a sign. -/
theorem op_examples :
    Op.add.eval 200#8 100#8 = 44#8 ∧ Op.sub.eval 0#8 1#8 = 255#8 ∧ Op.mul.eval 16#8 17#8 = 16#8 ∧
    Op.div.eval 200#8 7#8 = 28#8 ∧ Op.div.eval 7#8 0#8 = 0#8 ∧ Op.mod.eval 7#8 0#8 = 7#8 ∧
    Op.shiftLeft.eval 1#8 8#8 = 0#8 ∧ Op.shiftRight.eval 128#8 7#8 = 1#8 ∧ Op.less.eval 255#8 1#8 = 0#8 ∧
    Op.less.eval 1#8 255#8 = 1#8 ∧ Op.less.eval 5#8 5#8 = 0#8 := by decide

/-- Constants, entries, lengths and draws are reduced modulo `2 ^ w`, and reading past the input or drawing from an empty
stream gives zero. -/
theorem conventions_example : Program.Outputs
    [.const 0 5, .print 0, .input 0 0, .print 0, .length 0, .print 0, .draw 0, .print 0, .draw 0, .print 0] 2 [1, 6, 1, 1, 1, 1, 1] [6]
      [1, 2, 3, 2, 0] 10 ∧ Program.Outputs [.const 0 2, .input 0 0, .print 0] 2 [1, 1] [] [0] 3 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩

/-! ## The words of a machine -/

/-- The scale fits into a word. -/
theorem scale_lt (M : Machine) (x : List ℕ) : scale x < 2 ^ M.wordLength x :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

/-- The length and the entries of the input fit into a word, so they are read exactly. -/
theorem input_fits (M : Machine) (x : List ℕ) : x.length < 2 ^ M.wordLength x ∧ ∀ a ∈ x, a < 2 ^ M.wordLength x :=
  ⟨(length_le_scale x).trans_lt (scale_lt M x), fun _ mem => (le_scale mem).trans_lt (scale_lt M x)⟩

/-- On a nonempty input, the unit of word length is Mathlib's number of binary digits of the scale. -/
theorem wordLength_eq_size (M : Machine) (ne : x ≠ []) : M.wordLength x = (M.factor + 1) * (scale x).size := by
  have pos : scale x ≠ 0 := ((List.length_pos_iff.2 ne).trans_le (length_le_scale x)).ne'
  rw [Machine.wordLength]
  congr 1
  exact le_antisymm (Nat.lt_size.2 (Nat.log2_self_le pos)) (Nat.size_le.2 Nat.lt_log2_self)

/-- The number of words, and so of cells, is polynomial in the scale. -/
theorem two_pow_wordLength_le (M : Machine) (x : List ℕ) : 2 ^ M.wordLength x ≤ (2 * scale x + 2) ^ (M.factor + 1) := by
  rw [Machine.wordLength, pow_mul']
  refine Nat.pow_le_pow_left ?_ _
  rcases eq_or_ne (scale x) 0 with eq | ne
  · simp [eq]
  · have := Nat.log2_self_le ne
    omega

/-- Only words are printed. -/
theorem output_lt (p : Program) (w : ℕ) (x r : List ℕ) (t : ℕ) : ∀ a ∈ (p.run w x r t).output, a < 2 ^ w := by
  induction t with
  | zero => simp [Program.run]
  | succ t ih =>
    rw [Program.run]
    rcases p[(p.run w x r t).pc]? with _ | i
    · exact ih
    · cases i
      case print => exact List.forall_mem_append.2 ⟨ih, by simpa using BitVec.isLt _⟩
      all_goals exact ih

/-- A machine prints at most one number in a step, and only numbers that are polynomial in the scale. -/
theorem outputs_small (h : M.Outputs x y t) : y.length ≤ t ∧ ∀ a ∈ y, a < (2 * scale x + 2) ^ (M.factor + 1) :=
  ⟨h.2 ▸ M.program.length_output_le .., fun a mem => (output_lt _ _ _ _ _ a (h.2.symm ▸ mem)).trans_le (two_pow_wordLength_le M x)⟩

/-! ## Long words -/

/-- With words of unbounded length, `k` multiplications produce a number of `2 ^ k + 1` bits. So a time bound says something only
together with a bound on `w`. -/
theorem long_words_square (k : ℕ) (long : 2 ^ k < w) :
    Program.Outputs (.const 0 2 :: (List.replicate k (.op .mul 0 0 0) ++ [.print 0])) w [] [] [2 ^ 2 ^ k] (k + 2) := by
  set p : Program := .const 0 2 :: (List.replicate k (.op .mul 0 0 0) ++ [.print 0]) with hp
  have squares (i) (le : i ≤ k) : (p.run w [] [] (i + 1)).pc = i + 1 ∧ (p.run w [] [] (i + 1)).reg 0 = .ofNat w (2 ^ 2 ^ i) ∧
      (p.run w [] [] (i + 1)).output = [] := by
    induction i with
    | zero => simp [hp, Program.run, Instr.exec, Config.assign]
    | succ i ih =>
      obtain ⟨pc, reg, out⟩ := ih (by omega)
      have fetch : p[i + 1]? = some (.op .mul 0 0 0) := by simp [hp, List.getElem?_append_left, show i < k from le]
      rw [Program.run_succ, Program.next, pc, fetch]
      exact ⟨congrArg (· + 1) pc, by simp only [Instr.exec, Config.assign, Op.eval, reg, ite_true, ← BitVec.ofNat_mul, pow_succ 2 i,
        pow_mul, pow_two], out⟩
  obtain ⟨pc, reg, out⟩ := squares k le_rfl
  have fetch : p[k + 1]? = some (.print 0) := by simp [hp]
  rw [Program.Outputs, Program.run_succ, Program.next, pc, fetch]
  simp only [Instr.exec, pc, reg, out]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two long)]
  simp [hp]

/-- A constant costs one instruction, however long the words are. So if the program may depend on the size, six instructions
look up any function in a table of one word. -/
theorem long_words_hold_tables (N : ℕ) (f : ℕ → Bool) :
    ∃ p : Program, p.length = 6 ∧ ∀ a < N, p.Outputs N [a] [] [(f a).toNat] 6 := by
  refine ⟨[.const 1 (Nat.ofBits fun i : Fin N => f i), .input 2 0, .op .shiftRight 1 1 2, .const 3 1, .op .and 1 1 3, .print 1],
    rfl, fun a lt => ⟨le_rfl, ?_⟩⟩
  have index : a % 2 ^ N = a := Nat.mod_eq_of_lt (lt.trans Nat.lt_two_pow_self)
  have table := Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow fun i : Fin N => f i)
  have bit := Nat.testBit_ofBits_lt (fun i : Fin N => f i) a lt
  rw [Nat.testBit_eq_decide_div_mod_eq] at bit
  have pos : N ≠ 0 := by omega
  simp [Program.run, Instr.exec, Config.assign, Op.eval, index, table, Nat.one_mod_two_pow (Nat.pos_of_ne_zero pos),
    Nat.shiftRight_eq_div_pow, ← bit]
  rcases Nat.mod_two_eq_zero_or_one ((Nat.ofBits fun i : Fin N => f i) / 2 ^ a) with h | h <;> simp [h]

/-! ## A program sees its word length -/

/-- Compare the length of the input with half of the largest word. -/
def longWords : Program :=
  [.const 1 1, .op .sub 2 0 1, .op .shiftRight 2 2 1, .length 3, .op .less 4 2 3, .op .xor 4 4 1, .print 4]

/-- The program finds out whether the length of the input leaves the top bit of a word free. -/
theorem longWords_outputs {k : ℕ} (short : x.length < 2 ^ (k + 1)) :
    longWords.Outputs (k + 1) x [] [if x.length < 2 ^ k then 1 else 0] 7 := by
  have pos := Nat.two_pow_pos k
  have one : (BitVec.ofNat (k + 1) 1).toNat = 1 := by simp
  have half : ((0 - BitVec.ofNat (k + 1) 1) >>> 1).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, one, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by simp)]
    simp
    omega
  have less : (0 - BitVec.ofNat (k + 1) 1) >>> 1 < BitVec.ofNat (k + 1) x.length ↔ ¬ x.length < 2 ^ k := by
    rw [BitVec.lt_def, half, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
    omega
  refine ⟨le_rfl, ?_⟩
  change [((if (0 - BitVec.ofNat (k + 1) 1) >>> (BitVec.ofNat (k + 1) 1).toNat < BitVec.ofNat (k + 1) x.length then 1 else 0) ^^^
    BitVec.ofNat (k + 1) 1).toNat] = _
  rw [one]
  by_cases h : x.length < 2 ^ k
  · rw [ite_eq_right fun lt => less.1 lt h, ite_eq_left h]; simp
  · rw [ite_eq_left (less.2 h), ite_eq_right h]; simp

/-- A word length that is chosen freely is advice: with one spare bit in a word, one program computes every Boolean
function of the length of a nonempty input. -/
theorem word_length_is_advice (f : ℕ → Bool) : ∃ w : ℕ → ℕ, (∀ n, w n = n.log2 + 1 ∨ w n = n.log2 + 2) ∧
    ∀ x, x ≠ [] → longWords.Outputs (w x.length) x [] [(f x.length).toNat] 7 := by
  refine ⟨fun n => n.log2 + (f n).toNat + 1, fun n => by cases f n <;> simp, fun x ne => ?_⟩
  have lt : x.length < 2 ^ (x.length.log2 + 1) := Nat.lt_log2_self
  have le := Nat.log2_self_le (List.length_pos_iff.2 ne).ne'
  have out := longWords_outputs (x := x) (k := x.length.log2 + (f x.length).toNat)
    (lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  cases h : f x.length <;> simpa [h, lt, le.not_gt] using out

/-- The word length of a machine depends on the largest entry. If the entries are 0 and `2 n`, then seven steps find out
whether all are 0, without reading any. With the entries 0 and 1 this takes `n` steps (`WordRAMCosts.or_needs_linear_time`). -/
theorem scale_leaks (ne : x ≠ []) (entries : ∀ a ∈ x, a = 0 ∨ a = 2 * x.length) :
    Machine.Outputs ⟨longWords, 0⟩ x [if ∀ a ∈ x, a = 0 then 0 else 1] 7 := by
  have pos := List.length_pos_iff.2 ne
  have out := longWords_outputs (x := x) (k := (scale x).log2) ((length_le_scale x).trans_lt Nat.lt_log2_self)
  rw [Machine.Outputs, Machine.wordLength, Nat.zero_add, Nat.one_mul]
  split_ifs with zero
  · have size : scale x = x.length :=
      le_antisymm (scale_le_iff.2 ⟨le_rfl, fun a mem => (zero a mem).trans_le (Nat.zero_le _)⟩) (length_le_scale x)
    rwa [ite_eq_right (by rw [size]; exact (Nat.log2_self_le pos.ne').not_gt)] at out
  · obtain ⟨a, mem, nonzero⟩ : ∃ a ∈ x, a ≠ 0 := by simpa using zero
    have large : 2 * x.length ≤ scale x := ((entries a mem).resolve_left nonzero).ge.trans (le_scale mem)
    have : scale x < 2 ^ ((scale x).log2 + 1) := Nat.lt_log2_self
    rwa [ite_eq_left (by omega)] at out

end Complexity.Sanity.WordRAMWords
