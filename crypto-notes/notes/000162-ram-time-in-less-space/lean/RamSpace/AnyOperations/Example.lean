import RamSpace.AnyOperations.Operations
import RamSpace.Examples

/-!
# The word RAM of the introduction can compute

Constants and the operations of the textbooks, multiplication and division among them, are operations in its sense. A program of
seven instructions finds its input in memory and decides parity in linear time with logarithmic words.
-/

namespace RamSpace.AnyOperations

open Complexity Context

def Operation.const (c : ℕ) : Operation 0 := .ofComputes (fun {w} _ => .ofNat w c) (by intros; space)

def Operation.textbook (o : WordRAM.Op) : Operation 2 := .ofComputes (fun u => o.eval (u 0) (u 1)) (by intros; space)

/-- The register 0 counts down through the input, and the register 4 holds the parity so far. The register 5 stays zero. -/
abbrev parityComputer : Computer where
  program := [.apply (.const 1) 2 ![],
    .jumpIfZero 0 6, .apply (.textbook .sub) 0 ![0, 2], .load 3 0, .apply (.textbook .xor) 4 ![4, 3], .jumpIfZero 5 1,
    .print 4]
  w n := n.log2 + 1
  one_le _ := Nat.succ_pos _
  le_two_pow _ := Nat.lt_log2_self.le
  packed := false

/-- After `k` rounds, the program has the parity of the last `k` bits. -/
theorem parityComputer_rounds (x : List Bool) (k i : ℕ) (sum : i + k = x.length) :
    ∃ reg, parityComputer.run x (1 + 5 * k) = ⟨1, reg, (Config.start _ 1 x).mem, []⟩ ∧
      reg 0 = .ofNat _ i ∧ reg 2 = 1#_ ∧ reg 5 = 0#_ ∧ reg 4 = .ofNat _ ((x.drop i).count true % 2) := by
  induction k generalizing i with
  | zero => exact ⟨_, rfl, by simp_all [Computer.run, Config.start, Operation.const, Operation.ofComputes]⟩
  | succ k ih =>
    obtain ⟨reg, run, counter, one, zero, sofar⟩ := ih (i + 1) (by omega)
    have lt : i < x.length := by omega
    have fits := Nat.lt_log2_self (n := x.length)
    have positive : BitVec.ofNat (x.length.log2 + 1) (i + 1) ≠ 0#_ := by
      simp [BitVec.toNat_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lt fits)]
    have down (w) : BitVec.ofNat w (i + 1) - 1#w = .ofNat w i := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    rw [show 1 + 5 * (k + 1) = 1 + 5 * k + 5 by omega]
    generalize 1 + 5 * k = t at run
    simp [Computer.run, Instruction.exec, Config.assign, Config.start, Operation.textbook, Operation.ofComputes, WordRAM.Op.eval,
      run, counter, one, zero, sofar, positive, down, parity_drop lt, lt, Nat.mod_eq_of_lt (lt.trans fits), Nat.ofBits_succ]

theorem parityComputer_decides : SpaceConstructible parityComputer.w ∧ parityComputer.Decides parity fun n => 5 * n + 3 := by
  refine ⟨by simpa using spaceConstructible_log 0, fun x => ?_⟩
  obtain ⟨reg, run, counter, -, -, sofar⟩ := parityComputer_rounds x _ 0 (zero_add _)
  simp only [show 5 * x.length + 3 = 1 + 5 * x.length + 2 by omega]
  generalize 1 + 5 * x.length = t at run
  rcases Nat.mod_two_eq_zero_or_one (x.count true) with h | h <;>
    simp [Computer.Outputs, Computer.run, Instruction.exec, run, counter, sofar, parity, h]

end RamSpace.AnyOperations
