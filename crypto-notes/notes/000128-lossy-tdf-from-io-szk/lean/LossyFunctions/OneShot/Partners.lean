import LossyFunctions.Meter.Program
import LossyFunctions.Hybrids.Strings

/-!
# Partners

In the mode with equal images, each input of the claw-free function has one partner with the same value, in the other
half. The keys lead from an input to its partner.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function

variable (P : PermutableFamily) (n k : ℕ) (K : (Str k × Str k) × Str k)

/-- The preimage of `y` in the half `b`. -/
def preimage (b : F2) (y : Str (clawLength n)) : Str (n + 1) :=
  Fin.cons b ((P.perm k n (if b = 0 then K.1.1 else K.1.2)).symm
    (Fin.tail (fit (n + 1) (P.perm k (clawLength n) K.2 y))))

/-- The input `z` if `b = 0`, and its partner if `b = 1`. -/
def turn (b : F2) (z : Str (n + 1)) : Str (n + 1) := preimage P n k K (z 0 + b) (clawProgram P false n k K z)

theorem succ_le_clawLength : n + 1 ≤ clawLength n := (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)

variable {P n k K}

theorem preimage_clawProgram (mode : Bool) (z : Str (n + 1)) :
    preimage P n k K (z 0) (clawProgram P mode n k K z) = z := by
  simp [preimage, clawProgram, pairOfPermutations, fit_fit (.inl (succ_le_clawLength n))]

theorem clawProgram_eq_iff {mode : Bool} {z z' : Str (n + 1)} :
    clawProgram P mode n k K z = clawProgram P mode n k K z' ↔
    (mode = true → z 0 = z' 0) ∧ pairOfPermutations P n k K.1 z = pairOfPermutations P n k K.1 z' := by
  cases mode <;> simp [clawProgram, (fit_injective (succ_le_clawLength n)).eq_iff]

@[simp] theorem turn_apply_zero (b : F2) (z : Str (n + 1)) : turn P n k K b z 0 = z 0 + b := rfl

@[simp] theorem turn_zero (z : Str (n + 1)) : turn P n k K 0 z = z := by rw [turn, add_zero, preimage_clawProgram]

@[simp] theorem clawProgram_turn (b : F2) (z : Str (n + 1)) :
    clawProgram P false n k K (turn P n k K b z) = clawProgram P false n k K z := by
  simp [turn, preimage, clawProgram, pairOfPermutations, fit_fit (.inl (succ_le_clawLength n))]

@[simp] theorem turn_turn (b : F2) (z : Str (n + 1)) : turn P n k K b (turn P n k K b z) = z := by
  rw [turn, clawProgram_turn, turn_apply_zero, LinearBits.add_add_cancel_right, preimage_clawProgram]

end LossyFunctions.OneShot
