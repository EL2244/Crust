import QuantumEvenMansour.Reductions.Gap
import QuantumEvenMansour.Reductions.Segments

/-! # The cipher as a segment -/

namespace QuantumEvenMansour.Reduction
open Equiv
variable {n r : ℕ}

theorem cipher_eq_segment (k : Fin (r + 1) → Block n) (P : Fin r → Perm (Block n)) :
    cipher k P = Equiv.addRight (cyclicKeys k r) * segment (cyclicKeys k) P := by
  have general (keys : ℕ → Block n) : cipher (fun i => keys i) P = Equiv.addRight (keys r) * segment keys P := by
    clear k
    induction r generalizing keys with
    | zero => exact (mul_one _).symm
    | succ r ih =>
      rw [segment, ← mul_assoc, ← mul_assoc, ← ih (Fin.tail P) fun c => keys (c + 1)]
      rfl
  rw [← general]
  exact congrArg (cipher · P) (funext fun i => congrArg k (Fin.ext (Nat.mod_eq_of_lt i.2).symm))

/-- The round keys after the cipher has been wrapped in two more permutations. -/
def wrappedKeys (k : Fin (r + 1) → Block n) : ℕ → Block n
  | 0 => 0
  | c + 1 => cyclicKeys k c

/-- Removing the two outer permutations gives back the cipher. -/
theorem unwrap (k : Fin (r + 1) → Block n) (P : Fin (r + 2) → Perm (Block n)) :
    (P (Fin.last (r + 1)))⁻¹ * segment (wrappedKeys k) P * (P 0)⁻¹ = cipher k fun i => P i.succ.castSucc := by
  have noKey : Equiv.addRight (wrappedKeys k 0) = (1 : Perm (Block n)) := addRight_zero
  rw [cipher_eq_segment, segment_last, segment_succ, noKey]
  simp only [mul_one, mul_assoc, inv_mul_cancel_left, Fin.castSucc_zero, mul_inv_cancel]
  rfl

end QuantumEvenMansour.Reduction
