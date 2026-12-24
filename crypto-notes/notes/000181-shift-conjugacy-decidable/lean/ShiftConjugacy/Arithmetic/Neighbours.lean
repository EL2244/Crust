import ShiftConjugacy.Arithmetic.Weighted
import ShiftConjugacy.Arithmetic.SmallSolutions
import ShiftConjugacy.Arithmetic.Nilpotent
/-!
# The reduced frames of nearby lattices

The matrix g between the reduced frames of two nearby lattices need not be small, because a long basis vector can absorb
a large multiple of a short one. But it becomes small when multiplied by a unipotent automorphism. Keep the entries that
are known to be small, and solve for the others again.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} {s s' : Weights ι} {g : Frame ι}

/-- The size of the equations that fix a small entry of g, or say that g intertwines two small matrices. -/
def equationBound (n : ℕ) : ℕ := n * (n ! * n) + n * (n ! * n) + n ! * (n * (n ! * n)) + 1

def correctionBound (n m : ℕ) : ℕ := n * solutionBound n (equationBound n) (m * (n ! * n !)) + n !

/-- A bounded map becomes small when a multiple of an integer matrix Y is subtracted. This Y has entries only from a
long vector to a much shorter one, and intertwines the same small matrices as the map does. -/
theorem Bounded.exists_small_difference {g : Matrix ι ι ℚ} (h : Bounded n (weighted s) (weighted s') g)
    (hι : Fintype.card ι ≤ n) (hm : 0 < m) : ∃ Y : Matrix ι ι ℤ,
      (∀ j k, s j ≤ (n ! * n : ℕ) * s' k → Y j k = 0) ∧
      (∀ x x', Small n x → Small n x' → x * g = g * x' → (n ! : ℚ) • (x * toRat Y) = (n ! : ℚ) • (toRat Y * x')) ∧
      Small (correctionBound n m) (g - (m * n ! : ℚ) • toRat Y) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix ι ι ℤ, ∀ j k, Z j k = n ! * g j k := by
    choose Z hZ using fun j k => mem_ints.1 (h.entry_mem j k)
    exact ⟨of Z, hZ⟩
  obtain ⟨Y, small, solves⟩ := exists_small_solution hι (equationBound n)
    (Nat.mul_pos hm (Nat.mul_pos n.factorial_pos n.factorial_pos)) Z
  unfold equationBound at solves
  refine ⟨Y, fun j k le => ?_, fun x x' hx hx' eq => ?_, ?_⟩
  · -- This entry of the numerator Z is small, so it is kept.
    have of_g := h.abs_le_of_weight_le le
    have of_Z : |(Z j k : ℚ)| ≤ n ! * (n * (n ! * n) : ℕ) := by rw [hZ, abs_mul, Nat.abs_cast]; gcongr
    replace of_Z : |Z j k| ≤ (n ! * (n * (n ! * n)) : ℕ) := by exact_mod_cast of_Z
    exact congrFun₂ (solves _ ((Tame.entry j k).mono (by omega))
      (entriesLE_mono (n := n ! * (n * (n ! * n))) (fun _ _ => of_Z) (by omega))) j k
  · -- Between the numerators of x and x', the equation P Z = Z P' has small coefficients.
    obtain ⟨P, hP, e⟩ := hx.exists_int
    obtain ⟨P', hP', e'⟩ := hx'.exists_int
    have intertwines : P * Z = Z * P' := toRat_injective <| by
      simp only [map_mul, e, e', show toRat Z = (n ! : ℚ) • g from Matrix.ext hZ, Matrix.smul_mul, Matrix.mul_smul, eq]
    have kept := solves _ (((Tame.mul_left hι hP).sub (Tame.mul_right hι hP')).mono (by omega))
      (by simpa only [intertwines, sub_self] using entriesLE_zero)
    simpa only [map_mul, e, e', Matrix.smul_mul, Matrix.mul_smul] using congrArg toRat (sub_eq_zero.1 kept)
  · have numerator (j k) :
        n ! * (g - (m * n ! : ℚ) • toRat Y) j k = ((Z - ((m * (n ! * n !) : ℕ) : ℤ) • Y) j k : ℤ) := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, toRat_apply]
      push_cast
      rw [hZ]; ring
    refine small_of_entries hι n.factorial_pos (fun j k => ?_) fun j k => numerator j k ▸ intCast_mem _ _
    refine (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 n.factorial_pos)).trans ?_
    nth_rw 1 [← Nat.abs_cast n !]
    rw [← abs_mul, numerator, ← Int.cast_abs, ← Int.cast_natCast (solutionBound ..)]
    exact Int.cast_le.2 (small j k)

/-- **A unipotent factor 1 + my makes g small.** It is integral, and commutes with the operators that are small in both
frames. -/
theorem exists_small_correction (hι : Fintype.card ι ≤ n) (hm : 0 < m) (near : Near n (weighted s) (weighted s') g) :
    ∃ y : Matrix ι ι ℚ, IsNilpotent y ∧ (∀ j k, y j k ∈ ints) ∧
      (∀ x, Small n x → Small n (g⁻¹.val * x * g.val) → Commute x y) ∧
      Small (correctionBound n m) ((1 + (m : ℚ) • y) * g.val) := by
  obtain ⟨Y, support, intertwines, small⟩ := near.forth.exists_small_difference hι hm
  refine ⟨-(toRat Y * ((n ! : ℚ) • g⁻¹.val)), nilpotent_of_decreasing s fun j l ne => ?_, fun j l => ?_,
    fun x hx hx' => .neg_right ?_, ?_⟩
  · -- Y goes down in length by more than g⁻¹ can go up.
    obtain ⟨k, -, ne⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 ne)
    exact (near.back.weight_le (right_ne_zero_of_mul (a := (n ! : ℚ)) (right_ne_zero_of_mul ne))).trans_lt
      (not_le.1 fun le => ne (by simp [support j k le]))
  · exact neg_mem (sum_mem fun k _ => mul_mem (intCast_mem _ _) (near.back.entry_mem k l))
  · have eq := intertwines _ _ hx hx' (by rw [mul_assoc, Units.mul_inv_cancel_left])
    simpa only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, Units.mul_inv, mul_one] using
      congrArg (· * g⁻¹.val) eq
  · simpa only [add_mul, one_mul, Matrix.smul_mul, neg_mul, Matrix.mul_smul, Units.inv_mul_cancel_right, smul_neg,
      smul_smul, sub_eq_add_neg] using small

end ShiftConjugacy.Arithmetic
