import OneUnknown.Tests.Circuits

/-!
# The definitions can fail

A problem can be impossible or easy, and there is no reduction from the first kind to the second. In particular,
Theorems 3.4 and 6.2 become false if the errors of the source may be too wide. A reduction can also fail for lack of
steps.
-/

noncomputable section
namespace OneUnknown
open Matrix Complexity

variable {n m q : ℕ} [NeZero q]

/-- If the errors fill all of `ZMod q`, then no solver has any advantage on LWE. -/
theorem LWE_uniform_errors (last : ℤ) (D) : LWE n m q (interval q last) D = 0 := by
  have listed : Function.Bijective fun i : Fin q => ((last - i.val : ℤ) : ZMod q) :=
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun x => ⟨⟨(last - x : ZMod q).val, ZMod.val_lt _⟩, by simp⟩, by simp⟩
  have uniform : modulo q (interval q last) = unif (ZMod q) := law_bijective listed
  rw [LWE_eq, uniform, ← unif_fun, decision, funext samples_unif, Law.bind_const, versusUniform, distinguish, sub_self,
    abs_zero]

/-- If nothing is rounded off, then the labels are a combination of the columns, and elimination notices. -/
theorem LWR_unrounded (two : 2 ≤ q) :
    LWR n (0 + (n + 1)) q q 0 (fun x => .pure (eliminate (widen x.1 0 x.2)).succeeded) =
      spanProbability q (n + 1) 0 := by
  have : Fact (1 < q) := ⟨two⟩
  have unrounded (x : ZMod q) : roundTo q 0 x = x := by
    rw [roundTo, add_zero, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (NeZero.ne q)), Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have singular (A : Matrix (Fin (0 + (n + 1))) (Fin n) (ZMod q)) (s) :
      (eliminate (widen A 0 (roundTo q 0 ∘ (A *ᵥ s)))).succeeded = false := by
    rw [show roundTo q 0 ∘ (A *ᵥ s) = A *ᵥ s from funext fun _ => unrounded _]
    refine Bool.eq_false_iff.2 fun ok => ?_
    have solved := congrFun (eliminate_solves ok (Fin.snoc s (-1))) (Fin.last n)
    rw [widen_mulVec] at solved
    simp [show (0 : Fin (0 + (n + 1)) → ZMod q) ∘ (eliminate (widen A 0 (A *ᵥ s))).rows = 0 from rfl] at solved
  rw [LWR_eq (one_mul q).symm, decision, versusUniform, distinguish_eq, ← pr_eliminate, Law.pr_eq, ← ex_widen 0,
    ex_unif_pair]
  simp [rounded, samples, roundLabels, accepts, singular, Law.mass_pure]
  exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => by positivity

/-- Theorem 3.4 with `q = p = 2` asks for errors on one value. With errors on two values it fails, whatever the
budget. -/
theorem wider_errors_fail (budget : Budget) :
    ¬ Reduces (LWE 2 4 2 (interval 2 0)) (LWR (2 + 1) 4 2 2 0) budget fun ε => ε + ν 2 ^ 2 := by
  rintro ⟨W, -, advantage⟩
  have small := (LWR_unrounded (n := 3) le_rfl).ge.trans (advantage _ 0 fun i => (LWE_uniform_errors 0 _).le)
  have half : ν 2 = 2⁻¹ := ν_prime_power Nat.prime_two one_pos rfl
  norm_num [spanProbability, half, Finset.prod_range_succ] at small

/-- Theorem 6.2(b) with `q = p = 3` allows no errors. With errors in `[-1, 1]` it fails, whatever the budget. -/
theorem finer_rounding_fails (budget : Budget) :
    Narrow 1 (interval 3 1) ∧ MedianZero (interval 3 1) ∧
    ¬ Reduces (LWE 9 10 3 (interval 3 1)) (LWR 9 10 3 3 0) budget
      fun ε => (√(8 * 3 ^ 3 * (ε + 2 * ν 3 ^ (9 - 1))) + ν 3 ^ 9) / (1 - ν 3) := by
  refine ⟨fun e mem => ?_, ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Law.mem_support_map.1 mem
    exact abs_le.2 (by omega)
  · simp [MedianZero, interval, Law.pr_eq, ex_unif, Fin.sum_univ_three, -Finset.sum_boole]
    norm_num
  rintro ⟨W, -, advantage⟩
  have small := (LWR_unrounded (n := 9) (by norm_num)).ge.trans (advantage _ 0 fun i => (LWE_uniform_errors 1 _).le)
  have third : ν 3 = 3⁻¹ := by simpa using ν_prime_power Nat.prime_three one_pos rfl
  have root : √(8 * 3 ^ 3 * (0 + 2 * 3⁻¹ ^ (9 - 1))) ≤ 0.3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [third, le_div_iff₀ (by norm_num)] at small
  norm_num [spanProbability, third, Finset.prod_range_succ] at small root
  linarith

/-- Two fair bits that are always different, or always equal. -/
def twoBits (different : Bool) : Law (Bool × Bool) := (unif Bool).map fun b => (b, b ^^ different)

/-- Comparing two bits reduces to reading one bit in one step, and not in fewer. -/
theorem steps_count (steps : ℕ) :
    Reduces (distinguish (twoBits true) (twoBits false)) (distinguish (.pure true) (.pure false))
      { modulus := 2, steps } id ↔ 1 ≤ steps := by
  refine ⟨fun reduction => Nat.pos_of_ne_zero ?_, fun le => ⟨fun _ D x => (Law.pure (xor x.1 x.2)).bind D,
    fun _ => ((Program.operation (.logic xor)).andThen .call).mono le_rfl le,
    fun D ε h => by simpa [distinguish, twoBits] using h 0⟩⟩
  rintro rfl
  have blind := (reductions_preserve_hardness _ _ 0 0).1 _ _ _ _ reduction ?_ (fun b => if b then 1 else 0)
    ⟨0, le_rfl, _, .start, fun _ => .inl ⟨(), rfl⟩⟩
  · norm_num [Law.pr_eq] at blind
  rintro D ⟨_, none, _, gates, wire⟩
  obtain rfl := Nat.le_zero.1 none
  cases gates
  obtain ⟨_ | _, input⟩ | ⟨_, constant⟩ := wire ()
  all_goals
    obtain rfl : _ = D := by assumption
    simp [twoBits, Law.pr_eq, ex_unif_bool, bit, add_comm]

/-- Different data look different to a circuit. -/
theorem Data.faithful {α : Type} [data : Data α] : @Faithful α Data.bits := by
  induction data with
  | bit => exact (inferInstance : Faithful Bool)
  | residue r => exact (inferInstance : Faithful (ZMod r))
  | @pair α β a b first second => exact @instFaithfulProd α β a.bits b.bits first second
  | @array ι α _ a entries => exact @instFaithfulForall ι _ (fun _ => α) (fun _ => a.bits) fun _ => entries

end OneUnknown
