import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Sanity.Decoding
/-!
# A short syndrome cannot be decoded at any cost

One matrix has at most `2 ^ r` syndromes, and for each of them an algorithm has only one answer to give.
-/
namespace ShannonKEM.KEM.Sanity

theorem success_le (p : SD) {outputs : Bits p.Instance → Bits (Fin p.n) → ℝ}
    (nonneg : ∀ x e, 0 ≤ outputs x e) (total : ∀ x, ∑ e, outputs x e = 1) :
    p.success outputs ≤ 2 ^ p.r / p.n.choose p.t := by
  rw [SD.success, card_errors, ← Law.ex_sum]
  refine div_le_div_of_nonneg_right (Law.ex_le_const _ fun H => ?_) (Nat.cast_nonneg _)
  let given (σ : Bits (Fin p.r)) : Bits p.Instance := (fun (i, j) => H i j) ⧺ σ
  calc _ ≤ ∑ e : Bits (Fin p.n), outputs (given fun i => H i ⬝ᵥ e) e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => nonneg _ _
    _ ≤ ∑ e, ∑ σ, outputs (given σ) e := Finset.sum_le_sum fun e _ =>
        Finset.single_le_sum (f := fun σ => outputs (given σ) e) (fun _ _ => nonneg _ _)
          (Finset.mem_univ _)
    _ = 2 ^ p.r := by rw [Finset.sum_comm]; simp [total]

theorem assumptions_can_hold : AssumptionsCanHold := by
  intro p short Ξ W maxDepth
  have small : (2 ^ p.r / p.n.choose p.t : ℝ) < 1 / 2 := by
    have short : (2 * 2 ^ p.r : ℝ) < p.n.choose p.t := by exact_mod_cast short
    rw [div_lt_iff₀ (lt_trans (by positivity) short)]
    linarith
  refine ⟨fun M _ => (success_le p (fun x e => ?_) fun x => ?_).trans_lt small,
    fun M _ _ _ => (success_le p (fun x e => ?_) fun x => ?_).trans_lt small⟩
  · split <;> norm_num
  · rw [Finset.sum_eq_single (M.eval x) (fun _ _ h => ite_eq_right h.symm) (by simp), ite_eq_left rfl]
  · exact Law.ex_nonneg _ _ fun _ => M.prob_nonneg _ x e
  · rw [← Law.ex_sum, Law.ex_congr _ fun _ => M.sum_prob _ x, Law.ex_const]

theorem square_root_bound_is_not_vacuous : SquareRootBoundIsNotVacuous := by
  have short : 2 * 2 ^ 153 < Nat.choose 200 50 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]; decide +kernel
  refine ⟨⟨100, 50, 1, 1, 52⟩, 2 ^ 74, 2 ^ 30, ⟨by decide, by decide, by decide⟩,
    ⟨(assumptions_can_hold ⟨200, 153, 50⟩ short 0 _ 0).1, by norm_num, by decide⟩, ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 * 50 by norm_num)
  simp only [Basic.Dimensions.Φ₀, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow]
  generalize Real.log (8 * 50) = log at this
  linarith

end ShannonKEM.KEM.Sanity
