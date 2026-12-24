import QuantumEvenMansour.Independent.Frame
import QuantumEvenMansour.Independent.Sweep
import QuantumEvenMansour.Majority.Average

/-! # One round with a fresh key

A round is given by two maps from the labels, `inp` to its inputs and `out` to its outputs. A fresh key puts any given
point on the paths `U` with probability |U| / N. That is the cost of the queried round, and a Laplacian costs as much for
each entry of the table (Lemma 9.1). -/

noncomputable section
namespace QuantumEvenMansour.Independent
open Equiv Finset Majority
open Fintype (card)
open scoped BigOperators
variable {X : Type} [Fintype X] [DecidableEq X] {e : Table X × Bool → Perm X → ℝ}

/-- The Laplacian of a function of one round, along the paths `U`. -/
def roundLaplacian (U : Finset X) (f : Perm X → ℝ) (inp out : Perm X) : ℝ :=
  f (out * inp⁻¹) - 𝔼 α ∈ permsOfFinset U, f (out * α * inp⁻¹)

theorem IsFrame.expect_sq_le (frame : IsFrame e) (g : Table X × Bool → ℝ) (inp : Perm X) :
    𝔼 out : Perm X, (∑ I, g I * e I (out * inp⁻¹)) ^ 2 ≤ ∑ I, g I ^ 2 :=
  (expect_comp (Equiv.mulRight inp⁻¹) fun P => (∑ I, g I * e I P) ^ 2).trans_le (frame.tight.expect_sq_le g)

/-- A Laplacian keeps only the tables that have recorded one of its points. -/
theorem IsFrame.expect_roundLaplacian_sq_le (frame : IsFrame e) (U : Finset X) (g : Table X × Bool → ℝ) (inp : Perm X) :
    𝔼 out : Perm X, (∑ I, g I * roundLaplacian U (e I) inp out) ^ 2 ≤
      ∑ I : Table X × Bool, (if ∃ a ∈ I.1, inp.symm a.1 ∈ U then g I else 0) ^ 2 := by
  have drop (I : Table X × Bool) (out : Perm X) : g I * roundLaplacian U (e I) inp out =
      (if ∃ a ∈ I.1, inp.symm a.1 ∈ U then g I else 0) * roundLaplacian U (e I) inp out := by
    split_ifs with recorded
    · rfl
    have fixed (α) (hα : α ∈ permsOfFinset U) : e I (out * α * inp⁻¹) = e I (out * inp⁻¹) := by
      rw [← frame.relabel I (out * inp⁻¹) (inp * α * inp⁻¹) fun a ha => ?_]
      · simp only [mul_assoc, inv_mul_cancel_left]
      · show inp (α (inp.symm a.1)) = a.1
        rw [mem_permsOfFinset.1 hα _ fun h => recorded ⟨a, ha, h⟩, Equiv.apply_symm_apply]
    rw [roundLaplacian, expect_congr rfl fixed, expect_permsOfFinset_const, sub_self, mul_zero, mul_zero]
  have action : IsAction fun α out : Perm X => out * α := ⟨mul_one, fun _ _ _ => mul_assoc _ _ _⟩
  refine le_of_eq_of_le (expect_congr rfl fun out _ => ?_)
    ((action.expect_deviation_sq_le U _).trans (frame.expect_sq_le _ inp))
  rw [sum_congr rfl fun I _ => drop I out]
  simp only [roundLaplacian, average_apply, mul_sub, sum_sub_distrib, expect_sum_comm, ← mul_expect]

variable [AddCommGroup X]

theorem expect_key_hits (U : Finset X) (σ : Perm X) (u : X) :
    𝔼 κ : X, (if (Equiv.addRight κ * σ).symm u ∈ U then (1 : ℝ) else 0) = #U / card X := by
  refine (expect_comp (⟨fun κ => σ.symm (u + -κ), fun a => u + -σ a, fun κ => by simp, fun a => by simp⟩ : X ≃ X)
    fun a => if a ∈ U then (1 : ℝ) else 0).trans ?_
  rw [← pr_eq_expect, pr_unif_mem]

theorem IsFrame.roundBound_plain (frame : IsFrame e) : RoundBound (fun I inp out => e I (out * inp⁻¹)) fun _ => 1 :=
  fun _ g => expect_le univ_nonempty fun _ _ => by simpa only [one_mul] using frame.expect_sq_le g _

/-- **Lemma 9.1.** -/
theorem IsFrame.roundBound_laplacian (frame : IsFrame e) (U : Finset X) :
    RoundBound (fun I => roundLaplacian U (e I)) fun I => #U / card X * #I.1 := fun σ g => by
  refine (expect_le_expect fun κ _ => frame.expect_roundLaplacian_sq_le U g _).trans ?_
  rw [expect_sum_comm]
  refine sum_le_sum fun I _ => ?_
  calc _ ≤ 𝔼 κ : X, (∑ a ∈ I.1, if (Equiv.addRight κ * σ).symm a.1 ∈ U then (1 : ℝ) else 0) * g I ^ 2 :=
        expect_le_expect fun κ _ => by
          rw [sum_boole]
          split_ifs with recorded
          · exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast card_pos.2 (filter_nonempty_iff.2 recorded))
          · rw [zero_pow two_ne_zero]
            positivity
    _ = _ := by
        simp only [← expect_mul, expect_sum_comm, expect_key_hits, sum_const, nsmul_eq_mul]
        ring

/-- The indicator that the point `x` of a round lies on the paths `U`. -/
def hits (U : Finset X) (x : Bool × X) (inp out : Perm X) : ℝ := if (if x.1 then out else inp).symm x.2 ∈ U then 1 else 0

theorem IsFrame.roundBound_queried (frame : IsFrame e) (U : Finset X) (x : Bool × X) :
    RoundBound (fun I inp out => hits U x inp out * e I (out * inp⁻¹)) fun _ => #U / card X := fun σ g => by
  -- Draw the permutation first and the key last.
  have byPermutation (inp : Perm X) : 𝔼 out : Perm X, (∑ I, g I * (hits U x inp out * e I (out * inp⁻¹))) ^ 2 =
      𝔼 P : Perm X, (if inp.symm (if x.1 then P.symm x.2 else x.2) ∈ U then 1 else 0) * (∑ I, g I * e I P) ^ 2 := by
    refine (expect_comp (Equiv.mulRight inp) _).symm.trans (expect_congr rfl fun P _ => ?_)
    have input : (if x.1 then P * inp else inp).symm x.2 = inp.symm (if x.1 then P.symm x.2 else x.2) := by
      cases x.1 <;> rfl
    show (∑ I, g I * (hits U x inp (P * inp) * e I (P * inp * inp⁻¹))) ^ 2 = _
    rw [mul_inv_cancel_right, hits, input]
    by_cases on : inp.symm (if x.1 then P.symm x.2 else x.2) ∈ U
    · simp only [ite_eq_left on, one_mul]
    · simp only [ite_eq_right on, zero_mul, mul_zero, sum_const_zero, zero_pow two_ne_zero]
  simp only [byPermutation]
  rw [expect_comm, ← mul_sum]
  simp only [← expect_mul, expect_key_hits]
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (frame.tight.expect_sq_le g) (by positivity)

end QuantumEvenMansour.Independent
