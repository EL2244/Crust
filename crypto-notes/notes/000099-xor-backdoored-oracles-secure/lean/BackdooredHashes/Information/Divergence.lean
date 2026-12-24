import BackdooredHashes.Information.Extrinsic
import Shared.Probability.Divergence.ChainRule

/-!
# The divergence between two tables, seen through the erasures

During a round, the table `Y'` is reprogrammed on positions that the distinguisher has read, and the table `Ỹ` ignores
this (Definition 8.1). Here they are called `Y` and `Z`. Reprogramming a position raises their divergence by at most its
extrinsic information (`divergence_reveal`, which is Lemma 5.3 for one position). Fixing a position in both tables
lowers it by the divergence of that position's symbol, which bounds the difference of the biases (the bound on `V` in
Lemma 8.4).
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} {η : ℝ} {Y Z : Source I} {U : Finset I} {j : I}

/-! ## One symbol -/

theorem support_symbol_mono (η : ℝ) (h : Y.support ⊆ Z.support) (j : I) :
    (symbol η Y j).support ⊆ (symbol η Z j).support :=
  Law.support_bind_mono h fun _ _ => Subset.rfl

theorem support_restrict_mono (h : Y.support ⊆ Z.support) {w : Option Bit} (hw : w ∈ (symbol η Y j).support) :
    (restrict Y j w).support ⊆ (restrict Z j w).support := by
  obtain ⟨y, hy, hw⟩ := Law.mem_support_bind.1 hw
  obtain ⟨_ | _, -, rfl⟩ := Law.mem_support_map.1 hw
  · exact Law.support_cond_mono h (Law.pr_fiber_pos (· j) hy)
  · exact h

/-- Pinsker's inequality (4.1), for a bit that may be erased. -/
theorem sq_bias_sub_le_klDiv (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : Y.support ⊆ Z.support) (j : I) :
    ((1 - η) * (bias Y j - bias Z j)) ^ 2 ≤ 2 * klDiv (symbol η Y j) (symbol η Z j) := by
  have pinsker := sq_ex_sub_le_two_mul_klDiv (support_symbol_mono η h j) (φ := (·.elim 0 bitSign))
    (by rintro (_ | u) <;> simp)
  simpa only [ex_symbol _ j h0 h1, Option.elim, mul_zero, zero_add, mul_sub, bias] using pinsker

/-! ## All free positions -/

variable [Fintype I]

/-- The divergence `KL(ŷ_U ‖ ẑ_U)` between two tables that are seen through the erasure channel, in nats. -/
def divergence (η : ℝ) (Y Z : Source I) (U : Finset I) : ℝ :=
  (survivors η U).ex fun A => klDiv (Y.map A.restrict) (Z.map A.restrict)

theorem divergence_self (η : ℝ) (Y : Source I) (U : Finset I) : divergence η Y Y U = 0 := by simp [divergence]

theorem divergence_nonneg (η : ℝ) (h : Y.support ⊆ Z.support) (U : Finset I) : 0 ≤ divergence η Y Z U :=
  Law.ex_nonneg _ _ fun _ => klDiv_nonneg (Law.support_map_mono h _)

/-- The data processing inequality. -/
theorem divergence_mono (η : ℝ) (h : Y.support ⊆ Z.support) {U' : Finset I} (sub : U' ⊆ U) :
    divergence η Y Z U' ≤ divergence η Y Z U :=
  ex_survivors_mono η sub fun _ B sub =>
    klDiv_map_le (Law.support_map_mono h B.restrict) (restrict₂ (π := fun _ => Bit) sub)

variable [DecidableEq I]

/-- The chain rule, for a position that is fixed to the same symbol in both tables. -/
theorem divergence_chain (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : Y.support ⊆ Z.support) (hj : j ∈ U) :
    klDiv (symbol η Y j) (symbol η Z j) +
      ((symbol η Y j).ex fun w => divergence η (restrict Y j w) (restrict Z j w) (U.erase j)) ≤ divergence η Y Z U := by
  have first : klDiv (symbol η Y j) (symbol η Z j) ≤ (1 - η) * klDiv (Y.map (· j)) (Z.map (· j)) := by
    have coinFirst (X : Source I) :
        symbol η X j = (coin η).bind fun erased => (X.map (· j)).map fun u => if erased then none else some u :=
      Law.bind_comm X (coin η) _
    rw [coinFirst, coinFirst]
    refine (klDiv_bind_le_ex _ fun _ _ => Law.support_map_mono (Law.support_map_mono h _) _).trans_eq ?_
    simp [-Law.map_map, ex_coin h0 h1, klDiv_map_of_injective _ _ (Option.some_injective Bit)]
  have kept (A : Finset I) :
      klDiv (Y.map (· j)) (Z.map (· j)) + (Y.ex fun y =>
        klDiv ((restrict Y j (some (y j))).map A.restrict) ((restrict Z j (some (y j))).map A.restrict)) ≤
      klDiv (Y.map (insert j A).restrict) (Z.map (insert j A).restrict) :=
    (klDiv_map_pair h (· j) A.restrict).ge.trans <| klDiv_map_le (Law.support_map_mono h (insert j A).restrict)
      fun y => (y ⟨j, mem_insert_self j A⟩, restrict₂ (π := fun _ => Bit) (subset_insert j A) y)
  have rest := (survivors η (U.erase j)).ex_mono kept
  rw [Law.ex_add, Law.ex_const, Law.ex_comm] at rest
  simp only [ex_symbol Y j h0 h1, restrict_none, divergence]
  rw [ex_survivors h0 h1 hj]
  linarith [mul_le_mul_of_nonneg_left rest (sub_nonneg.2 h1)]

/-- Restricting `Y` to the value of one of its bits, and leaving `Z` alone, raises the divergence on average by at most
the bit's extrinsic information. -/
theorem divergence_reveal (η : ℝ) (h : Y.support ⊆ Z.support) (U : Finset I) (j : I) :
    (Y.ex fun y => divergence η (restrict Y j (some (y j))) Z (U.erase j)) ≤
      divergence η Y Z U + extrinsic η Y U j := by
  refine le_trans ?_ (add_le_add (divergence_mono η h (erase_subset j U)) le_rfl)
  simp only [divergence]
  rw [Law.ex_comm, extrinsic_eq, ← Law.ex_add]
  refine Law.ex_mono _ fun A =>
    (ex_klDiv_cond_eq_mutualInfo_add Y A.restrict (· j) (Law.support_map_mono h _)).trans_le ?_
  linarith [mutualInfo_le_leak Y A j,
    mul_le_of_le_one_left (Y.mutualInfo_nonneg A.restrict (· j)) Real.log_two_lt_one.le]

end BackdooredHashes
