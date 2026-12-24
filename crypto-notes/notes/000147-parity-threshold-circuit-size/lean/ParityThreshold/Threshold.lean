import ParityThreshold.Statements
import Shared.Complexity.Boolean.GateSets
import Shared.Probability.Fourier.Degree

/-! # First facts about weighted sums, threshold functions and subcubes -/

namespace ParityThreshold

open Finset Function Complexity Cube

variable {ι : Type} {a b x : ι → Bool} {S T : Finset ι}

theorem weights_are_arbitrary : WeightsAreArbitrary := fun _ =>
  GateSet.threshold_iff_real.trans <| exists₂_congr fun _ _ => forall_congr' fun _ => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, weightedSum]

/-! ## Subcubes -/

theorem self_mem_subcube : a ∈ subcube a S := fun _ _ => rfl

theorem subcube_subset (hb : b ∈ subcube a S) (hT : T ⊆ S) : subcube b T ⊆ subcube a S :=
  fun _ hx i hi => (hx i fun h => hi (hT h)).trans (hb i hi)

theorem flipAt_mem_subcube [DecidableEq ι] {i : ι} (hi : i ∈ S) (hx : x ∈ subcube a S) : flipAt i x ∈ subcube a S :=
  fun j hj => (flipAt_of_ne (fun e : j = i => hj (e ▸ hi)) x).trans (hx j hj)

/-! ## Weighted sums -/

variable [Fintype ι] (w : ι → ℝ)

theorem weightedSum_one (x : ι → Bool) : weightedSum (fun _ => 1) x = #{i | x i} := sum_boole _ _

theorem degreeLE_weightedSum : DegreeLE (weightedSum w) 1 :=
  DegreeLE.sum fun i _ => degreeLE_apply (fun b : Bool => if b then w i else 0) i

/-- Within a subcube, only the free bits change a weighted sum. -/
theorem weightedSum_sub (hx : x ∈ subcube a S) :
    weightedSum w x - weightedSum w a = ∑ i ∈ S, ((if x i then w i else 0) - if a i then w i else 0) := by
  rw [weightedSum, weightedSum, ← sum_sub_distrib]
  exact (sum_subset (subset_univ S) fun i _ hi => by rw [hx i hi, sub_self]).symm

theorem abs_weightedSum_sub_le (hx : x ∈ subcube a S) : |weightedSum w x - weightedSum w a| ≤ ∑ i ∈ S, |w i| := by
  rw [weightedSum_sub w hx]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by split_ifs <;> simp)

theorem weightedSum_flipAt [DecidableEq ι] (i : ι) (x : ι → Bool) :
    weightedSum w (flipAt i x) - weightedSum w x = if x i then -w i else w i := by
  rw [weightedSum_sub w (flipAt_mem_subcube (mem_singleton_self i) self_mem_subcube), sum_singleton,
    show flipAt i x i = !x i from flipAt_self i x]
  cases x i <;> simp

theorem abs_weightedSum_flipAt [DecidableEq ι] (i : ι) (x : ι → Bool) :
    |weightedSum w (flipAt i x) - weightedSum w x| = |w i| := by
  rw [weightedSum_flipAt, abs_ite, abs_neg, ite_self]

/-! ## Threshold functions -/

variable [DecidableEq ι] {f : (ι → Bool) → Bool}

omit [Fintype ι] in
theorem updateFinset_mem_subcube (y : S → Bool) : updateFinset a S y ∈ subcube a S := fun _ hi => dite_eq_right hi

/-- On a subcube, a threshold function is a threshold function of the free bits. -/
theorem IsThreshold.restrict (hf : IsThreshold f) (a : ι → Bool) (S : Finset ι) :
    IsThreshold fun y => f (updateFinset a S y) := by
  obtain ⟨w, c, hf⟩ := hf
  refine ⟨fun i => w i, c - weightedSum w a + ∑ i ∈ S, if a i then w i else 0, fun y => ?_⟩
  have free : weightedSum (fun i : S => w i) y = ∑ i ∈ S, if updateFinset a S y i then w i else 0 := by
    rw [← sum_coe_sort S]
    exact sum_congr rfl fun i _ => by rw [updateFinset, dite_eq_left i.2]
  have change := weightedSum_sub w (updateFinset_mem_subcube (a := a) y)
  rw [sum_sub_distrib] at change
  rw [hf]
  constructor <;> intro <;> linarith

end ParityThreshold
