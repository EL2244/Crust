import PolyhedronDiameter.PartitionFunction

/-!
# Two complexes with many faces have many in common (Lemma 6.2)

The paper uses the inequality of Harris and Kleitman. We take it in the form of the four functions theorem of Ahlswede and
Daykin, which speaks directly of weighted sums over families of sets.
-/

namespace PolyhedronDiameter
open Finset Real
open scoped FinsetFamily

variable {V : Type*} [DecidableEq V] {L R : Family V} {w : V → ℝ}

/-- The four functions theorem, for partition functions. The families on the right consist of the intersections and of the
unions of a member of `L` and a member of `R`. -/
theorem Z_mul_Z_le (L R : Family V) (hw : 0 ≤ w) : Z L w * Z R w ≤ Z (L ⊼ R) w * Z (L ⊻ R) w :=
  have nonneg : 0 ≤ fun T : Finset V => ∏ x ∈ T, w x := weight_nonneg hw
  _root_.four_functions_theorem _ _ _ _ nonneg nonneg nonneg nonneg
    (fun _ _ => (prod_union_inter.symm.trans (mul_comm _ _)).le) L R

/-- **Lemma 6.2.** At worst, the amounts by which two complexes fall short of the largest possible Φ add up. -/
theorem le_Φ_inter [Fintype V] (hL : IsComplex L) (hR : IsComplex R) (hw : 0 ≤ w) :
    Φ L w + Φ R w - ∑ x, w x ≤ Φ (L ∩ R) w := by
  have common : L ⊼ R ⊆ L ∩ R := infs_subset_iff.2 fun _ hS _ hT =>
    mem_inter.2 ⟨hL.subset_mem inter_subset_left hS, hR.subset_mem inter_subset_right hT⟩
  have pos := (hL.inter hR).Z_pos hw
  have := log_le_log (mul_pos (hL.Z_pos hw) (hR.Z_pos hw))
    ((Z_mul_Z_le L R hw).trans (mul_le_mul (Z_mono common hw) (Z_le_exp _ hw) (Z_nonneg _ hw) pos.le))
  rw [log_mul (hL.Z_pos hw).ne' (hR.Z_pos hw).ne', log_mul pos.ne' (exp_pos _).ne', log_exp] at this
  exact sub_le_iff_le_add.2 this

end PolyhedronDiameter
