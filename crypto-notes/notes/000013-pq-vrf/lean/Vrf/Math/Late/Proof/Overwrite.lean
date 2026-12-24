import Vrf.Math.Late.Statement
/-! # New values at marked points -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
variable {Z I : Type} [Fintype Z] {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem redraw (S : Z → Prop) : ((pi ν).bind fun g => pi fun z => if S z then ν z else .pure (g z)) = pi ν := by
  rw [← pi_bind ν fun z v => if S z then ν z else .pure v]
  congr 1; funext z
  split_ifs <;> simp
theorem map_patch (S : Z → Prop) (g : Table V) :
    (pi ν).map (patch S · g) = pi fun z => if S z then ν z else .pure (g z) := by
  refine (pi_map ν fun z v => if S z then v else g z).symm.trans ?_
  congr 1; funext z
  split_ifs
  · exact PMF.map_id _
  · exact PMF.map_const _ _
/-- A patch from a second table of the same law keeps the law. -/
theorem mean_patch (S : Z → Prop) (F : Table V → ℝ≥0∞) :
    mean (pi ν) (fun g => mean (pi ν) fun B => F (patch S B g)) = mean (pi ν) F := by
  conv_rhs => rw [← redraw ν S, mean_bind]
  simp only [← map_patch, mean_map]

/-- The point is one of the places. -/
def Placed (pos : I → Z) (z : Z) : Prop := ∃ i, pos i = z
theorem place [Fintype I] {pos : I → Z} (inj : Injective pos) (g : Table V) :
    ((pi fun i => ν (pos i)).map fun y z => if e : ∃ i, pos i = z then e.choose_spec ▸ y e.choose else g z) =
      pi fun z => if Placed pos z then ν z else .pure (g z) := by
  have at_pos (y : (i : I) → V (pos i)) (i) (e : ∃ j, pos j = pos i) : (e.choose_spec ▸ y e.choose : V (pos i)) = y i := by
    have key : ∀ j (h : pos j = pos i), (h ▸ y j : V (pos i)) = y i := fun j h => by obtain rfl := inj h; rfl
    exact key _ _
  ext t
  rw [PMF.map_apply, pi_apply]
  by_cases off : ∀ z, (¬ ∃ i, pos i = z) → t z = g z
  · rw [tsum_eq_single (fun i => t (pos i)) fun y hy => ?_, if_pos, pi_apply]
    · symm
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image pos)) fun z _ hz => ?_,
        Finset.prod_image fun i _ j _ e => inj e]
      · exact Finset.prod_congr rfl fun i _ => by rw [if_pos ⟨i, rfl⟩]
      · have : ¬ ∃ i, pos i = z := by simpa using hz
        rw [if_neg (show ¬ Placed pos z from this), off z this, PMF.pure_apply_self]
    · funext z
      split_ifs with e
      · obtain ⟨i, rfl⟩ := e; exact (at_pos (fun i => t (pos i)) i _).symm
      · exact off z e
    · refine if_neg fun e => hy (funext fun i => ?_)
      rw [e]; simp only [dif_pos (⟨i, rfl⟩ : ∃ j, pos j = pos i), at_pos]
  · push Not at off
    obtain ⟨z, hz, ne⟩ := off
    have hz' : ¬ ∃ i, pos i = z := by simpa using hz
    rw [Finset.prod_eq_zero (Finset.mem_univ z) (by rw [if_neg (show ¬ Placed pos z from hz'), PMF.pure_apply_of_ne _ _ ne])]
    exact ENNReal.tsum_eq_zero.2 fun y => if_neg fun e => ne (by rw [e]; exact dif_neg hz')

theorem Proof.overwrite : Overwrite := by
  intro Z I _ _ V ν S pos inj mark apart
  simp only [place ν (inj _)]
  ext t
  conv_rhs => rw [← redraw ν (Placed (pos t))]
  simp only [PMF.bind_apply]
  refine tsum_congr fun g => congrArg _ ?_
  by_cases e : ∀ z, ¬ S z → g z = t z
  · rw [apart g t e]
  · push Not at e
    obtain ⟨z, hz, ne⟩ := e
    have zero (g' : Table V) : (pi fun z => if Placed (pos g') z then ν z else .pure (g z)) t = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ z) (by
        simp only []
        rw [if_neg fun ⟨i, e⟩ => hz (e ▸ mark g' i), PMF.pure_apply_of_ne _ _ ne.symm])
    rw [zero, zero]
end Vrf.Late
