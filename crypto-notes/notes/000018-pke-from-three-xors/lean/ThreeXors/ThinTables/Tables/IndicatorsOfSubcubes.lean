import ThreeXors.ThinTables.Tables.CriterionForBlindness
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Prob.Plant

/-! There are 2^|L| points that vanish outside a set of coordinates L, and the indicators of agreeing with them on L
sum to 1 (`sum_agreeOn`). Each such indicator is blind to every window disjoint from L. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Pke.Keys Finset

theorem agreeOn_eq_one {X : Type} {L : Finset X} {x y : X → F2} : agreeOn L y x = 1 ↔ ∀ c ∈ L, x c = y c := by
  simp [agreeOn]

variable {X : Type} [Fintype X] [DecidableEq X] {W L : Finset X} {x y : X → F2}

theorem mem_cubeOn {b : X → F2} : b ∈ cubeOn L ↔ ∀ c ∉ L, b c = 0 := mem_filter_univ b

omit [Fintype X] [DecidableEq X] in
/-- An indicator that reads only the coordinates in L is blind to every window disjoint from L. -/
theorem agreeOn_mem_Bl (hL : Disjoint L W) (b : X → F2) : agreeOn L b ∈ Bl W :=
  mem_Bl_of_one fun _ _ e h => agreeOn_eq_one.2 fun c hc =>
    (e c (disjoint_left.1 hL hc)).symm.trans (agreeOn_eq_one.1 h c hc)

omit [Fintype X] in
/-- Within the `L`-subcube containing `x`, a point is determined by its values on `L`. -/
theorem Agree.eq_piecewise {b : X → F2} (e : Agree L x y) (h : ∀ c ∈ L, y c = b c) : y = L.piecewise b x :=
  funext fun c => by
    by_cases hc : c ∈ L
    · rw [L.piecewise_eq_of_mem _ _ hc, h c hc]
    · rw [L.piecewise_eq_of_notMem _ _ hc, e c hc]

/-- Each point agrees with exactly one assignment to L, so the indicators add up to 1. -/
theorem sum_agreeOn (L : Finset X) : ∑ b ∈ cubeOn L, agreeOn L b = 1 := funext fun x => by
  rw [Finset.sum_apply, sum_eq_single_of_mem (L.piecewise x 0)]
  · exact agreeOn_eq_one.2 fun c hc => (L.piecewise_eq_of_mem _ _ hc).symm
  · exact mem_cubeOn.2 fun c hc => L.piecewise_eq_of_notMem _ _ hc
  · refine fun b hb hne => F2.ne_one_iff.1 fun h => hne ?_
    exact Agree.eq_piecewise (fun c hc => (mem_cubeOn.1 hb c hc).symm) fun c hc => (agreeOn_eq_one.1 h c hc).symm

/-- There are 2^|L| assignments to the coordinates in L. -/
theorem card_cubeOn (L : Finset X) : #(cubeOn L) = 2 ^ #L := by
  have : cubeOn L = Fintype.piFinset fun c => if c ∈ L then univ else {0} := by
    ext b
    simp only [mem_cubeOn, Fintype.mem_piFinset]
    exact forall_congr' fun c => by by_cases hc : c ∈ L <;> simp [hc]
  simp [this, apply_ite card]

end Pke.BiasedNoise
