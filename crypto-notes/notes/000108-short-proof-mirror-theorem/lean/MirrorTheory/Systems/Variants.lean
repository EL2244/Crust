import MirrorTheory.Systems.GluingHelps
/-!
# Small intersections and several permutations

Corollary 5.6 takes a constant for the parameters `w`, and Corollary 6.1 takes one class for each permutation.
-/
open Finset
open Fintype (card)

namespace MirrorTheory

theorem small_intersections : SmallIntersections := by
  intro G _ _ _ p e S P w acyclic hS hP hw overlaps differences small
  obtain ⟨k, X, h, rfl⟩ := hP.exists_describes
  have mem {j : Fin k} (hj : 2 ≤ #(X.points j)) : X.points j ∈ S.nontrivialComponents :=
    mem_filter.2 ⟨h.mem_components.2 ⟨j, rfl⟩, hj⟩
  let T : Throws G (Fin p) (Fin k) Unit :=
    { toGlued := X, cls := fun _ => (), F := ∅, w := fun _ => w, w₀ := w
      nonDegenerate := fun a b part _ => h.nonDegenerate hS a b part
      two_le_w := fun _ _ => hw, w_mono := monotone_const, w_le := fun _ => le_rfl
      -- Translate both sets so that the second is back in its place.
      intersection := fun i j ne hi hj g g' => by
        refine (overlaps _ (mem hi) _ (mem hj) (h.points_injective.ne ne) (g'⁻¹ * g)).trans' (Nat.cast_le.2 ?_)
        refine card_le_card_of_injOn (fun x => g'⁻¹ * x.1) (fun x hx => ?_) fun x _ y _ e => Prod.ext (mul_left_cancel e) rfl
        obtain ⟨a, ha, ea⟩ := mem_image.1 (mem_inter.1 hx).1
        obtain ⟨b, hb, eb⟩ := mem_image.1 (mem_inter.1 hx).2
        exact mem_inter.2 ⟨mem_smul_finset.2 ⟨_, mem_image_of_mem _ ha, by simp [← ea, mul_assoc]⟩,
          mem_image.2 ⟨b, hb, by simp [← eb]⟩⟩
      -- Each translation that covers `x` and `y` comes from a representation of their difference.
      codegree := fun i hi x y ne => by
        refine (differences _ (mem hi) (x.1⁻¹ * y.1) fun e => ne (Prod.ext (inv_mul_eq_one.1 e) rfl)).trans' (Nat.cast_le.2 ?_)
        refine card_le_card_of_surjOn (fun a => x.1 * (X.offset a.1)⁻¹) fun g hg => ?_
        obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_filter.1 hg).2.1
        obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_filter.1 hg).2.2
        exact ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, by simp [mul_assoc]⟩, mul_inv_cancel_right _ _⟩ }
  have small : T.s ≤ 1 / 8 := by
    rw [h.sum_nontrivialComponents, mul_sum] at small
    rw [Throws.s, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), one_div_mul_eq_div]
    simpa [T] using small
  exact h.le_card_solutions
    (((T.loose_le_lowerBound small).trans (T.lowerBound_le_pr small)).trans (Law.pr_mono _ fun _ valid => valid.injective))

theorem several_permutations : SeveralPermutations := by
  intro G _ _ p e r cls S acyclic hS N pairs s m m' small
  obtain ⟨k, X, h⟩ := S.exists_describes acyclic
  have no_pairs {A : Finset (Fin p)} (hA : ¬2 ≤ #A) : pairs A = 0 := by
    obtain size | size : #A = 0 ∨ #A = 1 := by omega
    all_goals simp [pairs, size]
  have hs : s = _ / N := congrArg (· / N) (h.sum_nontrivialComponents _)
  have hm : m = (∑ j, pairs (X.points j)) / N :=
    congrArg (· / N) ((h.sum_nontrivialComponents _).trans (sum_filter_of_ne fun _ _ => not_imp_comm.1 no_pairs))
  have hm' : m' = (∑ j, ∑ c, pairs {a ∈ X.points j | cls a = c}) / N :=
    congrArg (· / N) ((h.sum_nontrivialComponents _).trans (sum_filter_of_ne fun _ _ => not_imp_comm.1 fun hA =>
      sum_eq_zero fun _ _ => no_pairs fun le => hA (le.trans (card_filter_le _ _))))
  have bound := X.several_classes cls (fun a b part same offset => by_contra fun ne => hS a b ne same (h.identifies part offset))
    hs hm hm' small
  simpa only [Fintype.card_fin] using h.le_card_solutions (Q := fun P => ∀ a b, a ≠ b → cls a = cls b → P a ≠ P b)
    (bound.trans (Law.pr_mono _ fun _ distinct a b ne same collide => ne (distinct a b same collide)))

end MirrorTheory
