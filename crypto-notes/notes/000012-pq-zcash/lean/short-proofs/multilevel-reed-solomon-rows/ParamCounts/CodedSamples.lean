import PolyMultipliers.MergingCoins
/-! Coded samples. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {B F V : Type} [Field B] [Field F] [Fintype F] [AddCommGroup V] [Module B V] {l τ : ℕ}

theorem coded {cells : V →+ (Fin (l + 2) → Bool) → F} (hc : Function.Injective cells)
    {x : Fin (τ + 3) → F} (hx : x.Injective) :
    KeepsRank B (fun (ξ : Fin (τ + 3) → Fin l → F) f j =>
      ∑ u, eqw (Fin.cons (x j) (Fin.cons (x j ^ 2 + x j) (ξ j))) u * cells f u) 1
      ((l / Fintype.card F) ^ τ) := by
  intro g₀ g hg
  let c : Bool → Bool → (Fin l → Bool) → F := fun a b u => cells (g 0 - g₀) (Fin.cons a (Fin.cons b u))
  let p : (Fin l → Bool) → F[X] := fun u => Cubic.toPoly
    ⟨c false false u - c true false u - c false true u + c true true u, c true true u - c true false u,
      c true false u + c false true u - 2 * c false false u, c false false u⟩
  obtain ⟨u, hu⟩ : ∃ u, p u ≠ 0 := by
    by_contra h
    push Not at h
    refine hg.ne_zero 0 (hc (funext fun w => ?_))
    obtain ⟨h1, h2, h3, h4⟩ := Cubic.ext_iff.1 ((Cubic.toPoly_eq_zero_iff _).1 (h (Fin.tail (Fin.tail w))))
    have : ∀ a b, c a b (Fin.tail (Fin.tail w)) = 0 := by
      change _ = (0 : F) at h1 h2 h3 h4
      dsimp only at h1 h2 h3 h4
      rintro (_ | _) (_ | _)
      exacts [h4, by linear_combination h4 + h2 - h1, by linear_combination h3 + h4 - h2 + h1,
        by linear_combination h3 + h4 + h1]
    simpa [c] using this (w 0) (Fin.tail w 0)
  obtain ⟨G, g1, g2⟩ := exists_subset_card_eq (s := {j | (p u).eval (x j) ≠ 0}) (n := τ) (by
    have : #{j | (p u).eval (x j) = 0} ≤ 3 :=
      (card_le_card_of_injOn x (t := (p u).roots.toFinset) (fun j h => by simpa [hu] using h)
        hx.injOn).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_cubic_le))
    have := card_filter_add_card_filter_not (s := univ) fun j => (p u).eval (x j) = 0
    rw [card_univ, Fintype.card_fin] at this
    simp only [ne_eq]
    omega)
  refine le_trans ?_ (le_of_eq_of_le (Pr_pi fun j (ξ : Fin l → F) =>
    ∑ u, eqw ξ u * (p u).eval (x j) = 0) ?_)
  · convert Pr_mono (α := Fin (τ + 3) → Fin l → F)
      (F := fun ξ => ∀ j, ∑ u, eqw (ξ j) u * (p u).eval (x j) = 0) ?_
    intro ξ e j
    have := sub_eq_zero.2 (congrFun (e 0) j)
    rw [← sum_sub_distrib, sum_cube, sum_cube] at this
    refine (sum_congr rfl fun u _ => ?_).trans this
    simp [p, c, Cubic.toPoly, eqw, Fin.prod_univ_succ]
    ring
  · rw [show ((l : ℝ) / Fintype.card F) ^ τ = ∏ _j ∈ G, ((l : ℝ) / Fintype.card F) by rw [prod_const, g2]]
    exact (prod_le_prod_of_subset_of_le_one₀ (subset_univ G) (fun _ _ => Pr_nonneg _)
      fun _ _ _ => Pr_le_one _).trans (prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun j hj =>
        eq_merge l _ fun h => (mem_filter.1 (g1 hj)).2 (congrFun h u))

end SeedParamCount
