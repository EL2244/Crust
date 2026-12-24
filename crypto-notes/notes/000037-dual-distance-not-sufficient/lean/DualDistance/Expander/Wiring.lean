import DualDistance.Expander.Draw
import Shared.Algebra.Graphs.Multigraph

/-!
# What the drawn system inherits

The system of Lemma 6.3 expands because its excess is small. A function on the sites gives a function on the equations,
and each star lies around one hub. So the multipliers of the graph span few dimensions on a star, and many on any large
set of equations.
-/

noncomputable section
namespace DualDistance
open Finset

theorem dimOn_restrict {E E' F : Type} [Finite E] [DecidableEq E] [Field F] (B : LinearCode F E) (f : E' → E)
    (T : Finset E') : dimOn (B.restrict f) T = dimOn B (T.image f) := by
  have composed : (B.restrict f).restrict ((↑) : T → E') = B.restrict fun e : T => f e := (Submodule.map_comp ..).symm
  have range : Set.range (fun e : T => f e) = T.image f := by ext; simp
  have first := B.dim_restrict_add_dim_vanishingOn fun e : T => f e
  rw [range, ← composed, ← dimOn_add_dim_vanishingOn B (T.image f)] at first
  exact Nat.add_right_cancel first

namespace SiteGraph.Wiring
variable {Q k κ ℓ r : ℕ} {Γ : SiteGraph Q} {ε α : ℝ} (W : Γ.Wiring k κ ℓ ε)

theorem card_le_card_sites (T : Finset (Fin W.M)) : #T ≤ κ * ℓ * #(T.image W.site) :=
  card_le_mul_card_image T _ fun g _ =>
    (card_le_card (filter_subset_filter _ (subset_univ T))).trans (W.card_at_site_le g)

theorem M_le : W.M ≤ κ * ℓ * Γ.size := by
  simpa [size] using (W.card_le_card_sites univ).trans (Nat.mul_le_mul_left _ (card_le_univ _))

/-- Any `j` equations give the set of their variables an excess of `(k - 1) j`, so that set is large. -/
theorem expanding (hε : 0 ≤ ε) (hα : α * (1 + ε) ≤ k - 1) : W.Expanding (Γ.size / (k * Q)) α := by
  intro T small
  rw [Bipartite.neighbors_eq]
  set U := T.biUnion W.vars
  have card_U : #U ≤ #T * k := card_biUnion_le_card_mul T W.vars k fun e _ => (W.arity e).le
  have small_U : Q * #U ≤ Γ.size :=
    calc Q * #U ≤ #T * (k * Q) := by linear_combination Q * card_U
      _ ≤ Γ.size := by exact_mod_cast mul_le_of_le_div₀ (Nat.cast_nonneg _) (by positivity) small
  have le_excess : #T * k ≤ excess W.vars U + #T :=
    calc #T * k ≤ ∑ e ∈ T, (#(W.vars e ∩ U) - 1 + 1) := card_nsmul_le_sum T _ k fun e he => by
          rw [inter_eq_left.2 (subset_biUnion_of_mem W.vars he), W.arity e]
          omega
      _ ≤ excess W.vars U + #T := by
          rw [sum_add_distrib, ← card_eq_sum_ones]
          exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ T)) _
  replace le_excess := (Nat.cast_le (α := ℝ)).2 le_excess
  push_cast at le_excess
  refine le_of_mul_le_mul_left (a := 1 + ε) ?_ (by positivity)
  linear_combination le_excess + W.excess_le U small_U + mul_le_mul_of_nonneg_left hα (#T).cast_nonneg

variable {F : Type} [Field F] {𝓜 : LinearCode F Γ.Site} (h𝓜 : Γ.HasMultipliers r 𝓜)
include h𝓜

/-- A star lies around one hub. -/
theorem dimOn_star_le (x : Fin W.N) : dimOn (𝓜.restrict W.site) (W.star x) ≤ 256 * r ^ 2 := by
  have around : (W.star x).image W.site ⊆ Γ.sites (W.hub x) := image_subset_iff.2 fun e he =>
    mem_filter.2 ⟨mem_univ _, W.adjacent e x (System.mem_star_iff.1 he)⟩
  rw [dimOn_restrict]
  exact (dimOn_le_dimOn fun _ _ zero g hg => zero g (around hg)).trans (h𝓜.dimOn_le _)

/-- A constant fraction of any set of equations lie at distinct sites of one class, where the multipliers are free. -/
theorem card_le_dimOn (T : Finset (Fin W.M)) : #T ≤ κ * ℓ * (dimOn (𝓜.restrict W.site) T * Q ^ 4) := by
  obtain ⟨position, free⟩ := h𝓜.classes
  refine (W.card_le_card_sites T).trans (Nat.mul_le_mul_left _ ?_)
  rw [dimOn_restrict]
  simpa using card_le_mul_card_image_of_maps_to (s := T.image W.site) (fun g _ => mem_univ (position g)) _ fun X _ =>
    ((free X).subset (filter_subset_filter _ (subset_univ _))).card_le_dimOn (filter_subset _ _)

end SiteGraph.Wiring
end DualDistance
