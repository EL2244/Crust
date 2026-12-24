import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Logb
import ThreeQueryLCC.AnyField.RandomColors
import ThreeQueryLCC.AnyField.RainbowWalks

/-!
# Rainbow cycles (Lemma 11.3)

A properly colored graph with `n` vertices and more than `O(n log n log log n)` edges has a cycle whose edges have
distinct colors. This is a theorem of Alon, Bucić, Sauermann, Zakharov and Zamir, with the paper's short proof.

We pass to an expanding subgraph. There a random half of the colors reaches most of the vertices from a fixed vertex,
and so does the other half. Two of these walks must meet.
-/

noncomputable section

namespace ThreeQueryLCC.AnyField

open Finset Real

variable {E K V : Type} [Fintype E] [DecidableEq E] {G : Multigraph V E} {color : E → K} {H : Finset E} {W : Finset V}
  {κ : ℝ}

/-- At least `κ |U| ln (|W| / |U|)` edges of `H` leave each subset `U` of `W`. -/
def Expands (G : Multigraph V E) (H : Finset E) (W : Finset V) (κ : ℝ) : Prop :=
  ∀ U ⊆ W, κ * #U * (log #W - log #U) ≤ #(H ∩ G.cut U)

variable [DecidableEq V]

/-- A minimal set `W` that spans more than `κ |W| ln |W|` edges is expanding. -/
theorem exists_expander (hκ : 0 ≤ κ) (dense : κ * #W * log #W < #(H ∩ G.edgesWithin W)) :
    ∃ W, (H ∩ G.edgesWithin W).Nonempty ∧ Expands G (H ∩ G.edgesWithin W) W κ := by
  induction W using Finset.strongInduction with | _ W ih
  by_cases! smaller : ∃ U ⊂ W, κ * #U * log #U < #(H ∩ G.edgesWithin U)
  · obtain ⟨U, hU, dense⟩ := smaller
    exact ih U hU dense
  have : 0 ≤ κ * #W * log #W := mul_nonneg (by positivity) (log_natCast_nonneg _)
  refine ⟨W, card_pos.1 (mod_cast this.trans_lt dense), fun U hU => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | nonempty
  · simp
  rcases eq_or_ne U W with rfl | ne
  · simp
  have cover : (#(H ∩ G.edgesWithin W) : ℝ) ≤
      #(H ∩ G.edgesWithin U) + #(H ∩ G.edgesWithin (W \ U)) + #(H ∩ G.edgesWithin W ∩ G.cut U) := by
    norm_cast
    grw [← card_union_le, ← card_union_le]
    exact card_le_card fun e => by grind [Multigraph.mem_edgesWithin, Multigraph.mem_cut]
  have rest := (smaller _ (sdiff_ssubset hU nonempty)).trans
    (mul_le_mul_of_nonneg_left (log_natCast_le_log_natCast (card_le_card sdiff_subset)) (by positivity))
  rw [card_sdiff_of_subset hU, Nat.cast_sub (card_le_card hU)] at rest
  linarith [smaller U (Finset.ssubset_iff_subset_ne.2 ⟨hU, ne⟩)]

variable [Fintype V] [DecidableEq K]

/-- The influence of a color on `ln |U(S)|` is at least its number of edges that leave `U(S)`, divided by `2 |U(S)|`. -/
theorem le_influence (proper : IsProper G color) (o : V) (S : Finset K) (c : K) :
    #{e ∈ H ∩ G.cut (reached G color H o S) | color e = c} / (2 * #(reached G color H o S)) ≤
      log #(reached G color H o (insert c S)) - log #(reached G color H o (S.erase c)) := by
  obtain ⟨few, gain⟩ := card_leaving_le (H := H) (o := o) (S := S) (c := c) proper
    (B := {e ∈ H ∩ G.cut (reached G color H o S) | color e = c}) fun e he => by
      simp only [mem_filter, mem_inter, G.mem_cut] at he
      refine ⟨he.1.1, he.2, ?_⟩
      by_cases tail : G.tail e ∈ reached G color H o S
      · exact ⟨_, tail, _, he.1.2.1 tail, rfl⟩
      · exact ⟨G.head e, by tauto, _, tail, G.ends_eq_iff.2 (.inr ⟨rfl, rfl⟩)⟩
  have less : reached G color H o (S.erase c) ⊆ _ := reached_mono (erase_subset c S)
  have grow := Nat.add_le_add_right gain #(reached G color H o (S.erase c))
  rw [card_sdiff_add_card_eq_card (less.trans (reached_mono (subset_insert c S)))] at grow
  have key {k a u b : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (hku : k ≤ u) (hau : a ≤ u) (hb : k + a ≤ b) :
      k / (2 * u) ≤ log b - log a := calc
    k / (2 * u) ≤ k / (k + a) := by gcongr; linarith
    _ = (k + a - a) / (k + a) := by rw [add_sub_cancel_right]
    _ ≤ log (k + a) - log a := le_log_sub_log ha (by positivity)
    _ ≤ log b - log a := by gcongr
  exact key (Nat.cast_nonneg _) (card_reached_pos _ _) (mod_cast few) (mod_cast card_le_card less) (mod_cast grow)

variable [Fintype K]

/-- An expander has a rainbow cycle once `κ` is about `ln ln |W|`. -/
theorem Expands.exists_cycle (expands : Expands G H W κ) (hH : H ⊆ G.edgesWithin W) (proper : IsProper G color)
    (two : 2 ≤ #W) (hκ : 4 * log #W < exp (κ / 4)) : ∃ Z ⊆ H, Z.Nonempty ∧ Rainbow color Z ∧ Cyclic G Z := by
  obtain ⟨o, ho⟩ : W.Nonempty := card_pos.1 (by omega)
  let U := reached G color H o
  have pos (S) : (0 : ℝ) < #(U S) := card_reached_pos o S
  have within (S) : U S ⊆ W := fun v hv => by
    obtain _ | ⟨-, he, -, ends⟩ := mem_reached.1 hv
    · exact ho
    · have := G.mem_edgesWithin.1 (hH he)
      have := G.ends_eq_iff.1 ends
      grind
  obtain ⟨S, small⟩ := exists_split_of_influence (y := fun S => log #W - log #(U S)) (θ := κ / 2) fun S => calc
    _ ≤ (#(H ∩ G.cut (U S)) / (2 * #(U S)) : ℝ) := by
      rw [le_div_iff₀ (mul_pos two_pos (pos S))]; linarith [expands _ (within S)]
    _ ≤ _ := by
      rw [card_eq_sum_card_fiberwise (f := color) (t := univ) fun _ _ => by simp, Nat.cast_sum, sum_div]
      exact sum_le_sum fun c _ => (le_influence proper o S c).trans_eq (by ring)
  -- Both `U S` and `U Sᶜ` are so large that they meet outside `o`.
  have large : #W + 1 < #(U S) + #(U Sᶜ) := by
    have two : (2 : ℝ) ≤ #W := mod_cast two
    have deficit (S) := le_log_sub_log (pos S) (two_pos.trans_le two)
    have : log #W - log #(U S) + (log #W - log #(U Sᶜ)) < 1 / 2 := by
      rw [show κ / 2 / 2 = κ / 4 by ring] at small
      exact lt_of_mul_lt_mul_right (by linarith [log_natCast_nonneg #(U ∅)]) (exp_pos (κ / 4)).le
    have : (#W - #(U S) + (#W - #(U Sᶜ)) : ℝ) / #W < 1 / 2 := by rw [add_div]; linarith [deficit S, deficit Sᶜ]
    rw [div_lt_iff₀ (two_pos.trans_le two)] at this
    exact_mod_cast show (#W + 1 : ℝ) < #(U S) + #(U Sᶜ) by linarith
  have := card_union_add_card_inter (U S) (U Sᶜ)
  have := card_le_card (union_subset (within S) (within Sᶜ))
  obtain ⟨v, hv, ne⟩ := exists_mem_ne (s := U S ∩ U Sᶜ) (by omega) o
  simp only [U, mem_inter, mem_reached] at hv
  exact hv.1.exists_cycle hv.2 disjoint_compl_right ne

/-- The number of edges per vertex that forces a rainbow cycle. -/
def rainbowDegree (n : ℕ) : ℝ := 4 * log (5 * log n) * log n

/-- **Lemma 11.3.** In a properly colored graph on `n` vertices, every set of more than `4 n ln n ln (5 ln n)` edges
contains a rainbow cycle. -/
theorem rainbow_cycles (proper : IsProper G color) (two : 2 ≤ Fintype.card V) :
    Unavoidable color (rainbowDegree (Fintype.card V) * Fintype.card V) (Cyclic G) := by
  intro H many
  have half : 1 / 2 < log (Fintype.card V) := half_lt_log_two.trans_le (log_le_log two_pos (mod_cast two))
  obtain ⟨W, ⟨e, he⟩, expands⟩ := exists_expander (G := G) (H := H) (W := univ)
    (κ := 4 * log (5 * log (Fintype.card V))) (mul_nonneg (by norm_num) (log_nonneg (by linarith))) (by
      rw [inter_eq_left.2 fun _ _ => by simp, card_univ]
      rw [rainbowDegree] at many; linarith)
  by_cases two : 2 ≤ #W
  · obtain ⟨Z, hZ, cycle⟩ := expands.exists_cycle inter_subset_right proper two (by
      rw [mul_div_cancel_left₀ _ (by norm_num), exp_log (by linarith)]
      linarith [log_natCast_le_log_natCast (card_le_univ W)])
    exact ⟨Z, hZ.trans inter_subset_left, cycle⟩
  · -- The edge `e` is a loop.
    rw [mem_inter, G.mem_edgesWithin] at he
    obtain ⟨he, tail, head⟩ := he
    refine ⟨{e}, singleton_subset_iff.2 he, singleton_nonempty e, by simp [Rainbow], ?_⟩
    have : vertices G {e} ⊆ W := by simp [vertices, insert_subset_iff, tail, head]
    exact (card_le_card this).trans (by rw [card_singleton]; omega)

end ThreeQueryLCC.AnyField
