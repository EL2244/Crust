import Bisection.Background.LocalRules
import Bisection.Clusters.Free
import FiveNGates.Moves.Picture

/-!
# A random coloring with selected stars and pairs (Propositions 7.4 and 9.5)

Note 000216 on cubic graphs gives a local rule that colors the tree and selects some of its stars and pairs. The regions
that the moves make of it are local too, and they commute with the automorphisms that respect the kinds of the vertices.
-/

noncomputable section

namespace FiveNGates

open Finset MeasureTheory
open Bisection hiding Vertex

/-- The variables of the rule, and a further one at each vertex for selecting clusters. -/
abbrev Sample : Type := Site ⊕ Node → ℝ

/-- The probability of an event on the tree. -/
abbrev prob (p : Sample → Prop) : ℝ := (gaussians (Site ⊕ Node)).real {Z | p Z}

/-- An automorphism of the tree renames the variables. -/
def shift (γ : tree ≃g tree) (Z : Sample) : Sample := Z ∘ Sum.map (Site.map γ) γ

/-- The variables within distance `r` of `v`. -/
def near (r : ℕ) (v : Node) : Set (Site ⊕ Node) := {s | tree.dist v (s.elim Site.owner id) ≤ r}

theorem shift_injective (γ : tree ≃g tree) : (Sum.map (Site.map γ) γ).Injective :=
  (Site.map_injective γ).sumMap γ.injective

/-- Renaming the variables does not change probabilities. -/
theorem prob_shift (γ : tree ≃g tree) {p : Sample → Prop} (h : Measurable p) : prob (fun Z => p (shift γ Z)) = prob p :=
  gaussians_real_comp (shift_injective γ) h.setOf

theorem prob_const_and (a : Prop) (p : Sample → Prop) : prob (fun Z => a ∧ p Z) = ind a * prob p := by
  by_cases h : a <;> simp [prob, h]

theorem prob_le_add {p q r : Sample → Prop} (h : ∀ Z, p Z → q Z ∨ r Z) : prob p ≤ prob q + prob r :=
  (measureReal_mono h).trans (measureReal_union_le {Z | q Z} {Z | r Z})

theorem starRate_nonneg (color : Bool) : 0 ≤ starRate color := by cases color <;> norm_num [starRate]

/-- All that we use of Propositions 7.4 and 9.5: a local rule of radius `r` for drawing a picture. -/
structure RandomPicture (r : ℕ) where
  /-- The picture that the variables give. -/
  of : Sample → Picture
  measurable_color : ∀ v, Measurable fun Z => (of Z).color v
  measurable_selected : ∀ K, Measurable fun Z => (of Z).Selected K
  color_shift : ∀ γ Z v, (of (shift γ Z)).color v = (of Z).color (γ v)
  selected_shift : ∀ γ Z K, (of (shift γ Z)).Selected K ↔ (of Z).Selected (γ '' K)
  color_local : ∀ v, DependsOn (fun Z => (of Z).color v) (near r v)
  selected_local : ∀ K, ∀ v ∈ K, DependsOn (fun Z => (of Z).Selected K) (near r v)
  /-- The probability of each color. -/
  ρ : Bool → ℝ
  le_rho : ∀ c, 0.49999 ≤ ρ c
  prob_color : ∀ v c, prob (fun Z => (of Z).color v = c) = ρ c
  prob_cut : ∀ u v, tree.Adj u v → prob (fun Z => (of Z).color u ≠ (of Z).color v) ≤ cutRate
  prob_star : ∀ v c, prob (fun Z => (of Z).Selected (starAt v) ∧ (of Z).color v = c) = starRate c
  prob_pair : ∀ u v c, tree.Adj u v → prob (fun Z => (of Z).Selected {u, v} ∧ (of Z).color v = c) = pairRate

/-- Proposition A.1 of the note on cubic graphs gives such a rule. -/
theorem nonempty_randomPicture (h : StarsAndPairs) : Nonempty (RandomPicture (2 ^ 18 + 250)) := by
  obtain ⟨col, Selected, ⟨rule, cut, bias⟩, selection, stars, pairs, apart⟩ := h
  obtain ⟨red, edge⟩ := same_everywhere _ col rule
  have color (v) : Measurable fun Z => col Z v := rule.measurable.eval
  have forget {p : (Site → ℝ) → Prop} (h : Measurable p) :
      prob (fun Z => p (Z ∘ .inl)) = (gaussians Site).real {Z | p Z} := gaussians_real_comp Sum.inl_injective h.setOf
  have wider {d : ℕ} (h : d ≤ 2 ^ 18 + 241) : d ≤ 2 ^ 18 + 250 := by omega
  refine ⟨{
    of := fun Z => ⟨col (Z ∘ .inl), Selected Z, selection.isCluster Z, apart Z⟩
    measurable_color := fun v => (color v).fun_comp (measurable_comp_right _)
    measurable_selected := fun K => (selection.measurable K).mem
    color_shift := fun γ Z => rule.commutes γ (Z ∘ .inl)
    selected_shift := selection.commutes
    color_local := fun v Z Z' same => rule.dependsOn v fun s hs => same (.inl s) (wider hs)
    selected_local := selection.dependsOn
    ρ := fun c => if c then redProbability col else 1 - redProbability col
    le_rho := fun c => by split_ifs <;> linarith [(abs_le.1 bias).1, (abs_le.1 bias).2]
    prob_color := fun v c => (forget ((color v).eq measurable_const)).trans ?_
    prob_cut := fun u v adj => ((forget ((color u).eq (color v)).not).trans (edge u v adj)).trans_le cut
    prob_star := stars
    prob_pair := pairs }⟩
  cases c
  · rw [ite_eq_right Bool.false_ne_true, ← red v, ← probReal_compl_eq_one_sub ((color v).eq measurable_const).setOf]
    exact congrArg _ (Set.ext fun Z => by simp)
  · exact red v

namespace RandomPicture

variable {r : ℕ} (Q : RandomPicture r) (kind : Node → Kind) (ς : Bool) {u v : Node}

/-! ## The moves are measurable, local and symmetric -/

theorem measurable_is (v : Node) (c : Bool) : Measurable fun Z => (Q.of Z).color v = c :=
  (Q.measurable_color v).eq measurable_const

theorem measurable_same (u v : Node) : Measurable fun Z => (Q.of Z).color u = (Q.of Z).color v :=
  (Q.measurable_color u).eq (Q.measurable_color v)

theorem measurable_movedPair (v u : Node) : Measurable fun Z => (Q.of Z).MovedPair kind ς v u :=
  .and measurable_const (.and (Q.measurable_selected _) (Q.measurable_is ..))

theorem measurable_movedStar (v : Node) : Measurable fun Z => (Q.of Z).MovedStar kind ς v :=
  .and measurable_const (.and (Q.measurable_selected _) (Q.measurable_is ..))

theorem measurable_movedWith (v u : Node) : Measurable fun Z => (Q.of Z).MovedWith kind ς v u :=
  .or (Q.measurable_movedPair kind ς v u) (Q.measurable_movedStar kind ς u)

theorem measurable_moved (v : Node) : Measurable fun Z => (Q.of Z).Moved kind ς v :=
  .or (Q.measurable_movedStar kind ς v) (.exists fun u => .and measurable_const (Q.measurable_movedWith kind ς v u))

theorem measurable_holds (v : Node) : Measurable fun Z => (Q.of Z).Holds kind ς v :=
  .iff (Q.measurable_is v ς) (Q.measurable_moved kind ς v).not

theorem measurable_heals (v u : Node) : Measurable fun Z => (Q.of Z).Heals kind ς v u :=
  .and (Q.measurable_moved kind ς v) (Q.measurable_same u v).not

theorem measurable_breaks (v u : Node) : Measurable fun Z => (Q.of Z).Breaks kind ς v u :=
  .and (Q.measurable_moved kind ς v) (.and (Q.measurable_same u v) (Q.measurable_moved kind ς u).not)

/-- A cluster has the color of any of its vertices `v`, so the variables near `v` decide whether it is selected with a
given color. -/
theorem cluster_local {K : Set Node} (hv : v ∈ K) (hu : u ∈ K) {c : Bool} {Z Z' : Sample}
    (same : ∀ s ∈ near r v, Z s = Z' s) :
    (Q.of Z).Selected K ∧ (Q.of Z).color u = c ↔ (Q.of Z').Selected K ∧ (Q.of Z').color u = c := by
  have through (p : Picture) : p.Selected K ∧ p.color u = c ↔ p.Selected K ∧ p.color v = c :=
    and_congr_right fun h => by rw [(of_mem_cluster (p.isCluster K h) hu hv).1]
  have color : (Q.of Z).color v = (Q.of Z').color v := Q.color_local v same
  rw [through, through, color]
  exact and_congr_left' (iff_of_eq (Q.selected_local K v hv same))

/-- The moves do not increase the radius. -/
theorem holds_local (v : Node) : DependsOn (fun Z => (Q.of Z).Holds kind ς v) (near r v) := fun Z Z' same => by
  have color : (Q.of Z).color v = (Q.of Z').color v := Q.color_local v same
  have pair (u) : (Q.of Z).MovedPair kind ς v u ↔ (Q.of Z').MovedPair kind ς v u :=
    and_congr_right' (Q.cluster_local (.inr rfl) (.inr rfl) same)
  have star (u) (hv : v ∈ starAt u) : (Q.of Z).MovedStar kind ς u ↔ (Q.of Z').MovedStar kind ς u :=
    and_congr_right' (Q.cluster_local hv (.inl rfl) same)
  have moved : (Q.of Z).Moved kind ς v ↔ (Q.of Z').Moved kind ς v := or_congr (star v (.inl rfl)) <|
    exists_congr fun u => and_congr_right fun adj => or_congr (pair u) (star u (.inr adj.symm))
  simp only [Picture.Holds, color, moved]

variable {kind} {kind' : Node → Kind} {γ : tree ≃g tree} (keeps : ∀ u, kind' (γ u) = kind u)
include keeps

/-- The moves commute with every automorphism that respects the kinds. -/
theorem moved_shift (Z : Sample) (v : Node) : (Q.of (shift γ Z)).Moved kind ς v ↔ (Q.of Z).Moved kind' ς (γ v) := by
  have star (v) : (Q.of (shift γ Z)).MovedStar kind ς v ↔ (Q.of Z).MovedStar kind' ς (γ v) := by
    rw [Picture.MovedStar, Picture.MovedStar, γ.surjective.forall (p := fun u => tree.Adj (γ v) u → _)]
    simp only [Q.selected_shift, Q.color_shift, image_starAt, γ.map_rel_iff, keeps]
  rw [Picture.Moved, Picture.Moved, γ.surjective.exists (p := fun u => tree.Adj (γ v) u ∧ _)]
  simp only [star, Picture.MovedWith, Picture.MovedPair, Q.selected_shift, Q.color_shift, Set.image_pair, γ.map_rel_iff,
    keeps]

theorem holds_shift (Z : Sample) (v : Node) : (Q.of (shift γ Z)).Holds kind ς v ↔ (Q.of Z).Holds kind' ς (γ v) := by
  rw [Picture.Holds, Q.moved_shift ς keeps, Q.color_shift, Picture.Holds]

end RandomPicture

end FiveNGates
