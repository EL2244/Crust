import PlantedClique.Hardness.HardPattern.Detecting

/-!
# Classifying a vertex with a detector

Take one part of the graph for each node, and one extra part. To classify a vertex `x` of the extra part, keep only the
points that are not adjacent to `x`, and run the detector. If `x` is in the clique, no clique point is left, and
otherwise about half of them are.

The paper instead multiplies the rows of one matrix by the signs of `x`. So its detector has to tell a clique from one
with random signs σ on these rows, whereas ours only has to tell a clique from noise.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Complexity Finset

variable {v m N Z : ℕ} {c δ : ℝ} {detect : ((complete v).Cell m → Bool) → Law Bool}

/-! ## One vertex -/

/-- What is read to classify a vertex: the cells between the nodes, and its *row*, which has its pair with each point of
each node. -/
abbrev Reading (v m : ℕ) : Type := (complete v).Cell m ⊕ Fin (v + 1) × Fin m

/-- The points of the node `u` that are not adjacent to the vertex with this row. -/
private def nonNeighbors (row : Fin (v + 1) × Fin m → Bool) (u : Fin (v + 1)) : Finset (Fin m) := {i | !row (u, i)}

/-- Say that the vertex is in the clique if no clique is detected among its non-neighbors. -/
private def classify (detect : ((complete v).Cell m → Bool) → Law Bool) (read : Reading v m → Bool) : Law Bool :=
  (((complete v).restrict (nonNeighbors fun a => read (.inr a)) fun q => read (.inl q)).bind detect).map not

/-- The detector sees matrices in which only the non-neighbors are left of the clique. -/
private theorem pr_classify (K : PointSets v m) (μ : Fin (v + 1) × Fin m → ℝ) (b : Bool) :
    ((signs (Sum.elim ((complete v).cellsIn K) μ)).bind (classify detect)).pr (· = b) = (signs μ).ex fun row =>
      (((complete v).matrices fun u => K u ∩ nonNeighbors row u).bind detect).pr (· = !b) := by
  simp only [← bind_restrict, ← Bool.not_eq_eq_eq_not]
  rw [signs, Law.pi_sumElim]
  exact Law.ex_comm _ _ _

/-- A vertex of the clique is adjacent to all clique points, so the detector sees noise. -/
private theorem pr_classify_inside (detects : Detects Z c δ detect) (K : PointSets v m) :
    ((signs (Sum.elim ((complete v).cellsIn K) fun a => if a.2 ∈ K a.1 then 1 else 0)).bind (classify detect)).pr
      (· = false) ≤ δ := by
  rw [pr_classify]
  refine Law.ex_le_const_support _ fun row mem => ?_
  have none (u) : K u ∩ nonNeighbors row u = ∅ := eq_empty_of_forall_notMem fun i both => by
    have adjacent := Law.mem_support_pi.1 mem (u, i)
    simp_all [nonNeighbors, randomSign_one]
  simpa only [none, matrices_empty, Bool.not_false] using detects.noise

/-- A vertex outside the clique keeps each point with probability 1/2. -/
private theorem law_nonNeighbors : law nonNeighbors = thinning v m (1 / 2) := by
  have flip : Function.Bijective fun (b : Fin (v + 1) → Fin m → Bool) (a : Fin (v + 1) × Fin m) => !b a.1 a.2 :=
    Function.bijective_iff_has_inverse.2 ⟨fun row u i => !row (u, i), fun _ => by simp, fun _ => by simp⟩
  rw [← law_comp (law_bijective flip), thinning, randomSubset, coin_half, ← unif_fun, unif_map, Law.iid, ← law_pi_eq_pi]
  exact law_congr fun b => funext fun u => by simp [nonNeighbors]

/-- So it nearly always keeps a quarter of the clique points of each node, and the detector notices them. -/
private theorem pr_classify_outside (detects : Detects Z c δ detect) (hc : 0 ≤ c) {K : PointSets v m}
    (large : ∀ u, 4 * (c * √m) ≤ #(K u)) (sizes : ∀ u, #(K u) ≤ √m) :
    ((signs (Sum.elim ((complete v).cellsIn K) fun _ => 0)).bind (classify detect)).pr (· = true)
      ≤ δ + (v + 1) * Real.exp (-(c * √m / 4)) := by
  have each (u) : ((thinning v m (1 / 2)).pr fun kept => #(K u ∩ kept u) ≤ c * √m) ≤ Real.exp (-(c * √m / 4)) := by
    have chernoff := (subPoisson_thinning (γ := 1 / 2) (by norm_num) (by norm_num) (K u) u).half (M := 2 * (c * √m))
      (by linarith [large u]) (by positivity)
    rwa [mul_div_cancel_left₀ _ two_ne_zero, show 2 * (c * √m) / 8 = c * √m / 4 by ring] at chernoff
  have rare := (thinning v m (1 / 2)).pr_exists_le_card_mul_const each
  rw [← law_nonNeighbors, pr_law, Fintype.card_fin, Nat.cast_succ] at rare
  rw [pr_classify, signs_zero]
  refine (Law.ex_le_add_pr _ ((Law.pr_nonneg _ _).trans detects.noise) (fun _ => Law.pr_le_one _ _)
    fun row usual => ?_).trans (add_le_add le_rfl rare)
  exact detects.clique _ (fun u => (not_le.1 (not_exists.1 usual u)).le)
    fun u => (Nat.cast_le.2 (card_le_card inter_subset_left)).trans (sizes u)

/-! ## Reading the graph -/

/-- The vertices that are used: `m` in the part `some u` of each node `u`, and `m` in the extra part `none`. -/
abbrev Parts (v m : ℕ) : Type := Option (Fin (v + 1)) × Fin m

/-- The pairs of vertices that are read for the vertex `x` of the extra part. -/
private def pairOf (x : Fin m) : Reading v m → Finset (Parts v m)
  | .inl q => ((complete v).joins q).image (Prod.map some id)
  | .inr a => {(none, x), (some a.1, a.2)}

private theorem some_injective : Function.Injective (Prod.map some id : Fin (v + 1) × Fin m → _) :=
  (Option.some_injective _).prodMap Function.injective_id

/-- No pair is read twice for the same vertex. -/
private theorem pairOf_injective (x : Fin m) : Function.Injective (pairOf (v := v) x) := by
  rintro (q | a) (q' | a') same
  · exact congrArg _ ((complete v).joins_injective (image_injective some_injective same))
  · simpa [pairOf] using congrArg ((none, x) ∈ ·) same
  · simpa [pairOf] using congrArg ((none, x) ∈ ·) same
  · simpa [pairOf, Prod.ext_iff] using congrArg ((some a.1, a.2) ∈ ·) same

variable (vertex : Parts v m ↪ Fin N)

/-- The same pairs, as pairs of vertices of the graph. -/
def edgeOf (x : Fin m) (j : Reading v m) : Subsets N 2 :=
  ⟨(pairOf x j).map vertex, by cases j <;> simp [pairOf, card_image_of_injective _ some_injective, card_joins]⟩

/-- These pairs are distinct, so their signs are independent. -/
private theorem withClique_map_edgeOf (X : Finset (Fin N)) (x : Fin m) :
    ((withClique N X).map fun G j => G (edgeOf vertex x j))
      = signs (Sum.elim ((complete v).cellsIn fun u => hiddenIn vertex X (some u)) fun a =>
        if x ∈ hiddenIn vertex X none ∧ a.2 ∈ hiddenIn vertex X (some a.1) then 1 else 0) := by
  rw [← same_graphs, withClique_eq, planted_map_comp _ _ (e := edgeOf vertex x) fun _ _ same =>
    pairOf_injective x (map_injective vertex (Subtype.mk.inj same)), planted_eq]
  refine congrArg signs (funext fun j => ?_)
  cases j <;> exact if_congr (by simp [edgeOf, pairOf, joins, ends, hiddenIn, insert_subset_iff]) rfl rfl

/-! ## All vertices of the extra part -/

/-- Classify every vertex `x`, from the signs `read (x, ·)`. -/
def classifyAll (detect : ((complete v).Cell m → Bool) → Law Bool) (read : Fin m × Reading v m → Bool) :
    Law (Fin m → Bool) :=
  Law.pi fun x => classify detect fun j => read (x, j)

/-- The cost of each verdict is polynomial in the size of the detector, whatever the number of nodes. -/
theorem randomCirc_classifyAll : ∃ d : ℕ, ∀ (v m Z : ℕ) (detect : ((complete v).Cell m → Bool) → Law Bool), 2 ≤ Z →
    RandomCirc Z detect → RandomCirc (Z ^ d) (classifyAll detect) := by
  apply Exists.intro
  intro v m Z detect hZ small
  unfold classifyAll
  simp only [classify, restrict, cellsIn, nonNeighbors, mem_filter, mem_univ, true_and]
  easy [small.call]

/-- The verdicts on the vertices of the extra part, in a random graph with the clique `X`. -/
def verdicts (detect : ((complete v).Cell m → Bool) → Law Bool) (X : Finset (Fin N)) : Law (Fin m → Bool) :=
  (withClique N X).bind fun G => classifyAll detect fun p => G (edgeOf vertex p.1 p.2)

/-- If every part has its share of the clique, then each verdict is wrong hardly more often than the detector is. -/
theorem pr_verdict_wrong (detects : Detects Z c δ detect) (hc : 0 ≤ c) {X : Finset (Fin N)} (size : #X ≤ √m)
    (spread : Spread vertex (4 * (c * √m)) X) (x : Fin m) :
    ((verdicts vertex detect X).pr fun V => ¬(V x ↔ x ∈ hiddenIn vertex X none))
      ≤ δ + (v + 1) * Real.exp (-(c * √m / 4)) := by
  -- The verdict on `x` depends only on the pairs that are read for `x`.
  have one : ((verdicts vertex detect X).pr fun V => ¬(V x ↔ x ∈ hiddenIn vertex X none))
      = (((withClique N X).map fun G j => G (edgeOf vertex x j)).bind (classify detect)).pr
        fun b => ¬(b ↔ x ∈ hiddenIn vertex X none) :=
    (withClique N X).ex_congr fun G =>
      Law.pr_pi_apply (fun _ => classify detect _) x fun b => ¬(b ↔ x ∈ hiddenIn vertex X none)
  rw [one, withClique_map_edgeOf]
  by_cases inside : x ∈ hiddenIn vertex X none
  · simp only [inside, true_and, iff_true, Bool.not_eq_true]
    exact le_add_of_le_of_nonneg (pr_classify_inside detects fun u => hiddenIn vertex X (some u)) (by positivity)
  · simp only [inside, false_and, ite_false, iff_false, not_not]
    exact pr_classify_outside detects hc (fun u => spread (some u))
      fun u => (Nat.cast_le.2 (card_hiddenIn_le vertex X _)).trans size

end PlantedClique.Pattern
