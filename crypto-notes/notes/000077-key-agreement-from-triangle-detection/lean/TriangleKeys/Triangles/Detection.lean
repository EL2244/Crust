import TriangleKeys.Cost.Graphs
import TriangleKeys.Cost.Solving
import TriangleKeys.Products

/-!
# Detecting a triangle with one matrix product (Lemma 9.2)

The square of the adjacency matrix counts the common neighbors of each two vertices. In characteristic 2 such a count may
vanish, so each vertex gets a random weight. Only one edge of one triangle has to be noticed, so the weights can come from a
fixed small field, where the paper takes one that grows with the graph.
-/

noncomputable section
namespace TriangleKeys
open Classical
set_option synthInstance.maxSize 1024

namespace Detection
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem hasClique_iff : HasClique 3 n G ↔ ∃ i l, G.Adj i l ∧ ∃ j, G.Adj i j ∧ G.Adj j l := by
  simp only [HasClique, SimpleGraph.is3Clique_iff]
  exact ⟨fun ⟨_, i, j, l, ij, il, jl, _⟩ => ⟨i, l, il, j, ij, jl⟩, fun ⟨i, l, il, j, ij, jl⟩ => ⟨_, i, j, l, ij, il, jl, rfl⟩⟩

/-- The adjacency matrix twice, the first time with weighted columns. Entry `(i, l)` of their product is the total weight
of the common neighbors of `i` and `l`. -/
def factors (weight : Fin n → 𝕂 2) : (Fin n → Fin n → 𝕂 2) × (Fin n → Fin n → 𝕂 2) :=
  (fun i j => if G.Adj i j then weight j else 0, fun j l => if G.Adj j l then 1 else 0)

/-- Draw the weights, and accept if the product is nonzero at some edge. -/
def detect : Law Prop := law fun weight => ∃ i l, G.Adj i l ∧ product (factors G weight) i l ≠ 0

/-- The total weight is uniform if there is a common neighbor. -/
theorem law_product {i j l : Fin n} (ij : G.Adj i j) (jl : G.Adj j l) :
    (law fun weight => product (factors G weight) i l) = unif (𝕂 2) := by
  refine law_of_surjective (.mk' (fun weight => product (factors G weight) i l) fun x y => ?_) fun x => ⟨Pi.single j x, ?_⟩
  · simp only [product_apply, factors, ← Finset.sum_add_distrib, ← add_mul, ite_add_ite, Pi.add_apply, add_zero]
  · exact (Fintype.sum_eq_single j fun k ne => by simp [factors, ne]).trans (by simp [factors, ij, jl])

theorem detect_right : 3 / 4 ≤ (detect G).pr (· = HasClique 3 n G) := by
  rw [detect, pr_law]
  by_cases triangle : HasClique 3 n G
  · obtain ⟨i, l, il, j, ij, jl⟩ := (hasClique_iff G).1 triangle
    have large : (4 : ℝ) ≤ Nat.card (𝕂 2) := by exact_mod_cast le_trans (by norm_num) 𝕂.le_card
    calc (3 / 4 : ℝ)
      _ ≤ 1 - 1 / Nat.card (𝕂 2) := by linarith [one_div_le_one_div_of_le four_pos large]
      _ = (law fun weight => product (factors G weight) i l).pr (¬· = 0) := by
        rw [law_product G ij jl, Law.pr_not, ← Law.mass_def, mass_unif']
      _ ≤ _ := (unif _).pr_mono fun _ nonzero => propext (iff_of_true ⟨i, l, il, nonzero⟩ triangle)
  · refine le_trans (by norm_num) (Law.pr_eq_one _ fun weight => propext (iff_of_false ?_ triangle)).ge
    rintro ⟨i, l, il, nonzero⟩
    rw [product_apply] at nonzero
    obtain ⟨j, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    exact triangle ((hasClique_iff G).2 ⟨i, l, il, j, (ite_ne_right_iff.1 (left_ne_zero_of_mul term)).1,
      (ite_ne_right_iff.1 (right_ne_zero_of_mul term)).1⟩)

theorem samples_detect {m : Model} {w : ℝ} (square : Multiplies m 1 1 1 w) :
    Samples m w fun n (G : SimpleGraph (Fin n)) => detect G := by
  have := square.sizes.1
  have products := (square.field (fun _ => 2) Fin Fin Fin).call (a := w)
    fun n ((G : SimpleGraph (Fin n)), weight) => factors G weight
  exact .map .unif (products.step fun _ x result => ∃ i l, x.1.Adj i l ∧ result i l ≠ 0)

end Detection

/-- **Lemma 9.2.** -/
theorem triangles_from_products : TrianglesFromProducts := fun m w lt =>
  let ⟨_, above, below⟩ := exists_between lt
  (Detection.samples_detect (.square one_pos ((one_mul _).trans_lt above))).solvable (fun _ => Detection.detect_right) below

/-- **Lemma 9.2,** second sentence. -/
theorem Needs.le_ω {m : Model} {sizes : Sizes} {τ : ℝ} (hard : Needs m sizes τ (HasClique 3)) : τ ≤ ω m := by
  by_contra! above
  obtain ⟨A, cost, solves⟩ := triangles_from_products m τ above
  exact Filter.not_eventually.2 (hard A cost).frequently solves

end TriangleKeys
