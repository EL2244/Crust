import TriangleKeys.Triangles.Detection

/-!
# Detecting a clique of four vertices with one matrix product (Section 5)

The product of an `n ^ 2 × n` matrix and an `n × n` matrix gives the total weight of the common neighbors of every three vertices.
-/

noncomputable section
namespace TriangleKeys
open Classical
set_option synthInstance.maxSize 1024

namespace FourDetection
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem hasClique_iff : HasClique 4 n G ↔
    ∃ i k l, (G.Adj i k ∧ G.Adj i l ∧ G.Adj k l) ∧ ∃ j, (G.Adj i j ∧ G.Adj k j) ∧ G.Adj j l := by
  constructor
  · rintro ⟨s, clique⟩
    obtain ⟨i, k, l, j, ik, il, ij, kl, kj, lj, rfl⟩ := Finset.card_eq_four.1 clique.card_eq
    have adj {u v} (hu : u ∈ ({i, k, l, j} : Finset _)) (hv : v ∈ ({i, k, l, j} : Finset _)) (ne : u ≠ v) : G.Adj u v :=
      clique.isClique hu hv ne
    exact ⟨i, k, l, ⟨adj (by simp) (by simp) ik, adj (by simp) (by simp) il, adj (by simp) (by simp) kl⟩, j,
      ⟨adj (by simp) (by simp) ij, adj (by simp) (by simp) kj⟩, adj (by simp) (by simp) lj.symm⟩
  · rintro ⟨i, k, l, ⟨ik, il, kl⟩, j, ⟨ij, kj⟩, jl⟩
    refine ⟨_, (SimpleGraph.is3Clique_triple_iff.2 ⟨ik, il, kl⟩).insert (a := j) fun v mem => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    exacts [ij.symm, kj.symm, jl]

/-- The rows of the first matrix are the pairs of vertices. -/
def factors (weight : Fin n → 𝕂 2) : (Fin n × Fin n → Fin n → 𝕂 2) × (Fin n → Fin n → 𝕂 2) :=
  (fun i j => if G.Adj i.1 j ∧ G.Adj i.2 j then weight j else 0, fun j l => if G.Adj j l then 1 else 0)

/-- Draw the weights, and accept if the product is nonzero at some triangle. -/
def detect : Law Prop :=
  law fun weight => ∃ i k l, (G.Adj i k ∧ G.Adj i l ∧ G.Adj k l) ∧ product (factors G weight) (i, k) l ≠ 0

theorem law_product {i k j l : Fin n} (ij : G.Adj i j) (kj : G.Adj k j) (jl : G.Adj j l) :
    (law fun weight => product (factors G weight) (i, k) l) = unif (𝕂 2) := by
  refine law_of_surjective (.mk' (fun weight => product (factors G weight) (i, k) l) fun x y => ?_) fun x => ⟨Pi.single j x, ?_⟩
  · simp only [product_apply, factors, ← Finset.sum_add_distrib, ← add_mul, ite_add_ite, Pi.add_apply, add_zero]
  · exact (Fintype.sum_eq_single j fun k ne => by simp [factors, ne]).trans (by simp [factors, ij, kj, jl])

theorem detect_right : 3 / 4 ≤ (detect G).pr (· = HasClique 4 n G) := by
  rw [detect, pr_law]
  by_cases clique : HasClique 4 n G
  · obtain ⟨i, k, l, triangle, j, ⟨ij, kj⟩, jl⟩ := (hasClique_iff G).1 clique
    have large : (4 : ℝ) ≤ Nat.card (𝕂 2) := by exact_mod_cast le_trans (by norm_num) 𝕂.le_card
    calc (3 / 4 : ℝ)
      _ ≤ 1 - 1 / Nat.card (𝕂 2) := by linarith [one_div_le_one_div_of_le four_pos large]
      _ = (law fun weight => product (factors G weight) (i, k) l).pr (¬· = 0) := by
        rw [law_product G ij kj jl, Law.pr_not, ← Law.mass_def, mass_unif']
      _ ≤ _ := (unif _).pr_mono fun _ nonzero => propext (iff_of_true ⟨i, k, l, triangle, nonzero⟩ clique)
  · refine le_trans (by norm_num) (Law.pr_eq_one _ fun weight => propext (iff_of_false ?_ clique)).ge
    rintro ⟨i, k, l, triangle, nonzero⟩
    rw [product_apply] at nonzero
    obtain ⟨j, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    exact clique ((hasClique_iff G).2 ⟨i, k, l, triangle, j, (ite_ne_right_iff.1 (left_ne_zero_of_mul term)).1,
      (ite_ne_right_iff.1 (right_ne_zero_of_mul term)).1⟩)

theorem samples_detect {m : Model} {w : ℝ} (tall : Multiplies m 2 1 1 w) :
    Samples m w fun n (G : SimpleGraph (Fin n)) => detect G := by
  have := tall.sizes.1
  have products := (tall.field (fun _ => 2) (fun n => Fin n × Fin n) Fin Fin).call (a := w)
    fun n ((G : SimpleGraph (Fin n)), weight) => factors G weight
  exact .map .unif (products.step fun _ x result =>
    ∃ i k l, (x.1.Adj i k ∧ x.1.Adj i l ∧ x.1.Adj k l) ∧ result (i, k) l ≠ 0)

end FourDetection

/-- **Section 5.** The product costs no more than `n` square products, and no more than a bilinear algorithm for its shape. -/
theorem four_cliques_from_products : FourCliquesFromProducts := fun m w lt => by
  obtain ⟨v, above, below⟩ := exists_between lt
  refine (FourDetection.samples_detect ?_).solvable (fun _ => FourDetection.detect_right) below
  rcases min_lt_iff.1 above with square | bilinear
  · obtain ⟨u, more, less⟩ := exists_between (show 1 * ω m < v - 1 by linarith)
    exact (Multiplies.square one_pos more).cut one_le_two le_rfl le_rfl (by linarith)
  · exact .of_bilinear two_pos one_pos one_pos bilinear

end TriangleKeys
