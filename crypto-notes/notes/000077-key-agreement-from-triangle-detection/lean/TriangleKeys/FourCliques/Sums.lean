import TriangleKeys.FourCliques.Layout
import TriangleKeys.Layouts.Matrices
import TriangleKeys.Products.Shapes

/-! # Values and cross terms as matrix products (the identities of Lemma 10.2) -/

noncomputable section
namespace TriangleKeys.Four
open Finset Function

abbrev Entry (n : ℕ) : Type := 𝕂 (layout n).indexBits
abbrev Table (n : ℕ) (f : Fin 4) : Type := (layout n).Table f
abbrev Input (n : ℕ) : Type := (layout n).Input (Entry n)

variable {n : ℕ} {p p' p'' : Fin 4} (G : Input n) (b : Blocks n) (i : Str (layout n).indexBits)

/-- The entry `G_p(v, v₄)` of one of the three matrices. -/
def edges (p : Fin 4) (v : Vertex n p) (v₄ : Position n 0) : Entry n := asMatrix (G p) p 0 v (0, v₄)

private theorem eq_edges (ne : p ≠ 0) (x : ∀ p, Position n p) : G p (fun r => (b r, x r)) = edges G p (b p, x p) (x 0) := by
  have single : b 0 = 0 := funext fun j => j.elim0
  rw [eq_asMatrix (G p) p 0 (ite_eq_right ne) fun r => (b r, x r), single, edges]

/-- The table of triangles does not depend on the fourth class. -/
private theorem update_fourth (x : ∀ p, Position n p) (v₄ : Position n 0) (r : pattern.A 0) :
    update x 0 v₄ r.val = x r.val :=
  update_of_ne (by revert r; decide) ..

/-! ## Evaluation -/

/-- The sum of `T₀ T₃` over `x₃`. Its rows are the pairs of a given index and a value of `z`. -/
def overThird {I : Type} (T : ∀ f, Table n f) (indices : I → Str (layout n).indexBits) : I × Z n → Position n 0 → Entry n :=
  product (fun (π, z) x₃ => T 0 fun r => triple (split (indices π)) z x₃ r, fun x₃ v₄ => asMatrix (T 3) 3 0 x₃ v₄)

theorem sum_eq {I : Type} (T : ∀ f, Table n f) (indices : I → Str (layout n).indexBits) (π : I) :
    (layout n).sum T (indices π) =
      let (x₁, y) := split (indices π)
      ∑ z, ∑ v₄, overThird T indices (π, z) v₄ * asMatrix (T 1) 1 0 x₁ v₄ * asMatrix (T 2) 2 0 (join y z) v₄ := by
  refine (sum_index ..).trans (sum_congr rfl fun z _ => sum_comm.trans (sum_congr rfl fun v₄ _ => ?_))
  rw [overThird, product_apply, sum_mul, sum_mul]
  refine sum_congr rfl fun x₃ _ => ?_
  rw [Fin.prod_univ_four, eq_asMatrix (T 1) 1 0 rfl, eq_asMatrix (T 2) 2 0 rfl, eq_asMatrix (T 3) 3 0 rfl,
    funext (update_fourth _ v₄), mul_right_comm, mul_right_comm (T 0 _)]
  rfl

/-! ## A mask on one of the three matrices -/

/-- The paper's `H(x₁, v₂, v₃)`, with the first three classes in any order. It does not depend on the block in class `p`. -/
def H (p p' p'' : Fin 4) (U : Table n p) : Position n p × Vertex n p' → Vertex n p'' → Entry n :=
  product (fun (x, v') v₄ => asMatrix U p 0 x v₄ * edges G p' v' v₄, fun v₄ v'' => edges G p'' v'' v₄)

/-- It remains to multiply by `G₀`, and to sum over `z` and `x₃`. -/
theorem crossTerm_matrix (distinct : [p, p', p'', 0].Nodup) (U : Table n p) :
    (layout n).crossTerm p U G b i = ∑ z, ∑ x₃,
      let x := triple (split i) z x₃
      H G p p' p'' U (x p, b p', x p') (b p'', x p'') * G 0 fun r => (b r, x r) := by
  obtain ⟨others, first, second, ne, ne', ne''⟩ : ({g | g ≠ p} : Finset _) = {p', p'', 0} ∧ p' ∉ ({p'', 0} : Finset _) ∧
      p'' ∉ ({0} : Finset _) ∧ p ≠ 0 ∧ p' ≠ 0 ∧ p'' ≠ 0 := by
    clear U
    revert p p' p''
    decide
  refine (sum_index ..).trans (sum_congr rfl fun z _ => sum_congr rfl fun x₃ _ => ?_)
  refine (sum_congr rfl fun v₄ _ => ?_).trans (sum_mul ..).symm
  rw [others, prod_insert first, prod_insert second, prod_singleton, eq_asMatrix U p 0 (ite_eq_right ne), eq_edges G b ne',
    eq_edges G b ne'']
  simp only [Matrix.of_apply, update_fourth, update_self, update_of_ne ne, update_of_ne ne', update_of_ne ne'', mul_assoc]

/-! ## A mask on the table of triangles

The matrices `G₃`, `G₂` and `G₁` are brought in one at a time. -/

/-- This is a single product. -/
def H₃ (U : Table n 0) : (Position n 1 × Y n) × Z n → Block n 3 × Position n 0 → Entry n :=
  product (fun (i, z) x₃ => U fun r => triple i z x₃ r, fun x₃ (b₃, v₄) => edges G 3 (b₃, x₃) v₄)

/-- There is one product for each `(y, v₄)`. -/
def H₂ (H₃ : (Position n 1 × Y n) × Z n → Block n 3 × Position n 0 → Entry n) :
    Y n × Position n 0 → Position n 1 × Block n 3 → Block n 2 → Entry n := fun (y, v₄) =>
  product (fun (x₁, b₃) z => H₃ ((x₁, y), z) (b₃, v₄), fun z b₂ => edges G 2 (b₂, join y z) v₄)

/-- There is one product for each `x₁`. -/
def H₁ (H₂ : Y n × Position n 0 → Position n 1 × Block n 3 → Block n 2 → Entry n) :
    Position n 1 → Y n × Block n 2 × Block n 3 → Block n 1 → Entry n := fun x₁ =>
  product (fun (y, b₂, b₃) v₄ => H₂ (y, v₄) (x₁, b₃) b₂, fun v₄ b₁ => edges G 1 (b₁, x₁) v₄)

/-- The entries of `H₁` are the cross terms. -/
theorem crossTerm_triangles (U : Table n 0) :
    (layout n).crossTerm 0 U G b i = H₁ G (H₂ G (H₃ G U)) (split i).1 ((split i).2, b 2, b 3) (b 1) := by
  simp only [H₁, H₂, H₃, product_apply, sum_mul]
  refine (sum_index ..).trans ((sum_congr rfl fun z _ => sum_comm.trans ?_).trans sum_comm)
  refine sum_congr rfl fun v₄ _ => sum_congr rfl fun x₃ _ => ?_
  rw [show ({g | g ≠ 0} : Finset (Fin 4)) = {3, 2, 1} by decide, prod_insert (by decide), prod_pair (by decide),
    eq_edges G b (by decide), eq_edges G b (by decide), eq_edges G b (by decide), funext (update_fourth _ v₄), ← mul_assoc,
    ← mul_assoc]
  rfl

end TriangleKeys.Four
