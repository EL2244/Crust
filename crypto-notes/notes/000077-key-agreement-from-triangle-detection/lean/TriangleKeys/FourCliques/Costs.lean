import TriangleKeys.Appendix
import TriangleKeys.FourCliques.Sums
import TriangleKeys.Products

/-!
# The two costs of the layout for 4-cliques (Lemma 10.2)

The lemma has `D ^ 0.35` blocks in each of the first three classes, and our layout has `D ^ 0.41`. So each of our products
is cut into pieces of the shape that the lemma names. There are at most `(n / D) ^ 3` pieces, and together they cost less
than `n ^ 3 = D ^ 3.18`.
-/

namespace TriangleKeys.Four
open Appendix
set_option synthInstance.maxSize 4096

variable {m : Model}

-- All the exponents that this file compares are numerals.
local macro_rules | `(tactic| exponents) => `(tactic| norm_num)

/-- A product of shape `(a', b', c')` is cut into products of shape `(a, b, c)`. These exponents are to the base `D`. -/
private theorem multiplies {a b c w : ℝ} (bound : bilinearExponent a b c < w) (a' b' c' w' : ℝ)
    (h : (0 < a ∧ 0 < b ∧ 0 < c) ∧ (a ≤ a' ∧ b ≤ b' ∧ c ≤ c') ∧ w + (a' - a) + (b' - b) + (c' - c) < w' := by norm_num) :
    Multiplies m (a' / 1.06) (b' / 1.06) (c' / 1.06) (w' / 1.06) := by
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _⟩ := h
  have scaled : bilinearExponent (a / 1.06) (b / 1.06) (c / 1.06) ≤ 1 / 1.06 * bilinearExponent a b c := by
    apply bilinearExponent_le_mul <;> grind
  have piece : Multiplies m (a / 1.06) (b / 1.06) (c / 1.06) (w / 1.06) := by apply Multiplies.of_bilinear <;> grind
  apply piece.cut <;> grind

private theorem reverse {a b c w : ℝ} (bound : bilinearExponent a b c < w) : bilinearExponent c b a < w := by
  rwa [bilinearExponent_swap]

private theorem rotate {a b c w : ℝ} (bound : bilinearExponent a b c < w) : bilinearExponent b c a < w := by
  rwa [bilinearExponent_rotate]

/-! ## The five products -/

theorem computes_overThird : Computes m (1.95 / 1.06)
    fun n (x : (∀ f, Table n f) × (Place (layout n).indexBits → Str (layout n).indexBits)) => overThird x.1 x.2 :=
  have bound : bilinearExponent 0.69 0.65 1.06 < 1.93 := (rotate bound_10).trans (by norm_num)
  ((multiplies bound 0.69 0.65 1.06 1.95).field (fun n => (layout n).indexBits) (fun n => Place (layout n).indexBits × Z n)
    (Position · 3) (Position · 0)).call _

theorem computes_H (p p' p'' : Fin 4) [NeZero p] [NeZero p'] [NeZero p''] :
    Computes m 3 fun n (x : Table n p × Input n) => H x.2 p p' p'' x.1 :=
  have bound : bilinearExponent 1.65 1.06 1 < 2.98 := bound_6.trans (by norm_num)
  ((multiplies bound 1.71 1.06 1.06 3.18).field (fun n => (layout n).indexBits) (fun n => Position n p × Vertex n p')
    (Position · 0) (Vertex · p'')).call _

theorem computes_H₃ : Computes m 3 fun n (x : Table n 0 × Input n) => H₃ x.2 x.1 :=
  have bound : bilinearExponent 1.3 0.65 1.41 < 2.77 := (rotate bound_7).trans (by norm_num)
  ((multiplies bound 1.3 0.65 1.47 3.18).field (fun n => (layout n).indexBits) (fun n => (Position n 1 × Y n) × Z n)
    (Position · 3) fun n => Block n 3 × Position n 0).call _

theorem computes_H₂ : Computes m 3 fun n (x : _ × Input n) => H₂ x.2 x.1 :=
  have bound : bilinearExponent 1 0.1 0.35 < 1.36 := (reverse (rotate bound_8)).trans (by norm_num)
  ((multiplies bound 1.06 0.1 0.41 (3.18 - 1.63)).field (fun n => (layout n).indexBits) (fun n => Position n 1 × Block n 3)
    Z (Block · 2)).each (I := fun n => Y n × Position n 0) _

theorem computes_H₁ : Computes m 3 fun n (x : _ × Input n) => H₁ x.2 x.1 :=
  have bound : bilinearExponent 1.27 1.06 0.35 < 2.34 := bound_9.trans (by norm_num)
  ((multiplies bound 1.39 1.06 0.41 (3.18 - 0.65)).field (fun n => (layout n).indexBits)
    (fun n => Y n × Block n 2 × Block n 3) (Position · 0) (Block · 1)).each (I := (Position · 1)) _

/-! ## The two costs -/

theorem evaluation : Computes m (1.95 / 1.06)
    fun n (x : (∀ f, Table n f) × (Place (layout n).indexBits → Str (layout n).indexBits)) π => (layout n).sum x.1 (x.2 π) :=
  (computes_overThird.step fun _ (T, indices) P π =>
    let (x₁, y) := split (indices π)
    ∑ z, ∑ v₄, P (π, z) v₄ * asMatrix (T 1) 1 0 x₁ v₄ * asMatrix (T 2) 2 0 (join y z) v₄).congr
      fun _ (T, indices) => funext (sum_eq T indices)

/-- The most expensive step is the multiplication by the `n ^ 3` entries of `G₀`. -/
theorem masking_matrix (p p' p'' : Fin 4) [NeZero p] [NeZero p'] [NeZero p'']
    (distinct : [p, p', p'', 0].Nodup := by decide) :
    Computes m 3 fun n (x : Table n p × Input n) => (layout n).crossTerm p x.1 x.2 :=
  ((computes_H p p' p'').step fun n (_, G) H (b : Blocks n) (i : Str (layout n).indexBits) => ∑ z, ∑ x₃,
    let x := triple (split i) z x₃
    H (x p, b p', x p') (b p'', x p'') * G 0 fun r => (b r, x r)).congr
      fun _ (U, G) => funext₂ fun b i => crossTerm_matrix G b i distinct U

theorem masking_triangles : Computes m 3 fun n (x : Table n 0 × Input n) => (layout n).crossTerm 0 x.1 x.2 := by
  have input : Computes m 3 fun n (x : Table n 0 × Input n) => x.2 := .of_local
  have products := computes_H₁.comp ((computes_H₂.comp (computes_H₃.pair input)).pair input)
  exact (products.step fun n _ H₁ (b : Blocks n) i => H₁ (split i).1 ((split i).2, b 2, b 3) (b 1)).congr
    fun _ (U, G) => funext₂ fun b i => crossTerm_triangles G b i U

/-- **Lemma 10.2,** for the layout of Theorem 10.1. -/
theorem hasExponents (m : Model) : HasExponents m layout (1.23 / 1.06) (1.95 / 1.06) 3 :=
  { dimensions with
    indices := ⟨_, by norm_num, .of_forall many_indices⟩
    evaluation := evaluation.samples.implemented
    masking
      | 0 => masking_triangles.samples.implemented
      | 1 => (masking_matrix 1 2 3).samples.implemented
      | 2 => (masking_matrix 2 3 1).samples.implemented
      | 3 => (masking_matrix 3 1 2).samples.implemented }

end TriangleKeys.Four
