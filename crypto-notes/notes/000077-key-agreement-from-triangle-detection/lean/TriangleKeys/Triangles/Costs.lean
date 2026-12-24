import TriangleKeys.Layouts.Cliques
import TriangleKeys.Layouts.Matrices
import TriangleKeys.Products

/-!
# The layout for triangles, and its two costs (Example 8.3 and Lemma 9.1)

The sum in a value is a diagonal entry of `XYZ`, and a cross term is such an entry with a mask in the place of one factor. The
mask is multiplied with a factor next to it, which depends on only two of the three blocks. So one product serves a whole row of
triples, and what is left for each triple is to take inner products.

The classes are numbered from 0. `Computes m a f` says that the model computes `f` at cost `Õ(n ^ a)` (`Cost/Samples.lean`), and
`Multiplies m a b c w` that products of shape `(a, b, c)` cost `Õ(n ^ w)`. Each algorithm below has three parts: `.field` names
the rows, the summands and the columns of a product over `𝕂`, `.call` gives its two factors, and `.step` gives the formula that
is applied to the result. Tactics check that these parts fit within the cost.
-/

noncomputable section
namespace TriangleKeys
open Finset
set_option synthInstance.maxSize 2048

/-- Three classes, with a table between each class and the next. -/
abbrev triangle : Pattern := ⟨3, 2, fun f => {f, f + 1}, fun p => ⟨p, mem_insert_self ..⟩⟩

theorem triangle_isComplete : triangle.IsComplete := by unfold Pattern.IsComplete; decide

/-- Each class has `n` vertices, and those of class `p` are cut into blocks of `n ^ a p`. -/
structure BlockSizes where
  a : Fin 3 → ℚ
  pos : ∀ p, 0 < a p
  le_one : ∀ p, a p ≤ 1

namespace BlockSizes
variable (S : BlockSizes) {m : Model} {n : ℕ} {q ν γ : ℝ}

def blockBits (n : ℕ) (p : Fin 3) : ℕ := bitsFor (1 - S.a p) n
def positionBits (n : ℕ) (p : Fin 3) : ℕ := bitsFor (S.a p) n

instance (p : Fin 3) : Width (S.blockBits · p) (1 - S.a p) := (width_bitsFor (sub_nonneg.2 (S.le_one p))).mono (by simp)
instance (p : Fin 3) : Width (S.positionBits · p) (S.a p) := width_bitsFor (S.pos p).le

/-- The index is the position in the first class. -/
abbrev layout (n : ℕ) : Layout triangle where
  blockBits := S.blockBits n
  positionBits := S.positionBits n
  indexBits := S.positionBits n 0
  selected j := ⟨0, j⟩
  selected_injective _ _ eq := eq_of_heq (Sigma.mk.inj eq).2
  selected_mem _ := mem_insert_self ..

theorem room (n : ℕ) (p : Fin 3) : n ≤ Nat.card ((S.layout n).Vertex p) :=
  le_card_vertices (rpow_le_two_pow_bitsFor ..) (by simpa [positionBits] using rpow_le_two_pow_bitsFor (S.a p) n)

private theorem bounds (p : Fin 3) : (0 : ℝ) < S.a p ∧ S.a p ≤ (1 : ℝ) := by exact_mod_cast And.intro (S.pos p) (S.le_one p)

/-! ## The sums as diagonal entries -/

section
variable {I J L R : Type} [Fintype J] [Fintype L] [Semiring R] (X : I → J → R) (Y : J → L → R) (Z : L → I → R) (i : I)

/-- The entry `(XYZ) i i`. -/
def diagonalEntry : R := ∑ l, product (X, Y) i l * Z l i

/-- It can be computed from `YZ` as well as from `XY`. -/
theorem diagonalEntry_eq : diagonalEntry X Y Z i = ∑ j, X i j * product (Y, Z) j i :=
  congrFun₂ (Matrix.mul_assoc (.of X) (.of Y) (.of Z)) i i

end

private theorem sum_index {R : Type} [Semiring R] (X : (S.layout n).Position 0 → (S.layout n).Position 1 → R)
    (Y : (S.layout n).Position 1 → (S.layout n).Position 2 → R) (Z : (S.layout n).Position 2 → (S.layout n).Position 0 → R) (i) :
    ∑ x with (S.layout n).index x = i, X (x 0) (x 1) * Y (x 1) (x 2) * Z (x 2) (x 0) = diagonalEntry X Y Z i := by
  simp only [diagonalEntry, product_apply, sum_mul, ← sum_product']
  refine sum_bij' (fun x _ => (x 2, x 1)) (fun y _ => fun | 0 => i | 1 => y.2 | 2 => y.1) (by simp)
    (fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩) (fun x mem => ?_) (fun _ _ => rfl) fun x mem => ?_
  all_goals obtain rfl : x 0 = i := (mem_filter.1 mem).2
  exacts [funext fun | 0 | 1 | 2 => rfl, rfl]

/-- **Example 8.3.** -/
theorem sum_eq (T : ∀ f, (S.layout n).Table f) (i) :
    (S.layout n).sum T i = diagonalEntry (asMatrix (T 0) 0 1) (asMatrix (T 1) 1 2) (asMatrix (T 2) 2 0) i := by
  refine (sum_congr rfl fun x _ => ?_).trans (S.sum_index ..)
  rw [Fin.prod_univ_three, eq_asMatrix (T 0) 0 1 rfl, eq_asMatrix (T 1) 1 2 rfl, eq_asMatrix (T 2) 2 0 rfl]

/-- The matrix that the table `p` of `G` has between two of the blocks `b`. -/
abbrev between {R : Type} (G : (S.layout n).Input R) (b : ∀ p, (S.layout n).Block p) (p p' : Fin 3) (x : (S.layout n).Position p)
    (y : (S.layout n).Position p') : R :=
  asMatrix (G p) p p' (b p, x) (b p', y)

theorem crossTerm_eq (G : (S.layout n).Input (𝕂 (S.positionBits n 0))) (b i) :
    (∀ U, (S.layout n).crossTerm 0 U G b i = diagonalEntry (asMatrix U 0 1) (S.between G b 1 2) (S.between G b 2 0) i) ∧
    (∀ U, (S.layout n).crossTerm 1 U G b i = diagonalEntry (S.between G b 0 1) (asMatrix U 1 2) (S.between G b 2 0) i) ∧
    ∀ U, (S.layout n).crossTerm 2 U G b i = diagonalEntry (S.between G b 0 1) (S.between G b 1 2) (asMatrix U 2 0) i := by
  have entry (p p' : Fin 3) (next : p + 1 = p') (x : ∀ p, (S.layout n).Position p) :
      S.between G b p p' (x p) (x p') = G p fun r => (b r, x r) :=
    (eq_asMatrix (G p) p p' (next ▸ rfl) fun r => (b r, x r)).symm
  refine ⟨fun U => ?_, fun U => ?_, fun U => ?_⟩ <;> refine (sum_congr rfl fun x _ => ?_).trans (S.sum_index ..) <;>
    rw [prod_filter, Fin.prod_univ_three] <;> simp only [ne_eq, Fin.reduceEq, ite_not, ite_true, ite_false]
  · rw [eq_asMatrix U 0 1 rfl, entry 1 2 rfl, entry 2 0 rfl]
    ring
  · rw [entry 0 1 rfl, eq_asMatrix U 1 2 rfl, entry 2 0 rfl]
    ring
  · rw [entry 0 1 rfl, entry 1 2 rfl, eq_asMatrix U 2 0 rfl]
    ring

/-! ## The two costs -/

section
variable [h : Dimensions S.layout q ν]
include h

/-- **Lemma 9.1(a).** Multiply the given rows of `X` by `Y`, and take inner products with the columns of `Z`. -/
theorem evaluation (flat : Multiplies m (S.a 0 / 2) (S.a 1) (S.a 2) ν) :
    Computes m ν fun n (p : (∀ f, (S.layout n).Table f) × (Place (S.positionBits n 0) → Str (S.positionBits n 0))) π =>
      (S.layout n).sum p.1 (p.2 π) := by
  have := flat.sizes
  have := S.bounds 0
  have := S.bounds 1
  have rows := (flat.field (S.positionBits · 0) (fun n => Place (S.positionBits n 0)) (fun n => Str (S.positionBits n 1))
    fun n => Str (S.positionBits n 2)).call (a := ν)
      fun n (p : (∀ f, (S.layout n).Table f) × (Place (S.positionBits n 0) → Str (S.positionBits n 0))) =>
        (fun π => asMatrix (p.1 0) 0 1 (p.2 π), asMatrix (p.1 1) 1 2)
  exact (rows.step fun n p XY π => ∑ l, XY π l * asMatrix (p.1 2) 2 0 l (p.2 π)).congr fun n p => funext fun _ => S.sum_eq ..

/-- **Lemma 9.1(b).** One product combines a mask with all the blocks of a table next to it. -/
theorem masking (first : Multiplies m (S.a 0) (S.a 1) (2 - S.a 1) γ) (second : Multiplies m (S.a 1) (S.a 2) (2 - S.a 2) γ)
    (third : Multiplies m (2 - S.a 2) (S.a 2) (S.a 0) γ) (entries : S.a 0 + S.a 1 ≤ ν ∧ S.a 0 + S.a 2 ≤ ν) (inputs : q + ν ≤ γ) :
    ∀ f, Computes m γ fun n (p : (S.layout n).Table f × (S.layout n).Input (𝕂 (S.positionBits n 0))) =>
      (S.layout n).crossTerm f p.1 p.2 := by
  have := (h.tuples).nonneg
  have := (h.indexBits).nonneg
  have := S.bounds 1
  have := S.bounds 2
  let Given (f n) := (S.layout n).Table f × (S.layout n).Input (𝕂 (S.positionBits n 0))
  intro
  | 0 =>
    have shared := (first.field (S.positionBits · 0) (fun n => (S.layout n).Position 0) (fun n => (S.layout n).Position 1)
      fun n => (S.layout n).Block 1 × (S.layout n).Vertex 2).call (a := γ) fun n (p : Given 0 n) =>
        (asMatrix p.1 0 1, fun j v => asMatrix (p.2 1) 1 2 (v.1, j) v.2)
    exact (shared.step fun n p UY b i => ∑ l, UY i (b 1, b 2, l) * S.between p.2 b 2 0 l i).congr
      fun n p => funext₂ fun b i => (S.crossTerm_eq p.2 b i).1 p.1
  | 1 =>
    have shared := (second.field (S.positionBits · 0) (fun n => (S.layout n).Position 1) (fun n => (S.layout n).Position 2)
      fun n => (S.layout n).Block 2 × (S.layout n).Vertex 0).call (a := γ) fun n (p : Given 1 n) =>
        (asMatrix p.1 1 2, fun l v => asMatrix (p.2 2) 2 0 (v.1, l) v.2)
    exact (shared.step fun n p UZ b i => ∑ j, S.between p.2 b 0 1 i j * UZ j (b 2, b 0, i)).congr
      fun n p => funext₂ fun b i => ((S.crossTerm_eq p.2 b i).2.1 p.1).trans (diagonalEntry_eq ..)
  | 2 =>
    have shared := (third.field (S.positionBits · 0) (fun n => (S.layout n).Block 2 × (S.layout n).Vertex 1)
      (fun n => (S.layout n).Position 2) fun n => (S.layout n).Position 0).call (a := γ) fun n (p : Given 2 n) =>
        (fun v l => asMatrix (p.2 1) 1 2 v.2 (v.1, l), asMatrix p.1 2 0)
    exact (shared.step fun n p YU b i => ∑ j, S.between p.2 b 0 1 i j * YU (b 2, b 1, j) i).congr
      fun n p => funext₂ fun b i => ((S.crossTerm_eq p.2 b i).2.2 p.1).trans (diagonalEntry_eq ..)

end

/-- The exponents of the layout are those of four products. -/
theorem hasExponents (flat : Multiplies m (S.a 0 / 2) (S.a 1) (S.a 2) ν) (first : Multiplies m (S.a 0) (S.a 1) (2 - S.a 1) γ)
    (second : Multiplies m (S.a 1) (S.a 2) (2 - S.a 2) γ) (third : Multiplies m (2 - S.a 2) (S.a 2) (S.a 0) γ)
    (blocks : 3 - (S.a 0 + S.a 1 + S.a 2) ≤ q) (entries : S.a 0 + S.a 1 ≤ ν ∧ S.a 0 + S.a 2 ≤ ν) (inputs : q + ν ≤ γ) :
    HasExponents m S.layout q ν γ := by
  have indexBits := (inferInstance : Width (S.positionBits · 0) (S.a 0)).polyTime
  have dimensions : Dimensions S.layout q ν := by
    refine .of_widths (β := (1 - S.a ·)) (α := (S.a ·)) inferInstance inferInstance
      (by dsimp only [layout]; polytime) ?_ fun f => ?_
    · rw [Fin.sum_univ_three]
      linarith
    · fin_cases f <;> simp <;> linarith [flat.sizes]
  exact { dimensions with
    indices := ⟨S.a 0, (S.bounds 0).1, .of_forall (rpow_le_two_pow_bitsFor _)⟩
    evaluation := (S.evaluation flat).samples.implemented
    masking f := (S.masking first second third entries inputs f).samples.implemented }

end BlockSizes
end TriangleKeys
