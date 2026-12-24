import TriangleKeys.Cost.Samples

/-! # The cost of a matrix product of a given shape (Section 7) -/

noncomputable section
namespace TriangleKeys

/-- The product of two matrices, given as tables. -/
def product {I J L R : Type} [Fintype J] [Semiring R] (p : (I → J → R) × (J → L → R)) : I → L → R :=
  Matrix.of.symm (Matrix.of p.1 * Matrix.of p.2)

theorem product_apply {I J L R : Type} [Fintype J] [Semiring R] (p : (I → J → R) × (J → L → R)) (i : I) (l : L) :
    product p i l = ∑ j, p.1 i j * p.2 j l :=
  rfl

/-- Over the field with two elements, a product with rows `I n`, summation over `J n` and columns `L n` costs `Õ(n ^ w)`. -/
abbrev HasProduct (m : Model) (w : ℝ) (I J L : ℕ → Type) [∀ n, Written (I n)] [∀ n, Fintype (I n)] [∀ n, Written (J n)]
    [∀ n, Fintype (J n)] [∀ n, Written (L n)] [∀ n, Fintype (L n)] : Prop :=
  Computes m w fun n => product (I := I n) (J := J n) (L := L n) (R := F2)

/-- In the model, every product of *shape* `(a, b, c)` costs `Õ(n ^ w)`. This cost covers the three matrices. -/
structure Multiplies (m : Model) (a b c w : ℝ) : Prop where
  nonneg : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  sizes : a + b ≤ w ∧ b + c ≤ w ∧ a + c ≤ w
  hasProduct : ∀ {I J L : ℕ → Type} [∀ n, Written (I n)] [∀ n, Fintype (I n)] [∀ n, Written (J n)] [∀ n, Fintype (J n)]
    [∀ n, Written (L n)] [∀ n, Fintype (L n)], Index I a → Index J b → Index L c → HasProduct m w I J L

theorem Multiplies.mono {m : Model} {a b c w w' : ℝ} (h : Multiplies m a b c w) (le : w ≤ w') : Multiplies m a b c w' :=
  ⟨h.nonneg, h.sizes.imp le.trans' (.imp le.trans' le.trans'), fun rows summands columns =>
    Computes.mono (h.hasProduct rows summands columns) le⟩

/-- A smaller shape costs no more. -/
theorem Multiplies.shrink {m : Model} {a b c a' b' c' w : ℝ} (h : Multiplies m a b c w) (nonneg : 0 ≤ a' ∧ 0 ≤ b' ∧ 0 ≤ c')
    (le : a' ≤ a ∧ b' ≤ b ∧ c' ≤ c) : Multiplies m a' b' c' w :=
  ⟨nonneg, by obtain ⟨_, _, _⟩ := h.sizes; obtain ⟨_, _, _⟩ := le; exponents, fun rows summands columns =>
    h.hasProduct (rows.mono le.1) (summands.mono le.2.1) (columns.mono le.2.2)⟩

end TriangleKeys
