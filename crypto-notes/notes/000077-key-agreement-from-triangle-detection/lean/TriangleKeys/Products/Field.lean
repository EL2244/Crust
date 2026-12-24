import TriangleKeys.Products.Shapes
import TriangleKeys.Protocol.Field

/-! # Products over the field of the values -/

namespace TriangleKeys
open Finset
set_option synthInstance.maxSize 1024

variable {m : Model} {a b c a' b' c' d w : ℝ}

@[locality] private theorem Local.fromCoefficients {X : ℕ → Type} [∀ n, Written (X n)] {ℓ : ℕ → ℕ}
    {f : ∀ n, X n → Str (2 * halfDegree (ℓ n))} (h : Local b f) : Local b fun n x => (𝕂.basis (ℓ n)).equivFun.symm (f n x) :=
  of_coefficients (h.congr fun _ _ => by rw [𝕂.coefficients_eq, LinearEquiv.apply_symm_apply])

/-- **Section 9.2.** A product over `𝕂` reduces to `κ ^ 2` products of the same dimensions over the field with two elements,
one for each pair of coefficients. -/
theorem Multiplies.field (h : Multiplies m a b c w) (ℓ : ℕ → ℕ) (I J L : ℕ → Type) [∀ n, Written (I n)] [∀ n, Fintype (I n)]
    [∀ n, Written (J n)] [∀ n, Fintype (J n)] [∀ n, Written (L n)] [∀ n, Fintype (L n)] [Width ℓ d] [Index I a']
    [Index J b'] [Index L c'] (le : a' ≤ a ∧ b' ≤ b ∧ c' ≤ c := by exponents) :
    Computes m w fun n => product (I := I n) (J := J n) (L := L n) (R := 𝕂 (ℓ n)) := by
  have sizes := h.sizes
  have one : HasProduct m w I J L := h.hasProduct (.mono ‹_› le.1) (.mono ‹_› le.2.1) (.mono ‹_› le.2.2)
  have all := Computes.each (a := w) one fun n (p : (I n → J n → 𝕂 (ℓ n)) × (J n → L n → 𝕂 (ℓ n)))
      (e : Fin (2 * halfDegree (ℓ n)) × Fin (2 * halfDegree (ℓ n))) =>
    (fun i j => (p.1 i j).coefficients e.1, fun j l => (p.2 j l).coefficients e.2)
  refine (all.step fun n _ products i l => (𝕂.basis (ℓ n)).equivFun.symm fun k =>
    ∑ e, products e i l * if 𝕂.Occurs (halfDegree (ℓ n)) k (e.1.val + e.2.val) then 1 else 0).congr fun n p => ?_
  refine funext₂ fun i l => (LinearEquiv.eq_symm_apply _).2 (funext fun k => ?_)
  rw [product_apply, map_sum, Finset.sum_apply, ← 𝕂.coefficients_eq]
  simp only [product_apply, 𝕂.coefficients_mul, sum_mul]
  exact (sum_congr rfl fun _ _ => (Fintype.sum_prod_type' _).symm).trans sum_comm

end TriangleKeys
