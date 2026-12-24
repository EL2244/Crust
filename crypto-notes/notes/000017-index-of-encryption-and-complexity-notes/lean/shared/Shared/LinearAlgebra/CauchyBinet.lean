import Shared.LinearAlgebra.Determinant

/-! # The Cauchy-Binet formula -/

open Finset Equiv Function

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]

/-- The determinant of a product, expanded by multilinearity. -/
theorem det_mul_eq_sum_fun (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ f : m → n, (A.submatrix id f).det * ∏ j, B (f j) j := by
  simp only [det_apply', mul_apply, Fintype.prod_sum, prod_mul_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact sum_comm

private theorem sum_perm_eq (A : Matrix m n R) (B : Matrix n m R) (f : m → n) :
    ∑ σ : Perm m, (A.submatrix id (f ∘ σ)).det * ∏ j, B (f (σ j)) j =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  rw [det_apply' (B.submatrix f id), Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, ← mul_assoc, ← det_permute']
  rfl

/-- Cauchy-Binet as a sum over all tuples of columns, in which each set of columns occurs `m!` times. -/
theorem factorial_mul_det_mul (A : Matrix m n R) (B : Matrix n m R) :
    (Fintype.card m).factorial * (A * B).det = ∑ f : m → n, (A.submatrix id f).det * (B.submatrix f id).det := by
  simp only [← sum_perm_eq]
  rw [sum_comm, ← Fintype.card_perm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun σ _ => ?_
  rw [det_mul_eq_sum_fun]
  exact (Fintype.sum_equiv (arrowCongr σ.symm (.refl n)) _ _ fun _ => rfl).symm

/-- The **Cauchy-Binet formula**. Here `g s` lists the elements of the set `s`, in any order. -/
theorem det_mul_eq_sum_subsets [DecidableEq n] (A : Matrix m n R) (B : Matrix n m R)
    (g : {s : Finset n // #s = Fintype.card m} → m → n) (hg : ∀ s, univ.image (g s) = s.1) :
    (A * B).det = ∑ s, (A.submatrix id (g s)).det * (B.submatrix (g s) id).det := by
  have inj (s) : Injective (g s) := fun i j =>
    card_image_iff.1 (show #(univ.image (g s)) = #(univ : Finset m) by rw [hg, s.2, card_univ]) (mem_univ i) (mem_univ j)
  have range (s) (σ : Perm m) : univ.image (g s ∘ σ) = s.1 := by
    rw [← image_image, image_univ_of_surjective σ.surjective, hg]
  simp only [← sum_perm_eq]
  rw [det_mul_eq_sum_fun, ← Fintype.sum_prod_type']
  -- An injective tuple is a set of columns together with an order, and the other tuples contribute nothing.
  refine (Fintype.sum_of_injective (fun p : _ × Perm m => g p.1 ∘ p.2) ?_ _ _ (fun f hf => ?_) fun _ => rfl).symm
  · rintro ⟨s, σ⟩ ⟨t, τ⟩ (e : g s ∘ σ = g t ∘ τ)
    obtain rfl : s = t := Subtype.ext (by rw [← range s σ, e, range])
    exact congrArg _ (Equiv.ext fun i => inj s (congrFun e i))
  · refine mul_eq_zero_of_left (det_submatrix_eq_zero_of_not_injective_col A fun hinj => hf ?_) _
    obtain ⟨s, hs⟩ : ∃ s : {s : Finset n // #s = Fintype.card m}, s.1 = univ.image f :=
      ⟨⟨_, card_image_of_injective _ hinj⟩, rfl⟩
    have (i : m) : ∃ j, g s j = f i := by
      have : f i ∈ univ.image (g s) := by rw [hg, hs]; exact mem_image_of_mem f (mem_univ i)
      simpa using this
    choose σ hσ using this
    have bij : Bijective σ := Finite.injective_iff_bijective.1 fun i j e => hinj (by rw [← hσ, ← hσ, e])
    exact ⟨(s, ofBijective σ bij), funext hσ⟩

/-- The **Cauchy-Binet formula**, with each set of columns in increasing order. -/
theorem cauchyBinet [LinearOrder n] {k : ℕ} (A : Matrix (Fin k) n R) (B : Matrix n (Fin k) R) :
    (A * B).det = ∑ s : {s : Finset n // #s = k},
      (A.submatrix id (s.1.orderEmbOfFin s.2)).det * (B.submatrix (s.1.orderEmbOfFin s.2) id).det := by
  rw [det_mul_eq_sum_subsets A B (fun s => s.1.orderEmbOfFin (s.2.trans (Fintype.card_fin k)))
    fun s => coe_injective (by simp)]
  exact Fintype.sum_equiv (subtypeEquivRight fun s => by rw [Fintype.card_fin]) _ _ fun _ => rfl

end Matrix
