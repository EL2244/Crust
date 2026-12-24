import Nechiporuk.RankBound
import Nechiporuk.Basic.Blocks
import Nechiporuk.Polynomials.Products

/-!
# When the products of a family span few dimensions

Where the paper builds a small program for a short block and applies the rank bound to it, we apply the count of monomials
directly.
-/

noncomputable section

namespace Nechiporuk

open Finset Real Submodule

variable {K A B X σ : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [Fintype σ] {F : X → A} {r : ℕ}

variable (K) in
/-- The logarithm of the dimension that the products of `r` members of a family span. -/
def productBits (F : X → A) (r : ℕ) : ℝ :=
  logb 2 (Module.finrank K (span K (Set.range fun y : Fin r → X => ∏ j, F (y j))))

theorem productBits_le_logb_card {M : Finset A} (h : ∀ y : Fin r → X, ∏ j, F (y j) ∈ span K (M : Set A)) :
    productBits K F r ≤ logb 2 #M :=
  logb_natCast_le_logb_natCast one_le_two (finrank_le_of_le_span (span_le.2 (Set.range_subset_iff.2 h))).2

theorem productBits_comp (φ : A →ₐ[K] B) (hφ : Function.Injective φ) : productBits K (φ ∘ F) r = productBits K F r := by
  rw [productBits, productBits, (equivMapOfInjective φ.toLinearMap hφ _).finrank_eq, map_span, ← Set.range_comp]
  exact congrArg (fun v : (Fin r → X) → B => logb 2 (Module.finrank K (span K (Set.range v))))
    (funext fun y => (map_prod φ _ _).symm)

/-- If the family lies in the span of `2^ℓ` elements, then each factor brings at most `ℓ` bits. -/
theorem productBits_le_mul {g : σ → A} {ℓ : ℕ} (card : Fintype.card σ = 2 ^ ℓ) (h : ∀ y, F y ∈ span K (Set.range g)) :
    productBits K F r ≤ ℓ * r := by
  classical
  refine (productBits_le_logb_card (M := univ.image fun s : Fin r → σ => ∏ j, g (s j)) fun y => ?_).trans ?_
  · simpa using prod_mem_span_prod fun j => h (y j)
  · exact_mod_cast logb_le_of_le_two_pow (n := ℓ * r) (card_image_le.trans (by simp [card, pow_mul]))

/-- If its members are forms of degree `d` in `N` elements, then `r` factors bring at most O(√(N d r)) bits. -/
theorem productBits_le_of_homogeneous [Nonempty σ] {g : σ → A} {d : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (h : ∀ y, F y ∈ homogeneous K g (fun _ => 1) d) : productBits K F r / √r ≤ 4 * √(Fintype.card σ * d) := by
  classical
  have N0 : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  have r0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have d0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have count := card_exponents_le (degree := fun _ : σ => 1) (n := r * d) (fun _ => le_rfl) (fun _ => card_le_univ _)
    (div_pos (mul_pos r0 d0) N0) (by rw [Nat.cast_mul, div_mul_cancel₀ _ N0.ne'])
  have spanned : productBits K F r ≤ logb 2 #(exponents (fun _ : σ => 1) (r * d)) := by
    refine (productBits_le_logb_card fun y => homogeneous_le_span (value := g) (fun _ => le_rfl) ?_).trans
      (logb_natCast_le_logb_natCast one_le_two card_image_le)
    simpa using prod_mem_homogeneous univ fun j => h (y j)
  rw [div_le_iff₀ (sqrt_pos.2 r0)]
  refine spanned.trans ?_
  generalize (Fintype.card σ : ℝ) = N at *
  generalize #(exponents (fun _ : σ => 1) (r * d)) = D at *
  obtain rfl | D0 := D.eq_zero_or_pos
  · rw [Nat.cast_zero, logb_zero]; positivity
  have constant : π * √(2 / 3) ≤ 4 * log 2 := by numerical
  have roots : N * √(2 * (r * d / N) / 3) = √(2 / 3) * (√(N * d) * √r) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    simp (disch := positivity) only [mul_pow, sq_sqrt]
    field_simp
  have logarithm := (log_le_iff_le_exp (Nat.cast_pos.2 D0)).2 count
  rw [mul_assoc, roots] at logarithm
  rw [logb, div_le_iff₀ (log_pos one_lt_two)]
  linarith [mul_le_mul_of_nonneg_right constant (by positivity : 0 ≤ √(N * d) * √r)]

theorem span_le_homogeneous (g : σ → A) : span K (Set.range g) ≤ homogeneous K g (fun _ => 1) 1 :=
  span_le.2 (Set.range_subset_iff.2 (value_mem_homogeneous (degree := fun _ => 1)))

/-- The case of degree one. -/
theorem productBits_le_sqrt {g : σ → A} {ℓ : ℕ} (card : Fintype.card σ = 2 ^ ℓ) (hr : 1 ≤ r)
    (h : ∀ y, F y ∈ span K (Set.range g)) : productBits K F r / √r ≤ 4 * √(2 ^ ℓ) := by
  have : Nonempty σ := Fintype.card_pos_iff.1 (card ▸ Nat.two_pow_pos ℓ)
  simpa [card] using productBits_le_of_homogeneous (g := g) le_rfl hr fun y => span_le_homogeneous g (h y)

end Nechiporuk
