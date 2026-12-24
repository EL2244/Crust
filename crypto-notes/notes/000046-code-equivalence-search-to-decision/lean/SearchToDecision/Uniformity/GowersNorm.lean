import SearchToDecision.Analysis.Gowers

/-!
# More properties of the Gowers norm (Lemma 11.1(ii) to (iv))

Subtracting the mean makes the Gowers norm smallest, homomorphisms onto the group preserve it, and passing to a subgroup raises it
by at most a power of the index.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

/-- The mean of a nonnegative function on a subset exceeds its overall mean by at most the ratio of their sizes. -/
theorem mean_injective_le {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {e : Ω' → Ω} (injective : e.Injective)
    {J : ℝ} (index : Nat.card Ω = J * Nat.card Ω') (f : Ω → ℝ) (nonneg : ∀ x, 0 ≤ f x) : 𝔼 x, f (e x) ≤ J * 𝔼 x, f x := by
  classical
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite Ω'
  simp only [Nat.card_eq_fintype_card] at index
  have nonzero : J ≠ 0 := left_ne_zero_of_mul (index ▸ Nat.cast_ne_zero.2 Fintype.card_ne_zero : J * (card Ω' : ℝ) ≠ 0)
  rw [ex_unif, ex_unif, index, ← mul_div_assoc, mul_div_mul_left _ _ nonzero, ← Finset.sum_image (f := f) injective.injOn]
  grw [Finset.sum_le_univ_sum_of_nonneg nonneg]

section
variable {G H : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H] (φ : G → ℝ)

theorem gowers_nonneg : 0 ≤ gowers φ := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _

/-- **Lemma 11.1(ii).** Adding a constant to a function of mean zero does not lower its Gowers norm. -/
theorem gowers_le_add_const (centered : 𝔼 x, φ x = 0) (c : ℝ) : gowers φ ≤ gowers fun x => φ x + c := by
  have shifted (y y' : G) : 𝔼 x : G, (φ (x + y) + c) * (φ (x + y') + c) = (𝔼 x : G, φ (x + y) * φ (x + y')) + c ^ 2 := by
    simp only [add_mul, mul_add, Law.ex_add, Law.ex_const_mul, Law.ex_mul_const, mean_add_right _ φ, centered, Law.ex_const]
    ring
  have cross (y : G) : 𝔼 y' : G, 𝔼 x : G, φ (x + y) * φ (x + y') = 0 := by
    rw [Law.ex_comm]
    simp only [Law.ex_const_mul, mean_add_left _ φ, centered, mul_zero, Law.ex_const]
  refine Law.ex_mono _ fun y => ?_
  simp only [shifted, add_sq, Law.ex_add, Law.ex_mul_const, Law.ex_const_mul, cross, Law.ex_const]
  linarith [sq_nonneg (c ^ 2)]

/-- **Lemma 11.1(iii)**, for quotients. -/
theorem gowers_surjective (e : H → G) (add : ∀ x y, e (x + y) = e x + e y) (onto : e.Surjective) :
    (gowers fun x => φ (e x)) = gowers φ := by
  have change (f : G → ℝ) : (unif G).ex f = 𝔼 x, f (e x) := (mean_surjective e add onto f).symm
  simp only [gowers, change, add]

/-- The mean of the product over the corners of a rectangle is a mean of squares in two ways. -/
theorem mean_rectangle_comm {α β : Type} (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    (ν.ex fun y => ν.ex fun y' => (μ.ex fun x => f x y * f x y') ^ 2) =
      μ.ex fun x => μ.ex fun x' => (ν.ex fun y => f x y * f x' y) ^ 2 := by
  simp only [sq, ← Law.ex_prod_mul, Law.ex_prod, Law.ex_comm ν μ]
  exact μ.ex_congr fun _ => μ.ex_congr fun _ => ν.ex_congr fun _ => ν.ex_congr fun _ => mul_mul_mul_comm ..

/-- **Lemma 11.1(iii)**, for a subgroup of index `J`. -/
theorem gowers_injective_le (e : H → G) (add : ∀ x y, e (x + y) = e x + e y) (injective : e.Injective) {J : ℕ}
    (index : Nat.card G = J * Nat.card H) : (gowers fun x => φ (e x)) ≤ J ^ 4 * gowers φ := by
  have enlarge (f : G → G → ℝ) : 𝔼 y, 𝔼 y', f (e y) (e y') ^ 2 ≤ J ^ 2 * 𝔼 y, 𝔼 y', f y y' ^ 2 := by
    have pairs := mean_injective_le (injective.prodMap injective) (J := J ^ 2)
      (by simp only [Nat.card_prod, index, Nat.cast_mul]; ring) (fun y => f y.1 y.2 ^ 2) fun _ => sq_nonneg _
    rwa [ex_unif_pair, ex_unif_pair] at pairs
  calc (gowers fun x => φ (e x))
      ≤ J ^ 2 * 𝔼 y : G, 𝔼 y' : G, (𝔼 x : H, φ (e x + y) * φ (e x + y')) ^ 2 := by
        simpa only [gowers, add] using enlarge fun y y' => 𝔼 x : H, φ (e x + y) * φ (e x + y')
    _ ≤ J ^ 2 * (J ^ 2 * 𝔼 x : G, 𝔼 x' : G, (𝔼 y : G, φ (x + y) * φ (x' + y)) ^ 2) := by
        grw [mean_rectangle_comm (unif H) (unif G) fun x y => φ (e x + y), enlarge fun x x' => 𝔼 y : G, φ (x + y) * φ (x' + y)]
    _ = J ^ 4 * gowers φ := by
        rw [gowers, mean_rectangle_comm (unif G) (unif G) fun x y => φ (x + y), ← mul_assoc, ← pow_add]

end

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] (m : ℕ) (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F)

/-- **Lemma 11.1(iv)**, for row operations. -/
theorem localGowers_unit_mul [DecidableEq ρ] {S : Matrix ρ ρ F} (unit : IsUnit S) :
    localGowers m (fun Z => f (S * Z)) Y = localGowers m f (S * Y) := by
  obtain ⟨U, inverse⟩ := unit.exists_right_inv
  refine .trans ?_ (gowers_surjective _ (fun x : Matrix ρ (Fin m) F × Matrix (Fin m) ι F => (S * x.1, x.2))
    (fun _ _ => Prod.ext (Matrix.mul_add ..) rfl) fun x => ⟨(U * x.1, x.2), by simp [← Matrix.mul_assoc, inverse]⟩)
  simp only [localGowers, T_unit_mul m f Y unit, Matrix.mul_add, Matrix.mul_assoc]

/-- **Lemma 11.1(iv)**, for column operations. -/
theorem localGowers_mul_unit [DecidableEq ι] {S : Matrix ι ι F} (unit : IsUnit S) :
    localGowers m (fun Z => f (Z * S)) Y = localGowers m f (Y * S) := by
  obtain ⟨U, inverse⟩ := unit.exists_left_inv
  refine .trans ?_ (gowers_surjective _ (fun x : Matrix ρ (Fin m) F × Matrix (Fin m) ι F => (x.1, x.2 * S))
    (fun _ _ => Prod.ext rfl (Matrix.add_mul ..)) fun x => ⟨(x.1, x.2 * U), by simp [Matrix.mul_assoc, inverse]⟩)
  simp only [localGowers, T_mul_unit m f Y unit, Matrix.add_mul, Matrix.mul_assoc]

end SearchToDecision
