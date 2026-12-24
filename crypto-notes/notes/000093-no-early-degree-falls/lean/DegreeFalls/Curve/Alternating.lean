import DegreeFalls.Curve.Vandermonde
import Shared.LinearAlgebra.Permanent

/-!
# From ordered variables to alternating polynomials (Section 6.3, Step 4)

The interpolation problem of Section 6.2 is about arbitrary polynomials, but the dual of the exterior algebra consists
of alternating ones. To solve the problem for an alternating polynomial, divide it by the Vandermonde product and solve
it for the symmetric quotient. Then multiply the solution by the staircase `(s₂ - ξ) (s₃ - ξ)² ⋯`, where `ξ` is the
value of `s₁` from which we extend, and add up all its permutations. For a symmetric polynomial this restores the
Vandermonde product, although the characteristic is `2`.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset MvPolynomial

variable {K : Type} [Field K] {k d e : Colour → ℕ} {Z : Colour → Finset K} {P : Finset K}

/-- What `exists_extension` concludes, for polynomials of degree at most `e v` in each variable `v`: one that vanishes
on the loci `L` within the hyperplane `v₀ = ξ` agrees there with one that vanishes on all of `L`. -/
def ExtendsFrom {V : Type} (L : Set (V → K)) (e : V → ℕ) (v₀ : V) (ξ : K) : Prop :=
  ∀ Ψ : MvPolynomial V K, (∀ v, degreeOf v Ψ ≤ e v) → (∀ η ∈ L, η v₀ = ξ → eval η Ψ = 0) →
    ∃ F : MvPolynomial V K, (∀ v, degreeOf v F ≤ e v) ∧ (∀ η ∈ L, eval η F = 0) ∧
      ∀ η : V → K, η v₀ = ξ → eval η F = eval η Ψ

/-! ## Permutations -/

/-- Permutes the values within each colour. -/
def permute (σ : ∀ χ, Equiv.Perm (Fin (d χ))) (η : Coloured d → K) : Coloured d → K := fun v => η ⟨v.1, σ v.1 v.2⟩

/-- The sum of all permutations of `G`. In characteristic `2` it is alternating. -/
def alternate (G : MvPolynomial (Coloured d) K) (η : Coloured d → K) : K := ∑ σ, eval (permute σ η) G

omit [Field K] in
theorem permute_symm (σ : ∀ χ, Equiv.Perm (Fin (d χ))) (η : Coloured d → K) (v : Coloured d) :
    permute σ η ⟨v.1, (σ v.1).symm v.2⟩ = η v := by
  simp [permute]

theorem permute_mem_loci (σ : ∀ χ, Equiv.Perm (Fin (d χ))) {η : Coloured d → K} (h : η ∈ loci k Sigma.fst P) :
    permute σ η ∈ loci k Sigma.fst P := by
  obtain ⟨v, v', ne, p, hp, hv, hv'⟩ := h
  exact ⟨⟨v.1, (σ v.1).symm v.2⟩, ⟨v'.1, (σ v'.1).symm v'.2⟩, ne, p, hp, (permute_symm σ η v).trans hv,
    (permute_symm σ η v').trans hv'⟩

theorem alternate_permute (G : MvPolynomial (Coloured d) K) (σ : ∀ χ, Equiv.Perm (Fin (d χ))) (η : Coloured d → K) :
    alternate G (permute σ η) = alternate G η :=
  Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

/-! ## The staircase -/

/-- The staircase. In the `j`-th variable of each colour, counting from `0`, it vanishes `j` times at `ξ` and once at
each forbidden value. -/
def staircase (Z : Colour → Finset K) (ξ : K) : MvPolynomial (Coloured d) K :=
  ∏ v : Coloured d, (X v - C ξ) ^ v.2.val * ∏ t ∈ Z v.1, (X v - C t)

theorem eval_staircase (ξ : K) (η : Coloured d → K) :
    eval η (staircase Z ξ) = ∏ v, (η v - ξ) ^ v.2.val * ∏ t ∈ Z v.1, (η v - t) := by
  simp only [staircase, map_prod, map_mul, map_pow, map_sub, eval_X, eval_C]

theorem degreeOf_staircase_le (ξ : K) (v : Coloured d) : degreeOf v (staircase Z ξ) ≤ v.2.val + #(Z v.1) := by
  have linear (v' : Coloured d) (t : K) : degreeOf v (X v' - C t) ≤ if v = v' then 1 else 0 :=
    (degreeOf_sub_le _ _ _).trans (max_le (degreeOf_X_le v v') (by simp))
  calc degreeOf v (staircase Z ξ)
      ≤ ∑ v' : Coloured d, (v'.2.val * (if v = v' then 1 else 0) + ∑ _ ∈ Z v'.1, if v = v' then 1 else 0) :=
        (degreeOf_prod_le _ _ _).trans <| sum_le_sum fun v' _ => (degreeOf_mul_le _ _ _).trans <| add_le_add
          ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (linear v' ξ)))
          ((degreeOf_prod_le _ _ _).trans (sum_le_sum fun t _ => linear v' t))
    _ = v.2.val + #(Z v.1) := by
        rw [sum_eq_single_of_mem v (mem_univ v) fun v' _ ne => by simp [ne.symm]]
        simp

variable [CharP K 2]

/-- The permutations of the staircase add up to the Vandermonde product, because in characteristic `2` the permanent of
a Vandermonde matrix is its determinant. -/
theorem alternate_staircase (ξ : K) (η : Coloured d → K) : alternate (staircase Z ξ) η = vandermonde Z η := by
  have oneColour {n : ℕ} (s : Fin n → K) (L : K → K) :
      ∑ τ : Equiv.Perm (Fin n), ∏ j, (s (τ j) - ξ) ^ j.val * L (s (τ j)) =
        ∏ i, (∏ j ∈ Ioi i, (s i - s j)) * L (s i) := by
    have det := (Matrix.permanent_eq_det CharTwo.two_eq_zero _).trans (Matrix.det_vandermonde_sub s ξ)
    have symmetric (τ : Equiv.Perm (Fin n)) : ∏ j, L (s (τ j)) = ∏ j, L (s j) := Equiv.prod_comp τ fun j => L (s j)
    simp only [Matrix.permanent, Matrix.vandermonde_apply, Matrix.det_vandermonde] at det
    simp only [prod_mul_distrib, symmetric, ← sum_mul, det]
    simp only [CharTwo.sub_eq_add, add_comm]
  simp only [alternate, eval_staircase, vandermonde, Fintype.prod_sigma, permute]
  exact (Fintype.prod_sum fun χ (τ : Equiv.Perm (Fin (d χ))) =>
    ∏ j, (η ⟨χ, τ j⟩ - ξ) ^ j.val * ∏ t ∈ Z χ, (η ⟨χ, τ j⟩ - t)).symm.trans <|
      prod_congr rfl fun χ _ => oneColour (fun j => η ⟨χ, j⟩) fun s => ∏ t ∈ Z χ, (s - t)

/-! ## Extending alternating polynomials -/

variable [Infinite K] {Φ : MvPolynomial (Coloured d) K}

/-- The quotient of a symmetric polynomial by the Vandermonde product is symmetric. -/
theorem eval_permute_of_vandermonde_mul (σ : ∀ χ, Equiv.Perm (Fin (d χ)))
    (symmetric : ∀ η, eval (permute σ η) (vandermonde Z X * Φ) = eval η (vandermonde Z X * Φ)) (η : Coloured d → K) :
    eval (permute σ η) Φ = eval η Φ := by
  have difference (η : Coloured d → K) :
      eval η (rename (fun v : Coloured d => (⟨v.1, σ v.1 v.2⟩ : Coloured d)) Φ - Φ) =
        eval (permute σ η) Φ - eval η Φ := by
    rw [map_sub, eval_rename]
    rfl
  rw [← sub_eq_zero, ← difference]
  refine eval_eq_zero_of_vandermonde_mul (Z := Z) ∅ η (by simp) (by simp) fun η _ => ?_
  have := symmetric η
  rwa [map_mul, map_mul, eval_vandermonde, eval_vandermonde, ← alternate_staircase 0, alternate_permute,
    alternate_staircase, ← sub_eq_zero, ← mul_sub, ← difference] at this

/-- **The interpolation problem for alternating polynomials.** Let `Φ` be alternating and vanish at the forbidden
values, and let it vanish on the loci within the hyperplane `v₀ = ξ`. Then it agrees on this hyperplane with a
polynomial of the same kind that vanishes on all the loci. -/
theorem ExtendsFrom.alternating {v₀ : Coloured d} {ξ : K} (ordered : ExtendsFrom (loci k Sigma.fst P) (e ·.1) v₀ ξ)
    (first : v₀.2.val = 0) (allowed : ξ ∉ Z v₀.1 ∧ ∀ p ∈ P, ∀ χ, phi k χ p ∉ Z χ) (new : ∀ p ∈ P, phi k v₀.1 p ≠ ξ)
    (deg : ∀ v, degreeOf v Φ < e v.1 + d v.1 + #(Z v.1)) (symmetric : ∀ σ η, eval (permute σ η) Φ = eval η Φ)
    (alternating : ∀ η : Coloured d → K, vandermonde Z η = 0 → eval η Φ = 0)
    (vanishes : ∀ η ∈ loci k Sigma.fst P, η v₀ = ξ → eval η Φ = 0) :
    ∃ G : MvPolynomial (Coloured d) K, (∀ v, degreeOf v G < e v.1 + d v.1 + #(Z v.1)) ∧
      (∀ η v, η v ∈ Z v.1 → alternate G η = 0) ∧ (∀ η ∈ loci k Sigma.fst P, alternate G η = 0) ∧
      ∀ η, η v₀ = ξ → alternate G η = eval η Φ := by
  obtain ⟨Θ, rfl⟩ := vandermonde_dvd alternating
  -- The quotient vanishes on the same loci, because the Vandermonde product vanishes on none of them identically.
  obtain ⟨F, degF, zero, agrees⟩ := ordered Θ (fun v => degreeOf_le_of_vandermonde_mul (deg v)) <| by
    rintro η ⟨v, v', ne, p, hp, hv, hv'⟩ h₀
    have := allowed.2 p hp
    have := new p hp
    refine eval_eq_zero_of_vandermonde_mul (Z := Z) {v₀, v, v'} η (by grind) (by grind) fun η' h => ?_
    rw [← eval_vandermonde, ← map_mul]
    exact vanishes η' ⟨v, v', ne, p, hp, (h v (by simp)).trans hv, (h v' (by simp)).trans hv'⟩
      ((h v₀ (by simp)).trans h₀)
  refine ⟨staircase Z ξ * F, fun v => ?_, fun η v hv => ?_, fun η hη => ?_, fun η h₀ => ?_⟩
  · have : _ ≤ _ + e v.1 := (degreeOf_mul_le v _ _).trans (add_le_add (degreeOf_staircase_le (Z := Z) ξ v) (degF v))
    omega
  · refine sum_eq_zero fun σ _ => ?_
    rw [map_mul, eval_staircase, prod_eq_zero (mem_univ ⟨v.1, (σ v.1).symm v.2⟩), zero_mul]
    exact mul_eq_zero_of_right _ (prod_eq_zero hv (by rw [permute_symm, sub_self]))
  · exact sum_eq_zero fun σ _ => by rw [map_mul, zero _ (permute_mem_loci σ hη), mul_zero]
  · rw [map_mul, eval_vandermonde, ← alternate_staircase ξ, alternate, alternate, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    -- The staircase vanishes unless the value `ξ` stays with `v₀`, and then `F` agrees with the symmetric `Θ`.
    have moved := (permute_symm σ η v₀).trans h₀
    by_cases stays : (σ v₀.1).symm v₀.2 = v₀.2
    · rw [stays] at moved
      rw [map_mul, agrees _ moved, eval_permute_of_vandermonde_mul σ (symmetric σ)]
    · rw [map_mul, eval_staircase, prod_eq_zero (mem_univ ⟨v₀.1, (σ v₀.1).symm v₀.2⟩), zero_mul, zero_mul]
      rw [moved, sub_self, zero_pow fun h => stays (Fin.ext (h.trans first.symm)), zero_mul]

end
end DegreeFalls.Curve
