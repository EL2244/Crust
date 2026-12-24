import DegreeFalls.Curve.Maps
import Shared.Algebra.MvPolynomial.Basic

/-!
# Dividing by the Vandermonde product

A polynomial that vanishes whenever two variables of one colour agree is divisible by the product of their differences.
We also allow a set `Z χ` of forbidden values for each colour `χ`, each of which contributes further linear factors.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset MvPolynomial

variable {K : Type} [Field K]

/-! ## Linear factors -/

section LinearFactors
variable {V ι : Type} {Φ : MvPolynomial V K}

private theorem X_ne_C (v : V) (t : K) : X v ≠ C t := fun h => by simpa using congrArg totalDegree h

/-- The variables and the constants are different polynomials. -/
private theorem injective_X_C : Function.Injective (Sum.elim X C : V ⊕ K → MvPolynomial V K) :=
  X_injective.sumElim (C_injective V K) X_ne_C

variable [DecidableEq V]

private theorem sub_dvd_sub_bind₁ (v : V) (r Φ : MvPolynomial V K) : X v - r ∣ Φ - bind₁ (Function.update X v r) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp => rw [map_mul]; exact dvd_mul_sub_mul hp (by by_cases h : i = v <;> simp [h])

/-- A polynomial that vanishes on distinct hyperplanes is divisible by the product of their equations. -/
private theorem prod_dvd_of_bind₁ (S : Finset ι) (v : ι → V) (r : ι → MvPolynomial V K)
    (vanishes : ∀ j ∈ S, bind₁ (Function.update X (v j) (r j)) Φ = 0)
    (distinct : ∀ j ∈ S, ∀ l ∈ S, bind₁ (Function.update X (v j) (r j)) (X (v l) - r l) = 0 → j = l) :
    ∏ j ∈ S, (X (v j) - r j) ∣ Φ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    obtain ⟨Θ, rfl⟩ := ih (fun l hl => vanishes l (mem_insert_of_mem hl))
      fun l hl l' hl' => distinct l (mem_insert_of_mem hl) l' (mem_insert_of_mem hl')
    have zero := vanishes j (mem_insert_self j S)
    rw [map_mul, map_prod, mul_eq_zero] at zero
    have divides := sub_dvd_sub_bind₁ (v j) (r j) Θ
    rw [zero.resolve_left (prod_ne_zero_iff.2 fun l hl h =>
      hj (distinct j (mem_insert_self j S) l (mem_insert_of_mem hl) h ▸ hl)), sub_zero] at divides
    rw [prod_insert hj, mul_comm]
    exact mul_dvd_mul_left _ divides

variable [Infinite K]

private theorem prod_differences_dvd (S : Finset V) (others : V → Finset V) (values : V → Finset K)
    (once : ∀ v ∈ S, ∀ v' ∈ S, v' ∈ others v → v ∉ others v')
    (vanishes : ∀ η : V → K, ∀ v ∈ S, (∃ v' ∈ others v, η v = η v') ∨ η v ∈ values v → eval η Φ = 0) :
    ∏ v ∈ S, ((∏ v' ∈ others v, (X v - X v')) * ∏ t ∈ values v, (X v - C t)) ∣ Φ := by
  classical
  suffices ∏ h ∈ S.sigma fun v => (others v).disjSum (values v), (X h.1 - Sum.elim X C h.2) ∣ Φ by
    simpa only [prod_sigma, prod_disjSum, Sum.elim_inl, Sum.elim_inr] using this
  refine prod_dvd_of_bind₁ _ _ _ ?_ ?_
  · rintro ⟨v, r⟩ h
    obtain ⟨hv, hr⟩ := mem_sigma.1 h
    refine MvPolynomial.funext fun η => ?_
    rw [eval_bind₁, map_zero]
    refine vanishes _ v hv ?_
    rcases r with v' | t
    · exact .inl ⟨v', by simpa using hr, by by_cases h : v' = v <;> simp [h]⟩
    · exact .inr (by simpa using hr)
  · rintro ⟨v, r⟩ h ⟨v', r'⟩ h' zero
    have substitute (a : V ⊕ K) : bind₁ (Function.update X v (Sum.elim X C r)) (Sum.elim X C a) =
        (Sum.elim X C (if a = .inl v then r else a) : MvPolynomial V K) := by
      rcases a with a | t
      · by_cases h : a = v <;> simp [h]
      · simp
    rw [map_sub, sub_eq_zero] at zero
    have same := injective_X_C ((substitute (.inl v')).symm.trans (zero.trans (substitute r')))
    simp only [mem_sigma, mem_disjSum] at h h'
    clear zero substitute vanishes
    grind

/-- A nonzero polynomial has no more roots in one variable than its degree. -/
private theorem card_le_degreeOf (nonzero : Φ ≠ 0) {v : V} {others : Finset V} {values : Finset K} (hv : v ∉ others)
    (vanishes : ∀ η : V → K, (∃ v' ∈ others, η v = η v') ∨ η v ∈ values → eval η Φ = 0) :
    #others + #values ≤ degreeOf v Φ := by
  have factors {ι : Type} {S : Finset ι} {r : ι → MvPolynomial V K} (nonzero : ∏ j ∈ S, (X v - r j) ≠ 0)
      (free : ∀ j ∈ S, degreeOf v (r j) = 0) : #S ≤ degreeOf v (∏ j ∈ S, (X v - r j)) := by
    rw [degreeOf_prod_eq _ _ (prod_ne_zero_iff.1 nonzero), card_eq_sum_ones]
    refine sum_le_sum fun j hj => ?_
    have := degreeOf_add_le v (X v - r j) (r j)
    simpa [free j hj] using this
  obtain ⟨Θ, rfl⟩ := prod_differences_dvd (Φ := Φ) {v} (fun _ => others) (fun _ => values) (by simp [hv])
    (by simpa only [mem_singleton, forall_eq] using vanishes)
  rw [prod_singleton] at nonzero ⊢
  obtain ⟨both, quotient⟩ := mul_ne_zero_iff.1 nonzero
  obtain ⟨first, second⟩ := mul_ne_zero_iff.1 both
  rw [degreeOf_mul_eq both quotient, degreeOf_mul_eq first second]
  exact le_add_right <| add_le_add (factors first fun v' h => degreeOf_X_of_ne (ne_of_mem_of_not_mem h hv).symm)
    (factors second fun t _ => degreeOf_C t v)

end LinearFactors

/-! ## The Vandermonde product -/

/-- A set of `d χ` variables of each colour `χ`. -/
abbrev Coloured (d : Colour → ℕ) := Σ χ, Fin (d χ)

variable {d : Colour → ℕ} {Z : Colour → Finset K} {R : Type} [CommRing R] [Algebra K R]
  {Φ : MvPolynomial (Coloured d) K}

/-- The product of the differences between values of the same colour, and between these and the forbidden values. -/
def vandermonde (Z : Colour → Finset K) (η : Coloured d → R) : R :=
  ∏ v, (∏ j ∈ Ioi v.2, (η v - η ⟨v.1, j⟩)) * ∏ t ∈ Z v.1, (η v - algebraMap K R t)

theorem vandermonde_eq_zero [IsDomain R] {η : Coloured d → R} :
    vandermonde Z η = 0 ↔ ∃ v, (∃ j ≠ v.2, η v = η ⟨v.1, j⟩) ∨ ∃ t ∈ Z v.1, η v = algebraMap K R t := by
  simp only [vandermonde, prod_eq_zero_iff, mul_eq_zero, sub_eq_zero, mem_Ioi, mem_univ, true_and]
  refine ⟨fun ⟨v, h⟩ => ⟨v, h.imp_left fun ⟨j, lt, h⟩ => ⟨j, lt.ne', h⟩⟩, ?_⟩
  rintro ⟨v, ⟨j, ne, h⟩ | h⟩
  · rcases lt_or_gt_of_ne ne with lt | lt
    exacts [⟨⟨v.1, j⟩, .inl ⟨v.2, lt, h.symm⟩⟩, ⟨v, .inl ⟨j, lt, h⟩⟩]
  · exact ⟨v, .inr h⟩

theorem aeval_vandermonde (η : Coloured d → R) :
    aeval η (vandermonde Z (X : Coloured d → MvPolynomial (Coloured d) K)) = vandermonde Z η := by
  simp only [vandermonde, map_prod, map_mul, map_sub, aeval_X, AlgHom.commutes]

theorem eval_vandermonde (η : Coloured d → K) :
    eval η (vandermonde Z (X : Coloured d → MvPolynomial (Coloured d) K)) = vandermonde Z η :=
  aeval_vandermonde η

variable [Infinite K]

/-- Fix some variables at values that are not forbidden and that differ within each colour. The Vandermonde product does
not vanish identically in the other variables, so it can be cancelled. -/
theorem eval_eq_zero_of_vandermonde_mul (fixed : Finset (Coloured d)) (η₀ : Coloured d → K)
    (allowed : ∀ v ∈ fixed, η₀ v ∉ Z v.1) (distinct : ∀ v ∈ fixed, ∀ v' ∈ fixed, v.1 = v'.1 → η₀ v = η₀ v' → v = v')
    (vanishes : ∀ η : Coloured d → K, (∀ v ∈ fixed, η v = η₀ v) → vandermonde Z η * eval η Φ = 0) : eval η₀ Φ = 0 := by
  let θ (v : Coloured d) : MvPolynomial (Coloured d) K := Sum.elim X C (if v ∈ fixed then .inr (η₀ v) else .inl v)
  have eval_θ (η : Coloured d → K) (v : Coloured d) : eval η (θ v) = if v ∈ fixed then η₀ v else η v := by
    by_cases h : v ∈ fixed <;> simp [θ, h]
  have zero : bind₁ θ (vandermonde Z X * Φ) = 0 := MvPolynomial.funext fun η => by
    rw [eval_bind₁, map_mul, eval_vandermonde, map_zero]
    exact vanishes _ fun v hv => (eval_θ η v).trans (ite_eq_left hv)
  have nonzero : bind₁ θ (vandermonde Z X) ≠ 0 := by
    rw [← aeval_eq_bind₁, aeval_vandermonde, Ne, vandermonde_eq_zero]
    rintro ⟨⟨χ, i⟩, ⟨j, ne, h⟩ | ⟨t, ht, h⟩⟩
    · have same := injective_X_C h
      have := distinct ⟨χ, i⟩
      clear h zero eval_θ vanishes
      grind
    · have same := injective_X_C (a₂ := .inr t) h
      have := allowed ⟨χ, i⟩
      clear h zero eval_θ vanishes
      grind
  rw [map_mul] at zero
  simpa only [eval_bind₁, eval_θ, ite_self, map_zero] using
    congrArg (eval η₀) ((mul_eq_zero.1 zero).resolve_left nonzero)

/-- A polynomial that vanishes wherever the Vandermonde product does is a multiple of it. -/
theorem vandermonde_dvd (vanishes : ∀ η : Coloured d → K, vandermonde Z η = 0 → eval η Φ = 0) :
    vandermonde Z X ∣ Φ := by
  have := prod_differences_dvd (Φ := Φ) univ (fun v => (Ioi v.2).image (Sigma.mk v.1)) (fun v => Z v.1) ?_ ?_
  · refine (dvd_of_eq (prod_congr rfl fun v _ => ?_)).trans this
    rw [prod_image fun _ _ _ _ h => sigma_mk_injective h]
    rfl
  · rintro ⟨χ, i⟩ - _ - h
    obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    simpa using (mem_Ioi.1 hj).le
  · rintro η v - (⟨_, hv', h⟩ | h)
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv'
      exact vanishes η (vandermonde_eq_zero.2 ⟨v, .inl ⟨j, (mem_Ioi.1 hj).ne', h⟩⟩)
    · exact vanishes η (vandermonde_eq_zero.2 ⟨v, .inr ⟨_, h, rfl⟩⟩)

/-- Dividing by the Vandermonde product lowers the degree in each variable by the number of its factors. -/
theorem degreeOf_le_of_vandermonde_mul {v : Coloured d} {e : ℕ}
    (h : degreeOf v (vandermonde Z X * Φ) < e + d v.1 + #(Z v.1)) : degreeOf v Φ ≤ e := by
  obtain ⟨χ, i⟩ := v
  by_cases zero : Φ = 0
  · simp [zero]
  have nonzero : vandermonde Z (X : Coloured d → MvPolynomial (Coloured d) K) ≠ 0 := by
    simp [vandermonde_eq_zero, X_ne_C]
  have roots := card_le_degreeOf nonzero (v := ⟨χ, i⟩) (others := (univ.erase i).image (Sigma.mk χ)) (values := Z χ)
    (by simp) fun η h => by
      rw [eval_vandermonde, vandermonde_eq_zero]
      refine ⟨⟨χ, i⟩, h.imp (fun ⟨_, hv', h⟩ => ?_) fun h => ⟨_, h, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hv'
      exact ⟨j, ne_of_mem_erase hj, h⟩
  rw [card_image_of_injective _ sigma_mk_injective, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin] at roots
  rw [degreeOf_mul_eq nonzero zero] at h
  dsimp only at h
  omega

end
end DegreeFalls.Curve
