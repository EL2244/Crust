import Mathlib

/-! A derivation of an integral domain extends to its field of fractions. -/

noncomputable section

namespace FractionRing

variable {R : Type*} [CommRing R] [IsDomain R] {S : Type*} [CommSemiring S] [Algebra S R]

theorem exists_eq_div (x : FractionRing R) : ∃ a b : R, b ≠ 0 ∧ x = algebraMap R _ a / algebraMap R _ b :=
  let ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective R x
  ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

/-- A derivation of `R` extends to its fractions, by the quotient rule. -/
theorem exists_derivation (d : R →ₗ[S] R) (hd : ∀ a b, d (a * b) = d a * b + a * d b) :
    ∃ D : FractionRing R →ₗ[S] FractionRing R,
      (∀ x y, D (x * y) = D x * y + x * D y) ∧ ∀ a, D (algebraMap R _ a) = algebraMap R _ (d a) := by
  choose num den hden heq using exists_eq_div (R := R)
  have hinj := IsFractionRing.injective R (FractionRing R)
  have htower (s) := (IsScalarTower.algebraMap_apply S R (FractionRing R) s).symm
  generalize algebraMap R (FractionRing R) = φ at heq hinj htower ⊢
  have hφ {b : R} (hb : b ≠ 0) : φ b ≠ 0 := fun h => hb (hinj (by rw [h, map_zero]))
  have hx (x) : x * φ (den x) = φ (num x) := (eq_div_iff (hφ (hden x))).1 (heq x)
  -- The derivative of `x` satisfies `x' b + x b' = a'` for every way of writing `x = a / b`.
  have (x : FractionRing R) : ∃ x', ∀ a b, x * φ b = φ a → x' * φ b + x * φ (d b) = φ (d a) := by
    obtain ⟨x', hx'⟩ : ∃ x', x' * φ (den x) = φ (d (num x)) - x * φ (d (den x)) := ⟨_, div_mul_cancel₀ _ (hφ (hden x))⟩
    refine ⟨x', fun a b h => mul_right_cancel₀ (hφ (hden x)) ?_⟩
    have cross : num x * b = a * den x := hinj (by rw [map_mul, map_mul, ← h, ← hx]; ring)
    have := congrArg (fun r => φ (d r)) cross
    simp only [hd, map_add, map_mul] at this
    linear_combination φ b * hx' + this + φ (d b) * hx x - φ (d (den x)) * h
  choose D hD using this
  have hDx (x) := hD x _ _ (hx x)
  have hne (x y) : φ (den x) * φ (den y) ≠ 0 := mul_ne_zero (hφ (hden x)) (hφ (hden y))
  have hadd (x y) : D (x + y) = D x + D y := mul_right_cancel₀ (hne x y) <| by
    have := hD (x + y) (num x * den y + num y * den x) (den x * den y) (by simp only [map_add, map_mul, ← hx]; ring)
    simp only [hd, map_add, map_mul, ← hx, ← hDx] at this
    linear_combination this
  have hmul (x y) : D (x * y) = D x * y + x * D y := mul_right_cancel₀ (hne x y) <| by
    have := hD (x * y) (num x * num y) (den x * den y) (by simp only [map_mul, ← hx]; ring)
    simp only [hd, map_add, map_mul, ← hx, ← hDx] at this
    linear_combination this
  have hone : d 1 = 0 := by simpa using hd 1 1
  have hext (a) : D (φ a) = φ (d a) := by simpa [hone] using hD (φ a) a 1 (by simp)
  refine ⟨⟨⟨D, hadd⟩, fun s x => ?_⟩, hmul, hext⟩
  have : D (algebraMap S _ s) = 0 := by rw [← htower, hext, Algebra.algebraMap_eq_smul_one, d.map_smul, hone]; simp
  simp [Algebra.smul_def, hmul, this]

end FractionRing
