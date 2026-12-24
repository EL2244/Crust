import Shared.Algebra.Fields.Defs

/-!
# The field with `r²` elements

From Section 4 on, `r` is a power of two and `F` is the field with `q = r²` elements.
-/

namespace DualDistance

/-- `F` has `r ^ 2` elements, and `r` is a power of two. -/
class SquareField (F : Type) [Field F] [Fintype F] (r : outParam ℕ) : Prop where
  exists_eq_two_pow : ∃ j, r = 2 ^ j
  card_eq : Fintype.card F = r ^ 2

/-- There are such fields for arbitrarily large `r`. -/
theorem exists_squareField (r₀ : ℕ) : ∃ r ≥ r₀, ∃ (F : Type) (_ : Field F) (_ : Fintype F), SquareField F r := by
  refine ⟨2 ^ (r₀ + 1), (Nat.le_succ r₀).trans Nat.lt_two_pow_self.le, GaloisField 2 ((r₀ + 1) * 2), inferInstance,
    inferInstance, ⟨_, rfl⟩, ?_⟩
  rw [GaloisField.fintype_card 2 _ (by omega), pow_mul]

namespace SquareField
variable (F : Type) {r : ℕ} [Field F] [Fintype F] [h : SquareField F r]
include h

theorem two_le : 2 ≤ r := by
  have : 1 < r ^ 2 := h.card_eq ▸ Fintype.one_lt_card
  by_contra! hr
  interval_cases r <;> omega

theorem pow_pow (a : F) : (a ^ r) ^ r = a := by
  rw [← pow_mul, ← sq, ← h.card_eq, FiniteField.pow_card]

theorem pow_sq_pow (a : F) (k : ℕ) : a ^ (r ^ 2) ^ k = a := by
  rw [← h.card_eq, FiniteField.pow_card_pow]

theorem cast_eq_zero : (r : F) = 0 :=
  eq_zero_of_pow_eq_zero (n := 2) (by rw [← Nat.cast_pow, ← h.card_eq, Nat.cast_card_eq_zero])

instance charP : CharP F 2 := by
  obtain ⟨j, hj⟩ := h.exists_eq_two_pow
  have zero := cast_eq_zero F
  rw [hj, Nat.cast_pow] at zero
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (eq_zero_of_pow_eq_zero zero)

protected theorem even : Even r := even_iff_two_dvd.2 ((CharP.cast_eq_zero_iff F 2 r).1 (cast_eq_zero F))

/-- Two acts as zero on every vector space over `F`, and so in every algebra, which may be the zero ring. -/
theorem add_self {V : Type} [AddCommGroup V] [Module F V] (a : V) : a + a = 0 := by
  rw [← two_smul F, CharTwo.two_eq_zero, zero_smul]

variable {R : Type} [CommRing R] [Algebra F R]

theorem two_eq_zero : (2 : R) = 0 := by rw [← one_add_one_eq_two, add_self F]

protected theorem zero_pow {R : Type} [CommRing R] : (0 : R) ^ r = 0 := zero_pow (by have := two_le F; omega)

theorem add_pow_two_pow (a b : R) (j : ℕ) : (a + b) ^ 2 ^ j = a ^ 2 ^ j + b ^ 2 ^ j := by
  nontriviality R
  have := charP_of_injective_algebraMap (algebraMap F R).injective 2
  exact add_pow_char_pow ..

theorem add_pow_pow (a b : R) (k : ℕ) : (a + b) ^ r ^ k = a ^ r ^ k + b ^ r ^ k := by
  obtain ⟨j, hj⟩ := h.exists_eq_two_pow
  rw [hj, ← pow_mul, add_pow_two_pow F]

/-- Raising to the power `r` is additive in every commutative algebra over `F`. -/
protected theorem add_pow (a b : R) : (a + b) ^ r = a ^ r + b ^ r := by simpa using add_pow_pow F a b 1

theorem algebraMap_pow_sq (a : F) : algebraMap F R a ^ r ^ 2 = algebraMap F R a := by
  rw [← map_pow, sq, pow_mul, pow_pow]

/-- Raising the coordinates of `t d + ζ` to the power `q` leaves a vector `d` over `F` alone. -/
theorem line_pow_sq {ι : Type} (t : R) (d : ι → F) (ζ : ι → R) :
    (t • (algebraMap F R ∘ d) + ζ) ^ r ^ 2 = t ^ r ^ 2 • (algebraMap F R ∘ d) + ζ ^ r ^ 2 := by
  ext
  simp [add_pow_pow F, mul_pow, algebraMap_pow_sq]

end SquareField
end DualDistance
