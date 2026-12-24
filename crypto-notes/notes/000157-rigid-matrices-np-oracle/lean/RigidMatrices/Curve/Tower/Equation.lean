import Shared.Algebra.Fields.Basic

/-!
# The Fermat tower

Let `K` have `ℓ²` elements. The curves are the levels of the tower

    x₀ = v,    xᵢ₊₁ ^ (ℓ + 1) + 1 = (xᵢ + 1) ^ (ℓ + 1)

which for prime `ℓ` is that of Garcia, Stichtenoth and Thomas up to a sign. The paper takes a tower with more rational
points for its genus. Any positive ratio will do, because a function is stored by its jets and not only by its values,
and this tower has the advantage that it is tamely ramified.
-/

noncomputable section

namespace RigidMatrices.Curve

variable {K S : Type} [Field K] [Fintype K] [CommRing S] [Algebra K S] {ℓ : ℕ}

/-- The equation between consecutive coordinates. -/
def FermatStep (ℓ : ℕ) (x y : S) : Prop := y ^ (ℓ + 1) + 1 = (x + 1) ^ (ℓ + 1)

theorem FermatStep.map {S' : Type} [CommRing S'] {x y : S} (h : FermatStep ℓ x y) (φ : S →+* S') :
    FermatStep ℓ (φ x) (φ y) := by
  simpa [FermatStep] using congrArg φ h

variable (K) in
/-- The polynomial whose roots are the elements of `K`. The tower is ramified only over these values of `v`. -/
def branch (x : S) : S := x ^ Fintype.card K - x

variable (K) in
/-- `K` has `ℓ²` elements. -/
structure SquareOrder (ℓ : ℕ) : Prop where
  card_eq : Fintype.card K = ℓ * ℓ

namespace SquareOrder

theorem two_le (hK : SquareOrder K ℓ) : 2 ≤ ℓ := by
  have := hK.card_eq ▸ Fintype.one_lt_card (α := K)
  by_contra small
  interval_cases ℓ <;> omega

theorem card_sub_one (hK : SquareOrder K ℓ) : Fintype.card K - 1 = (ℓ - 1) * (ℓ + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hK.two_le)
  rw [hK.card_eq, Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem cast_eq_zero (hK : SquareOrder K ℓ) : (ℓ : K) = 0 := by
  rw [← mul_self_eq_zero, ← Nat.cast_mul, ← hK.card_eq, Nat.cast_card_eq_zero]

/-- `ℓ` is a power of the characteristic. -/
theorem add_pow (hK : SquareOrder K ℓ) (x y : S) : (x + y) ^ ℓ = x ^ ℓ + y ^ ℓ := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨p, char, n, prime, card⟩ := FiniteField.card' K
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow prime).1 (Dvd.intro _ (hK.card_eq.symm.trans card))
  have : Fact p.Prime := ⟨prime⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact add_pow_char_pow ..

theorem add_pow_pow (hK : SquareOrder K ℓ) (x y : S) (e : ℕ) : (x + y) ^ ℓ ^ e = x ^ ℓ ^ e + y ^ ℓ ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, hK.add_pow]

theorem neg_one_pow (hK : SquareOrder K ℓ) : (-1 : S) ^ (ℓ - 1) = 1 := by
  have sum := hK.add_pow (-1 : S) 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hK.two_le)
  rw [neg_add_cancel, zero_pow k.succ_ne_zero, one_pow, pow_succ] at sum
  rw [Nat.add_sub_cancel]
  linear_combination sum

/-- The `(ℓ + 1)`-th powers form the subfield with `ℓ` elements. This is why the points before a point with a
coordinate in `K` have their coordinates in `K`. -/
theorem exists_pow_eq_pow_add_one (hK : SquareOrder K ℓ) (s : K) : ∃ r : K, r ^ (ℓ + 1) = s ^ (ℓ + 1) + 1 := by
  have two := hK.two_le
  have fixed : (s ^ (ℓ + 1) + 1) ^ (ℓ - 1 + 1) = s ^ (ℓ + 1) + 1 := by
    rw [Nat.sub_add_cancel (by omega), hK.add_pow, one_pow, ← pow_mul, Nat.succ_mul, pow_add, ← hK.card_eq,
      FiniteField.pow_card, pow_succ']
  generalize s ^ (ℓ + 1) + 1 = w at fixed
  by_cases zero : w = 0
  · exact ⟨0, by simp [zero]⟩
  obtain ⟨g, primitive, generates⟩ := FiniteField.exists_generator K
  obtain ⟨k, -, rfl⟩ := generates w zero
  have one : g ^ ((ℓ - 1) * k) = 1 := by
    rw [pow_mul']
    exact mul_right_cancel₀ zero (by rw [← pow_succ, fixed, one_mul])
  rw [primitive.pow_eq_one_iff_dvd, hK.card_sub_one] at one
  obtain ⟨i, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (by omega) one
  exact ⟨g ^ i, (pow_mul' ..).symm⟩

end SquareOrder

end RigidMatrices.Curve
