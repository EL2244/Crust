import RandomizedEncodings.Sums.Digits

/-!
# Two facts about polynomials, from the companion note 000121 (Lemmas 10.1 and 10.2)

The middle coefficient of a polynomial, `middle b H`, is that of `(t₁ ⋯ tₘ) ^ (b - 1)`.
-/

noncomputable section

namespace LogDepthKeys.Discount

open Finset MvPolynomial
open RandomizedEncodings (middle)
open RandomizedEncodings.Sums

variable {Y K : Type} [Field K] {m b k T : ℕ}

/-- `f` is the middle coefficient of a homogeneous polynomial `H`, each of whose values is a fixed linear combination of
at most `T` values of `g`. -/
def IsMiddle (b T : ℕ) (g : Y → MvPolynomial (Fin m) K) (f : Y → K) : Prop :=
  ∃ H : Y → MvPolynomial (Fin m) K, (∀ y, (H y).IsHomogeneous (m * (b - 1))) ∧ (∀ y, middle b (H y) = f y) ∧
    ∀ x, ∃ (κ : Type) (s : Finset κ) (c : κ → K) (x' : κ → Fin m → K),
      #s ≤ T ∧ ∀ y, eval x (H y) = ∑ j ∈ s, c j * eval (x' j) (g y)

variable [Fintype K]

/-- **Lemma 10.1.** Any linear functional of a polynomial of degree below `b` in each variable is a middle
coefficient. -/
theorem isMiddle_linear (hm : 1 ≤ m) (hb : 1 ≤ b) (hK : m * (2 * b) ≤ Fintype.card K)
    (φ : MvPolynomial (Fin m) K →ₗ[K] K) {g : Y → MvPolynomial (Fin m) K} (hg : ∀ y i, degreeOf i (g y) < b) :
    IsMiddle b (m * (2 * b)) g fun y => φ (g y) := by
  obtain ⟨s, hs, functionals⟩ := functional_as_middle hm hb hK
  obtain ⟨H, c, h⟩ := functionals φ
  choose homogeneous same values using fun y => h (g y) (hg y)
  exact ⟨fun y => H (g y), homogeneous, same, fun x => ⟨K, s, c x, (· • x), hs, (values · x)⟩⟩

/-- **Lemma 10.2, for two digits.** Write the exponents in the base `b = 2 ^ k`. The middle coefficient of `H` for `b²`
is the middle coefficient for `b` of a polynomial `H'` made from the high digits. Each value of `H'` is again a middle
coefficient for `b`, which takes care of the low digits. -/
theorem exists_high_digits [CharP K 2] (hT : m * (2 ^ k * 2 ^ k) < T) (hK : T ≤ Fintype.card K)
    {H : Y → MvPolynomial (Fin m) K} (hH : ∀ y, (H y).IsHomogeneous (m * (2 ^ k * 2 ^ k - 1))) :
    ∃ H' : Y → MvPolynomial (Fin m) K, (∀ y, (H' y).IsHomogeneous (m * (2 ^ k - 1))) ∧
      (∀ y, middle (2 ^ k) (H' y) = middle (2 ^ k * 2 ^ k) (H y)) ∧
      ∀ γ x, IsMiddle (2 ^ k) T H fun y => γ * eval x (H' y) := by
  refine ⟨fun y => highDigits (2 ^ k) (H y), fun y => isHomogeneous_highDigits Nat.one_le_two_pow (hH y),
    fun y => middle_highDigits Nat.one_le_two_pow _, fun γ x => ?_⟩
  obtain ⟨low, homogeneous, middle_low, values⟩ := exists_low_digits (L := 1) (φ := fun H => γ * eval x H) hK k
    ⟨Unit, univ, fun _ => γ, fun _ => x, by simp⟩
  refine ⟨fun y => low (H y), fun _ => homogeneous _, fun _ => middle_low _, fun x' => ?_⟩
  obtain ⟨_, ⟨κ, s, c, points, hs, sum⟩, same⟩ := values x'
  refine ⟨κ, s, c, points, by omega, fun y => (same _ ?_).trans (sum _)⟩
  exact ((hH y).totalDegree_le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans_lt hT

end LogDepthKeys.Discount
