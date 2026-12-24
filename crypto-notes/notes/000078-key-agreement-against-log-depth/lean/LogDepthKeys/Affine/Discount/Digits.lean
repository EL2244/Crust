import LogDepthKeys.Affine.Discount.Lines

/-!
# Any functional, one digit at a time (Section 10)

A linear functional of a polynomial is a middle coefficient (Lemma 10.1). We treat first the high half of the digits of
its exponents and then the low half (Lemma 10.2), down to single digits (Lemma 10.3). The paper records the branches in
words over a set of functionals. Here the replacement itself is doubled, and each short sum is sent term by term as soon
as it appears.

For degree `2 ^ m` in each of `m` variables, the rate is `2 ^ O(m log m)`, where sending all terms would cost `2 ^ m²`.
-/

noncomputable section

namespace LogDepthKeys.Discount

open Complexity Finset MvPolynomial

variable {Y K : Type} [Field K] {χ : K →+ F2} {m b k a ρ P T : ℕ}

/-- Take polynomials of degree below `b` in each of `m` variables. In batches of at least `P`, a label of a bit of any
linear functional costs `ρ` labels of bits of values. -/
def FunctionalRate (χ : K →+ F2) (m b ρ P : ℕ) : Prop :=
  ∀ (Y : Type) (g : Y → MvPolynomial (Fin m) K), (∀ y i, degreeOf i (g y) < b) → ∀ φ : MvPolynomial (Fin m) K →ₗ[K] K,
    HasRate (fun y => χ (φ (g y))) ρ P (valueBits χ fun y x => eval x (g y))

theorem FunctionalRate.mono {ρ' P' : ℕ} (h : FunctionalRate χ m b ρ P) (hρ : ρ ≤ ρ') (hP : P ≤ P') :
    FunctionalRate χ m b ρ' P' := fun Y g hg φ => (h Y g hg φ).mono hρ hP

namespace MiddleRate

/-- From a middle coefficient to values of its polynomial, and from these to values of `g`. -/
theorem of_isMiddle (h : MiddleRate χ m b ρ P) (hT : 1 ≤ T) {g : Y → MvPolynomial (Fin m) K} {f : Y → K}
    (hf : IsMiddle b T g f) : HasRate (fun y => χ (f y)) (ρ * T) P (valueBits χ fun y x => eval x (g y)) := by
  obtain ⟨H, homogeneous, same, values⟩ := hf
  simp only [← same]
  refine (h Y H homogeneous).terms hT fun (γ, x) => ?_
  obtain ⟨κ, s, c, x', hs, sum⟩ := values x
  exact ⟨κ, s, fun j => (γ * c j, x' j), hs, fun y => by simp only [valueBits, sum, mul_sum, map_sum, mul_assoc]⟩

variable [Fintype K]

/-- Every linear functional is a middle coefficient. -/
theorem functional (h : MiddleRate χ m b ρ P) (hm : 1 ≤ m) (hb : 1 ≤ b) (hK : m * (2 * b) ≤ Fintype.card K) :
    FunctionalRate χ m b (ρ * (m * (2 * b))) P := fun _ _ hg φ =>
  h.of_isMiddle (Nat.mul_pos hm (by omega)) (isMiddle_linear hm hb hK φ hg)

variable [CharP K 2]

/-- First the high digits, then the low digits. -/
theorem double (h : MiddleRate χ m (2 ^ k) ρ P) (hρ : 1 ≤ ρ) (hP : 1 ≤ P) (hT : m * (2 ^ k * 2 ^ k) < T)
    (hK : T ≤ Fintype.card K) : MiddleRate χ m (2 ^ k * 2 ^ k) (ρ * T * (2 * ρ)) (Fintype.card K ^ (m + 1) * P) := by
  intro Y H hH
  obtain ⟨H', homogeneous, same, low⟩ := exists_high_digits hT hK hH
  simp only [← same]
  exact (h Y H' homogeneous).trans (fun p => h.of_isMiddle (by omega) (low p.1 p.2)) hρ hP (by simp [pow_succ'])
    (Nat.pow_pos Fintype.card_pos)

/-- **Lemma 10.2.** From one digit to `2 ^ j` digits, in `2 ^ k` variables. The logarithm of the rate is about `2 ^ j`
times that for one digit. -/
theorem digits (h : MiddleRate χ (2 ^ k) 2 (2 ^ a) P) (hP : 1 ≤ P) (j : ℕ) (hK : 2 ^ (2 ^ j + k + 1) ≤ Fintype.card K) :
    ∃ a', a' + k + 2 = 2 ^ j * (a + k + 2 + j) ∧
      MiddleRate χ (2 ^ k) (2 ^ 2 ^ j) (2 ^ a') ((Fintype.card K ^ (2 ^ k + 1)) ^ j * P) := by
  induction j with
  | zero => exact ⟨a, by simp, by simpa using h⟩
  | succ j ih =>
    obtain ⟨a', rate, half⟩ := ih (le_trans (Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos j; omega)) hK)
    have degree : 2 ^ k * (2 ^ 2 ^ j * 2 ^ 2 ^ j) < 2 ^ (2 ^ (j + 1) + k + 1) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right one_lt_two (by omega)
    refine ⟨2 * a' + 2 ^ (j + 1) + k + 2, by linear_combination 2 * rate, ?_⟩
    convert half.double Nat.one_le_two_pow (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos Fintype.card_pos)) hP) degree hK
      using 1 <;> ring

end MiddleRate

/-- **The outcome of Section 10.** Let `m = 2 ^ k`, and let `K` have `2 ^ Θ(m)` elements and a subfield of `2 m`. Take
polynomials of degree below `2 ^ m` in each of `m` variables. In batches of `2 ^ O((m log m)⁷)`, a label of any linear
functional costs `2 ^ O(m log m)` labels of values. -/
theorem functionalRate_all_digits : ∃ C : ℕ, ∀ k ≥ 1, ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (s : ℕ)
    (χ : K →+ F2), Fintype.card K = 2 ^ s → k + 1 ∣ s → 2 ^ k + k + 1 ≤ s → s ≤ 4 * 2 ^ k →
      FunctionalRate χ (2 ^ k) (2 ^ 2 ^ k) (2 ^ (2 ^ k * (C * k))) (2 ^ (C * (2 ^ k * k) ^ 7)) := by
  obtain ⟨C, one_digit⟩ := middleRate_one_digit
  refine ⟨C + 8, fun k hk K _ _ _ s χ hK subfield large small => ?_⟩
  have room : 2 ^ (2 ^ k + k + 1) ≤ Fintype.card K := hK ▸ Nat.pow_le_pow_right two_pos large
  obtain ⟨a, rate, all_digits⟩ := (one_digit k hk K s χ hK subfield).digits Nat.one_le_two_pow k room
  refine (all_digits.functional Nat.one_le_two_pow Nat.one_le_two_pow (le_of_eq_of_le (by ring) room)).mono ?rate ?batch
  case rate =>
    calc _ = 2 ^ (a + k + 1 + 2 ^ k) := by ring
      _ ≤ 2 ^ (2 ^ k * (C * k + k + 2 + k + 1)) := Nat.pow_le_pow_right two_pos (by rw [Nat.mul_succ]; omega)
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by rw [add_mul]; omega))
  case batch =>
    rw [hK, ← pow_mul, ← pow_mul, ← pow_add]
    have hx : 2 ^ k ≤ 2 ^ k * k := Nat.le_mul_of_pos_right _ hk
    have hm := Nat.two_pow_pos k
    have padding : s * ((2 ^ k + 1) * k) ≤ 4 * (2 ^ k * k) ^ 6 * (2 * 2 ^ k * k) := by
      have := Nat.le_self_pow (by omega : 6 ≠ 0) (2 ^ k * k)
      gcongr <;> omega
    exact Nat.pow_le_pow_right two_pos (by linarith)

end LogDepthKeys.Discount
