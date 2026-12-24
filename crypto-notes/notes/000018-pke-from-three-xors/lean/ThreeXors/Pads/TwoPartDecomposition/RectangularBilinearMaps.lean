import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.ParityCheckMatrices

/-! # The parameters of the short exposing maps

A form of Lemma 17.7 (`rectSt`). Both strings are polynomials in 2^(22 w) variables, and one has much lower degrees than
the other. So their product has at most four times as many coefficients as the longer one. -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Filter Finset Pke.NormalForm

/-- With `y = 2 ^ w`, the logarithms of the exposing degree and of the number of outputs for each bit are at most
`y ^ 3`. -/
theorem cube_exponent_bounds {w y n : ℕ} (big : 1000000 * (w + 1) ≤ y) (hn : n + 1 ≤ 9 * y) :
    133 * (n + 1) ^ 2 * (23 * w + 4 + 1) ≤ y * (y * y) ∧ (22 * w + n + 1) * (33 * (n + 1)) + 2 ≤ y * (y * y) := by
  have yy : 1 ≤ y * y := Nat.mul_pos (by omega) (by omega)
  constructor
  · calc _ ≤ 133 * (9 * y) ^ 2 * (23 * (w + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)) (by omega)
      _ = 247779 * (w + 1) * (y * y) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have a : (22 * w + n + 1) * (33 * (n + 1)) ≤ 10 * y * (33 * (9 * y)) := Nat.mul_le_mul (by omega) (by omega)
    have b : 10 * y * (33 * (9 * y)) = 2970 * (y * y) := by ring
    have c : (2970 + 2) * (y * y) ≤ y * (y * y) := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.add_le_add (a.trans_eq b) (Nat.le_mul_of_pos_right 2 yy)).trans ((add_mul _ _ _).ge.trans c)

/-- The exposing map in one direction, where `longer` is the length of the longer string. -/
theorem rect_side (M : ExposingMapsOnCubes) {w n ν longer : ℕ} (big : 1000000 * (w + 1) ≤ 2 ^ w)
    (hn : n + 1 ≤ 9 * 2 ^ w) (hν : (2 ^ n + ν) ^ 2 ^ (22 * w) ≤ 2 ^ 2 * longer) :
    ∃ (L : Type) (_ : Fintype L)
        (B : ((Fin (2 ^ (22 * w)) → Fin ν) → F2) →ₗ[F2] ((Fin (2 ^ (22 * w)) → Fin (2 ^ n)) → F2) →ₗ[F2] (L → F2)),
      IsMask (2 ^ 2 ^ (3 * w)) B ∧ Fintype.card L ≤ 2 ^ 2 ^ (3 * w) * longer := by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have e3 : 2 ^ (3 * w) = 2 ^ w * (2 ^ w * 2 ^ w) := by rw [show 3 * w = w + (w + w) by omega, pow_add, pow_add]
  have e23 : 2 ^ (23 * w + 4) = 2 ^ 4 * 2 ^ w * 2 ^ (22 * w) := by
    rw [show 23 * w + 4 = 4 + w + 22 * w by omega, pow_add, pow_add]
  obtain ⟨n1, n2⟩ := cube_exponent_bounds big hn
  rw [← e3] at n1 n2
  have n16 : n ≤ 2 ^ 4 * 2 ^ w := le_trans (Nat.le_of_succ_le hn) (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨L, inst, B, mask, card⟩ := M n ν (2 ^ (22 * w)) (23 * w + 4) (e23 ▸ Nat.mul_le_mul_right _ n16)
  refine ⟨L, inst, B, mask.mono (pw n1), card.trans ?_⟩
  have base : 2 ^ (22 * w) * 2 ^ n + 1 ≤ 2 ^ (22 * w + n + 1) := by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  calc _ ≤ (2 ^ (22 * w + n + 1)) ^ (33 * (n + 1)) * (2 ^ 2 * longer) :=
         Nat.mul_le_mul (Nat.pow_le_pow_left base _) hν
    _ = 2 ^ ((22 * w + n + 1) * (33 * (n + 1)) + 2) * longer := by rw [← pow_mul, ← mul_assoc, ← pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (pw n2)

/-- Take cubes with the sides `2 ^ (8 * 2 ^ w)` and `2 ^ (22 w)` times that, in both orders. -/
theorem rectSt (M : ExposingMapsOnCubes) : ShortExposingMaps := by
  have ev : ∀ᶠ w : ℕ in atTop, 1000000 * (w + 1) ≤ 2 ^ w := by growth
  filter_upwards [ev] with w big
  have e23 : 2 ^ (23 * w) = 2 ^ w * 2 ^ (22 * w) := by rw [show 23 * w = w + 22 * w by omega, pow_add]
  have h1 : 8 * 2 ^ w + 22 * w + 1 ≤ 9 * 2 ^ w := by
    generalize 2 ^ w = y at *
    omega
  have h0 : 8 * 2 ^ w + 1 ≤ 9 * 2 ^ w := le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) h1
  -- With q variables and sides N and N q, the product has (N + N q) ^ q ≤ 4 (N q) ^ q coefficients.
  have sum : (2 ^ (8 * 2 ^ w) + 2 ^ (8 * 2 ^ w + 22 * w)) ^ 2 ^ (22 * w) ≤
      2 ^ 2 * (2 ^ (8 * 2 ^ w + 22 * w)) ^ 2 ^ (22 * w) := by
    have a := LookupMatrices.one_add_pow_le (P := 2 ^ (22 * w)) (n := 2 ^ (22 * w)) (θ := 1) (Nat.two_pow_pos _)
      (mul_one _).ge
    rw [one_mul] at a
    rw [pow_add 2 (8 * 2 ^ w) (22 * w)]
    generalize 2 ^ (22 * w) = q at *
    generalize 2 ^ (8 * 2 ^ w) = N at *
    calc (N + N * q) ^ q = N ^ q * (1 + q) ^ q := by rw [← mul_pow, mul_add, mul_one]
      _ ≤ N ^ q * (q ^ q * 2 ^ 2) := Nat.mul_le_mul_left _ a
      _ = _ := by rw [mul_pow, ← mul_assoc, mul_comm]
  -- Take the map in each direction, and compute the two lengths.
  obtain ⟨L, iL, B, hB, cL⟩ := rect_side M big h0 sum
  obtain ⟨L', iL', B', hB', cL'⟩ := rect_side M (ν := 2 ^ (8 * 2 ^ w)) big h1 (add_comm (2 ^ (8 * 2 ^ w)) _ ▸ sum)
  have cd (s : ℕ) : Fintype.card (Fin (2 ^ (22 * w)) → Fin s) = s ^ 2 ^ (22 * w) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine ⟨_, _, L, L', inferInstance, inferInstance, iL, iL', B, B', ?_, ?_, hB, hB', cL.trans_eq (by rw [cd]),
    cL'.trans_eq (by rw [cd])⟩
  · have four (s : ℕ) : 4 ^ s = 2 ^ (2 * s) := by rw [pow_mul]; rfl
    rw [cd, four, ← pow_mul, e23]
    exact congrArg (2 ^ ·) (by ring)
  · rw [cd, cd, pow_add 2 (8 * 2 ^ w) (22 * w), mul_pow, mul_comm, ← pow_mul 2 (22 * w)]

end Pke.Halving
