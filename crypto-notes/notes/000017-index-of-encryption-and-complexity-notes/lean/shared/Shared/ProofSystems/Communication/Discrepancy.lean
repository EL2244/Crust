import Shared.Probability.Events
import Shared.Probability.Fourier.Cube
import Shared.ProofSystems.Communication.Rectangles
/-!
# Discrepancy, and the inner product

The leaves of a protocol cut the inputs into rectangles. If a function is nearly balanced on every rectangle, then each leaf
contributes little to the advantage of the protocol. Lindsey's lemma says that this is so for the inner product modulo 2, which
therefore needs about `n/2` bits even with public coins (Chor and Goldreich).
-/
namespace Communication
open Finset

/-- The discrepancy bound. If the weights `w` add up to at most `δ` in absolute value on every rectangle, then their correlation with
a bounded function of the output is at most `δ` for each leaf. -/
theorem Protocol.correlation_le {X Y Z : Type} (P : Protocol X Y Z) {w : X → Y → ℝ} {δ : ℝ}
    (discrepancy : ∀ (A : Finset X) (B : Finset Y), |∑ x ∈ A, ∑ y ∈ B, w x y| ≤ δ) {g : Z → ℝ} (bounded : ∀ z, |g z| ≤ 1)
    (A : Finset X) (B : Finset Y) : |∑ x ∈ A, ∑ y ∈ B, w x y * g (P.run x y)| ≤ P.leaves * δ := by
  have split {α : Type} (s : Finset α) (bit : α → Bool) (f : Bool → α → ℝ) :
      ∑ a ∈ s, f (bit a) a = ∑ a ∈ s.filter (bit · = false), f false a + ∑ a ∈ s.filter (bit · = true), f true a := by
    simp only [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by cases bit a <;> simp
  induction P generalizing A B with
  | output z =>
    simp only [run, leaves, ← sum_mul, abs_mul, Nat.cast_one, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bounded z)).trans (discrepancy A B)
  | alice bit next ih =>
    simp only [run, leaves, Nat.cast_add, add_mul]
    rw [split A bit fun b x => ∑ y ∈ B, w x y * g ((next b).run x y)]
    exact (abs_add_le _ _).trans (add_le_add (ih _ _ _) (ih _ _ _))
  | bob bit next ih =>
    simp only [run, leaves, Nat.cast_add, add_mul]
    rw [sum_congr rfl fun x _ => split B bit fun b y => w x y * g ((next b).run x y), sum_add_distrib]
    exact (abs_add_le _ _).trans (add_le_add (ih _ _ _) (ih _ _ _))

/-- Lindsey's lemma, for any matrix whose rows are orthogonal and have squared length `N`. -/
theorem lindsey {X Y : Type*} [DecidableEq X] [Fintype Y] {H : X → Y → ℝ} {N : ℝ}
    (orthogonal : ∀ x x', ∑ y, H x y * H x' y = if x = x' then N else 0) (A : Finset X) (B : Finset Y) :
    |∑ x ∈ A, ∑ y ∈ B, H x y| ≤ √(A.card * B.card * N) := by
  have parseval : ∑ y, (∑ x ∈ A, H x y) ^ 2 = A.card * N :=
    calc ∑ y, (∑ x ∈ A, H x y) ^ 2 = ∑ x ∈ A, ∑ x' ∈ A, ∑ y, H x y * H x' y := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x ∈ A, N := sum_congr rfl fun x hx => by simp [orthogonal, hx]
      _ = A.card * N := by simp
  refine Real.abs_le_sqrt ?_
  rw [sum_comm]
  calc (∑ y ∈ B, ∑ x ∈ A, H x y) ^ 2 ≤ B.card * ∑ y ∈ B, (∑ x ∈ A, H x y) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ B.card * ∑ y, (∑ x ∈ A, H x y) ^ 2 := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = A.card * B.card * N := by rw [parseval]; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The rows of the Hadamard matrix `(-1)^⟨x, y⟩` are orthogonal. -/
theorem hadamard_orthogonal (x x' : ι → ZMod 2) :
    ∑ y, bitSign (x ⬝ᵥ y) * bitSign (x' ⬝ᵥ y) = if x = x' then 2 ^ Fintype.card ι else 0 := by
  simp only [bitSign_mul_bitSign]
  split_ifs with h
  · simp [h]
  -- Flipping a bit of `y` where `x` and `x'` differ negates every term.
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have flips : ∀ a b c d : ZMod 2, c ≠ d → (a + c = b + d ↔ ¬a = b) := by decide
  have shift := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : ι → ZMod 2))
    fun y => if x ⬝ᵥ y = x' ⬝ᵥ y then (1 : ℝ) else -1
  have negated (y : ι → ZMod 2) : (if x ⬝ᵥ (y + Pi.single i 1) = x' ⬝ᵥ (y + Pi.single i 1) then (1 : ℝ) else -1) =
      -if x ⬝ᵥ y = x' ⬝ᵥ y then 1 else -1 := by
    simp only [dotProduct_add, dotProduct_single, mul_one, flips _ _ _ _ hi]
    split_ifs <;> norm_num
  have := (sum_congr rfl fun y _ => negated y).symm.trans shift
  rw [sum_neg_distrib] at this
  linarith

/-- Lindsey's lemma for the inner product modulo 2. -/
theorem lindsey_innerProduct (A B : Finset (ι → ZMod 2)) :
    |∑ x ∈ A, ∑ y ∈ B, bitSign (x ⬝ᵥ y)| ≤ √(A.card * B.card * 2 ^ Fintype.card ι) :=
  lindsey hadamard_orthogonal A B

/-- If a public-coin protocol with `c` bits finds the inner product of two `n`-bit vectors with probability at least `1/2 + γ` on every
input, then `2γ √(2ⁿ) ≤ 2ᶜ`. -/
theorem innerProduct_lower_bound (μ : Law (Protocol (ι → ZMod 2) (ι → ZMod 2) (ZMod 2))) {c : ℕ} {γ : ℝ}
    (cost : ∀ P ∈ μ.support, P.cost ≤ c) (correct : ∀ x y, 1 / 2 + γ ≤ μ.pr fun P => x ⬝ᵥ y = P.run x y) :
    2 * γ * √(2 ^ Fintype.card ι) ≤ 2 ^ c := by
  set N : ℝ := 2 ^ Fintype.card ι with hN
  have N_pos : 0 < N := by positivity
  have card : (Fintype.card (ι → ZMod 2) : ℝ) = N := by simp [hN]
  have card_le (A : Finset (ι → ZMod 2)) : (A.card : ℝ) ≤ N := card ▸ Nat.cast_le.2 A.card_le_univ
  have discrepancy (A B : Finset (ι → ZMod 2)) : |∑ x ∈ A, ∑ y ∈ B, bitSign (x ⬝ᵥ y)| ≤ N * √N :=
    calc _ ≤ √(A.card * B.card * N) := lindsey_innerProduct A B
      _ ≤ √(N * N * N) := Real.sqrt_le_sqrt (by gcongr <;> exact card_le _)
      _ = N * √N := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self N_pos.le]
  have correlation : N * (N * (2 * γ)) ≤ 2 ^ c * (N * √N) :=
    calc N * (N * (2 * γ)) = ∑ _x : ι → ZMod 2, ∑ _y : ι → ZMod 2, 2 * γ := by
          simp only [sum_const, card_univ, nsmul_eq_mul, card]
      _ ≤ μ.ex fun P => ∑ x, ∑ y, bitSign (x ⬝ᵥ y) * bitSign (P.run x y) := by
          simp only [Law.ex_sum, bitSign_mul_bitSign, Law.ex_ite]
          exact sum_le_sum fun x _ => sum_le_sum fun y _ => by linarith [correct x y]
      _ ≤ 2 ^ c * (N * √N) := μ.ex_le_const_support fun P hP => by
          refine (le_abs_self _).trans ((P.correlation_le discrepancy (fun z => (abs_bitSign z).le) _ _).trans ?_)
          gcongr
          exact_mod_cast P.leaves_le_two_pow_cost.trans (Nat.pow_le_pow_right two_pos (cost P hP))
  refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ correlation) (mul_pos N_pos (Real.sqrt_pos.2 N_pos))
  linear_combination 2 * γ * N * Real.mul_self_sqrt N_pos.le

end Communication
