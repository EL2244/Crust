import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # A tail bound for events of different probabilities

A variant of Lemma 12.13(d), with the arithmetic that applies it to the sample sets of Lemma 17.9. -/

open scoped Classical

noncomputable section
namespace Pke.LookupMatrices
open Finset

/-- If the probabilities of independent events add up to at least 2(T + t), then at most t of them occur with
probability at most 2^(−T). The proof applies Markov's inequality to 2^(−ξ), where ξ is the number of events that
occur. -/
theorem chern {ι Ω : Type} [Fintype ι] [Fintype Ω] [Nonempty Ω] (E : ι → Ω → Prop) [∀ i, DecidablePred (E i)] {T t : ℕ}
    (h : 2 * Fintype.card Ω * (T + t) ≤ ∑ i, #(univ.filter (E i))) :
    Rare T fun ω : ι → Ω => #(univ.filter fun i => E i (ω i)) ≤ t := by
  -- The product of the φ i is 2^(−ξ), where ξ is the number of events that occur.
  let φ (i : ι) (ω : Ω) : ℝ := if E i ω then 1 / 2 else 1
  have W : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have nonneg (i ω) : 0 ≤ φ i ω := by simp only [φ]; split_ifs <;> positivity
  -- An event of probability p contributes a factor 1 − p/2 ≤ exp(−p/2) to the mean.
  have factor (i) : (unif Ω).ex (φ i) ≤ Real.exp (-(#(univ.filter (E i)) / (2 * Fintype.card Ω))) := by
    have affine : φ i = fun ω => 1 - 1 / 2 * if E i ω then 1 else 0 := by
      funext ω
      simp only [φ]
      split_ifs <;> norm_num
    have half : (#(univ.filter (E i)) : ℝ) / (2 * Fintype.card Ω) =
        1 / 2 * (#(univ.filter (E i)) / Fintype.card Ω) := by field_simp
    rw [affine, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, pr_unif]
    linarith [Real.add_one_le_exp (-(#(univ.filter (E i)) / (2 * Fintype.card Ω)))]
  -- By independence, the mean of 2^(−ξ) is at most 2^(−T − t).
  have moment : ((unif (ι → Ω)).ex fun ω => ∏ i, φ i (ω i)) ≤ 1 / 2 ^ (T + t) :=
    calc ((unif (ι → Ω)).ex fun ω => ∏ i, φ i (ω i)) = ∏ i, (unif Ω).ex (φ i) := ex_unif_prod (Ω := fun _ : ι => Ω) φ
      _ ≤ ∏ i, Real.exp (-(#(univ.filter (E i)) / (2 * Fintype.card Ω))) :=
          prod_le_prod₀ (fun i _ => Law.ex_nonneg _ _ (nonneg i)) fun i _ => factor i
      _ ≤ Real.exp (-(T + t : ℕ)) := by
          rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff, ← sum_div,
            le_div_iff₀ (by positivity), mul_comm]
          exact_mod_cast h
      _ ≤ 1 / 2 ^ (T + t) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) (two_pow_le_exp _)
  -- Markov's inequality for the event 2^(−ξ) ≥ 2^(−t).
  calc _ ≤ (unif (ι → Ω)).pr fun ω => (1 / 2) ^ t ≤ ∏ i, φ i (ω i) := by
        refine Law.pr_mono _ fun ω hω => ?_
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hω
    _ ≤ 1 / 2 ^ (T + t) / (1 / 2) ^ t :=
        (Law.pr_ge_le _ (fun ω => prod_nonneg fun i _ => nonneg i (ω i)) (by positivity)).trans (by gcongr)
    _ = 1 / 2 ^ T := by
        rw [pow_add, one_div_pow]
        field_simp

/-- The hypothesis of `chern` in the choice of the sample sets. The exponent T = 1 + y + s(l + 3) + N is large enough
for a union bound over 2^(s(l + 3)) sets of size s and 2^N sets of indices. -/
theorem tile_num {W l s n N t z y : ℕ} (hl : 128 ≤ l) (s1 : 1 ≤ s) (hy : y ≤ s) (hN : N ≤ 8 * n) (hW : 128 * l * W ≤ N)
    (hs : 512 * W ≤ s) (ht : 32 * (W * t) ≤ n * s) (hz : s ≤ 2 * z) :
    2 * W * (1 + y + s * (l + 1 + 2) + N + t) ≤ n * z := by
  -- Each of the three parts of the left side is at most a small multiple of ns, and ns ≤ 2nz.
  have a1 : 16 * l * W * s ≤ n * s := Nat.mul_le_mul_right _ (by rw [mul_assoc] at *; omega)
  have a2 : n * (512 * W) ≤ n * s := Nat.mul_le_mul_left _ hs
  have a3 : W * N ≤ W * (8 * n) := Nat.mul_le_mul_left _ hN
  have a4 : n * s ≤ n * (2 * z) := Nat.mul_le_mul_left _ hz
  have a5 : 128 * s ≤ l * s := Nat.mul_le_mul_right _ hl
  have a6 : W * (1 + y + s * (l + 1 + 2)) ≤ W * (2 * (l * s)) :=
    Nat.mul_le_mul_left _ (by rw [mul_add, mul_add, mul_comm s l]; omega)
  -- With the products written in one way, the rest is linear.
  have e1 : 2 * W * (1 + y + s * (l + 1 + 2) + N + t) =
      2 * (W * (1 + y + s * (l + 1 + 2))) + 2 * (W * N) + 2 * (W * t) := by ring
  have e2 : W * (2 * (l * s)) = 2 * (l * W * s) := by ring
  have e3 : 16 * l * W * s = 16 * (l * W * s) := by ring
  have e4 : n * (512 * W) = 512 * (W * n) := by ring
  have e5 : W * (8 * n) = 8 * (W * n) := by ring
  have e6 : n * (2 * z) = 2 * (n * z) := by ring
  omega

end Pke.LookupMatrices
