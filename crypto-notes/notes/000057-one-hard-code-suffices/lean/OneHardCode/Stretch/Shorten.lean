import OneHardCode.Degree.Tables
import Shared.LinearAlgebra.GrowthTactic

/-!
# A masked string has constant degree in a shorter one

Mask a string by a syndrome, cut the position of each error into a constant number of pieces, and write each piece in unary. The
result is polynomially shorter than the string, and every bit of the syndrome has constant degree in it. This can be repeated
until the string is hardly longer than the security parameter.

This is one iteration of Lemma 16.6. The repetitions are in the files that use it, `Stretch.Bits` and `Key.ShortKeys`.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Cryptography Fintype Filter

/-- Any `n` bits can be hidden as public forms of degree `j` in `n'` secret bits. -/
def Shortens (j n n' : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (x : Str n) (c : (Fin j → Fin n') → Str n) => ∃ y, x = codeword c (tensorPow (Fin j) y)

/-- Each of the `w + 1` positions has `j` pieces with `A` values. -/
theorem shortens_of_masks {N r w n n' j A : ℕ} {ε : ℝ} (h : Masks N r (w + 1) ε) (fits : n ≤ r) (pieces : N < A ^ j)
    (short : (w + 1) * (j * A) ≤ n') : Shortens j n n' ε := by
  have nonempty : Nonempty (Fin (w + 1) × Fin j × Fin A ↪ Fin n') := Function.Embedding.nonempty_of_card_le (by simpa using short)
  obtain ⟨name⟩ := nonempty
  refine ((h.more_errors (card_fin _).ge).lists (N := Fin n) (by simpa using fits) (Fin j → Fin A) (by simpa using pieces)).map id
    (fun list κ => ∑ i, ∑ a : Fin j → Fin A, if (fun t => name (i, t, a t)) = κ then list i a else 0) ?_
  rintro x list ⟨σ, eq⟩
  refine ⟨Function.extend name (fun q => if σ q.1 q.2.1 = q.2.2 then 1 else 0) 0, eq.trans ?_⟩
  simp only [codeword_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensorPow, name.injective.extend_apply,
    Fintype.prod_boole, ← funext_iff, ite_smul, one_smul, zero_smul]

/-- At `k` bits of security, each step shrinks the logarithm of the length by a constant factor, down to a length of about
`k ^ (1 + 1 / C)`. -/
theorem exists_shortening {C : ℕ} (h : MaskFamily C) (C0 : 0 < C) :
    ∃ t q : ℕ, 0 < q ∧ ∀ᶠ k : ℕ in atTop, ∃ σ₀, (4 * 2 ^ σ₀) ^ C ≤ k ^ (C + 1) ∧
      ∀ σ > σ₀, ∃ σ', (q + 1) * σ' ≤ q * σ ∧ Shortens (2 ^ t) (2 ^ σ) (2 ^ σ') (1 / 2 ^ k) := by
  obtain ⟨k₀, h⟩ := eventually_atTop.1 h
  obtain ⟨t, degree⟩ : ∃ t, 2 * ((4 * C + 3) * C) < 2 ^ t := ⟨_, Nat.lt_two_pow_self⟩
  obtain ⟨μ₀, constant, three⟩ : ∃ μ₀, (8 * C + 1) * 2 ^ t ≤ μ₀ ∧ 4 * C + 4 ≤ μ₀ := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨t, 4 * C + 3, by omega, ?_⟩
  filter_upwards [eventually_gt_atTop k₀, (by growth : ∀ᶠ k : ℕ in atTop, (4 * C + 4) * μ₀ + 2 ≤ Nat.log 2 k)] with k k0 large
  have lower := Nat.pow_log_le_self 2 (x := k) (by omega)
  have upper : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self one_lt_two k
  generalize Nat.log 2 k = L at *
  obtain ⟨d, d1, d2⟩ : ∃ d, d * C ≤ L ∧ L < C * (d + 1) := ⟨_, Nat.div_mul_le_self L C, Nat.lt_mul_div_succ L C0⟩
  obtain ⟨σ₀, start⟩ : ∃ σ₀, σ₀ + 2 = L + d := ⟨L + d - 2, by omega⟩
  refine ⟨σ₀, le_trans ?_ (Nat.pow_le_pow_left lower _), fun σ long => ?_⟩
  · rw [show 4 * 2 ^ σ₀ = 2 ^ (σ₀ + 2) by ring, start, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith)
  -- With `σ ≈ (4C + 4) μ`, take the code with about `2 ^ (4Cμ)` errors, and pieces of `μ` bits.
  obtain ⟨μ, μ1, μ2⟩ : ∃ μ, (4 * C + 4) * μ ≤ σ + (4 * C + 4) ∧ σ < (4 * C + 4) * μ :=
    ⟨_, by linarith [Nat.div_mul_le_self σ (4 * C + 4)], Nat.lt_mul_div_succ σ (by omega)⟩
  have big : μ₀ < μ := Nat.lt_of_mul_lt_mul_left (a := 4 * C + 4) (by omega)
  have secure : k ≤ 2 ^ (4 * C * μ + 3) := upper.le.trans (Nat.pow_le_pow_right two_pos
    (Nat.le_of_mul_le_mul_left (c := C + 1)
      (by linarith [Nat.mul_le_mul_left C (show L + d ≤ (4 * C + 4) * μ by omega)]) (by omega)))
  obtain ⟨B, rows, length, masks⟩ := h _ (k0.le.trans secure)
  rw [← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at length
  rw [← pow_mul, ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at rows
  refine ⟨(4 * C + 2) * μ, ?_, Hides.mono (shortens_of_masks (A := 2 ^ μ) (masks.more_errors (Nat.le_succ _)) ?_ ?_ ?_)
    (one_div_pow_le_one_div_pow_of_le one_le_two secure)⟩
  · have : (4 * C + 4) * μ₀ ≤ σ := by omega
    linarith [Nat.mul_le_mul_left (4 * C + 2) μ1, Nat.mul_le_mul_left (4 * C + 4) three]
  · exact Nat.pow_le_pow_right two_pos (μ2.le.trans (Nat.le_of_mul_le_mul_left (by linarith) C0))
  · rw [← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by
      linarith [Nat.mul_lt_mul_of_pos_left degree (show 0 < μ by omega), Nat.mul_le_mul_left C (show 1 ≤ μ by omega)])
  · calc (C * 2 ^ (4 * C * μ + 3) + 1) * (2 ^ t * 2 ^ μ) ≤ (C * 2 ^ (4 * C * μ + 3) + 2 ^ (4 * C * μ)) * (2 ^ t * 2 ^ μ) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left Nat.one_le_two_pow _)
      _ = (8 * C + 1) * 2 ^ t * 2 ^ ((4 * C + 1) * μ) := by ring
      _ ≤ 2 ^ μ * 2 ^ ((4 * C + 1) * μ) := Nat.mul_le_mul_right _ (constant.trans (big.trans Nat.lt_two_pow_self).le)
      _ = _ := by ring

end OneHardCode.Stretch
