import ModThree.Rank.Pairs

/-!
# The random walk of the chain lengths (Step 3 of Theorem 5.1)

The paper counts the Jordan blocks of the leading part `M`. We keep track of the ranks of the powers of `M`, which hold
the same information and need no normal form. If all chains had the full length `p`, then `Mᵃ` would have rank
`1 - a / p` times the dimension. When a block is added, the relative rank of `Mᵃ` becomes at least an average of the old
ones at `a - 1`, `a` and `a + 1`. So here the random walk runs on the exponent `a`, from 0 to `p`. The paper's quantum
dimension `sin (πa / p) / sin (π / p)` is an eigenfunction of this walk, and a multiple of it bounds the shortfall.
Theorem 5.1 uses the result at `a = 1`.
-/

noncomputable section

namespace ModThree

open Matrix Kronecker Real

variable {p a : ℕ}

/-- The paper's quantum dimension. It is zero at `a = 0` and `a = p`, and at least 1 in between. -/
def quantumDim (p a : ℕ) : ℝ := sin (π / p * a) / sin (π / p)

theorem quantumDim_step (p a : ℕ) : quantumDim p a + quantumDim p (a + 2) = 2 * cos (π / p) * quantumDim p (a + 1) := by
  unfold quantumDim
  rw [show π / p * a = π / p * (a + 1 : ℕ) - π / p by push_cast; ring,
    show π / p * (a + 2 : ℕ) = π / p * (a + 1 : ℕ) + π / p by push_cast; ring, sin_add, sin_sub]
  ring

theorem one_le_quantumDim (pos : 0 < a) (lt : a < p) : 1 ≤ quantumDim p a := by
  have low : (1 : ℝ) ≤ a := by exact_mod_cast pos
  have high : (a : ℝ) + 1 ≤ p := by exact_mod_cast lt
  have angle : 0 < π / p := div_pos pi_pos (by linarith)
  have whole : π = π / p * p := (div_mul_cancel₀ _ (by linarith)).symm
  unfold quantumDim
  generalize π / p = t at *
  rw [one_le_div (sin_pos_of_pos_of_lt_pi angle (by nlinarith))]
  rcases le_total (t * a) (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by nlinarith)
  · rw [← sin_pi_sub (t * a)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by nlinarith)

/-- The factor of `ϑ` that a block contributes, if its leading part has relative rank `r`. -/
def decay (p : ℕ) (r : ℝ) : ℝ := 1 - 2 * r * (1 - cos (π / p))

theorem decay_nonneg {r : ℝ} (two_le : 2 ≤ p) (half : r ≤ 1 / 2) : 0 ≤ decay p r := by
  have : 0 ≤ cos (π / p) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, div_nonneg pi_pos.le p.cast_nonneg],
    div_le_div_of_nonneg_left pi_pos.le two_pos (by exact_mod_cast two_le)⟩
  unfold decay
  nlinarith [cos_le_one (π / p)]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [prime : Fact p.Prime]

/-- The ranks of the powers of `M` are nearly those of a map whose chains all have length `p`, with an error `ϑ`. -/
def LongChains (M : Matrix I I (ZMod p)) (ϑ : ℝ) : Prop :=
  ∀ a ≤ p, Fintype.card I * (1 - a / p - (1 - 1 / p) * ϑ * quantumDim p a) ≤ (M ^ a).rank

/-- At the two ends of the walk there is nothing to prove. -/
theorem longChains_of_interior {M : Matrix I I (ZMod p)} {ϑ : ℝ} (h : ∀ a, 0 < a → a < p →
    Fintype.card I * (1 - a / p - (1 - 1 / p) * ϑ * quantumDim p a) ≤ (M ^ a).rank) : LongChains M ϑ := fun a le => by
  rcases a.eq_zero_or_pos with rfl | pos
  · simp [quantumDim]
  rcases le.eq_or_lt with rfl | lt
  · simp [quantumDim, pos.ne']
  · exact h a pos lt

theorem longChains_zero : LongChains (0 : Matrix I I (ZMod p)) 1 := longChains_of_interior fun a pos lt => by
  have low : (1 / p : ℝ) ≤ a / p := by gcongr; exact_mod_cast pos
  have high : (a / p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast lt.le) p.cast_nonneg
  refine (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_).trans (Nat.cast_nonneg _)
  nlinarith [one_le_quantumDim pos lt]

/-- One more block multiplies the error by `1 - 2r (1 - cos (π / p))`. -/
theorem LongChains.step {N : Matrix I I (ZMod p)} {M : Matrix J J (ZMod p)} {ϑ r : ℝ} (hM : LongChains M ϑ) (nonneg : 0 ≤ ϑ)
    (square : N * N = 0) (rank : r * Fintype.card I ≤ N.rank) : LongChains (N ⊗ₖ 1 + 1 ⊗ₖ M) (decay p r * ϑ) := by
  refine longChains_of_interior fun a pos lt => ?_
  have slack : 0 ≤ Fintype.card J * ((1 - 1 / p) * ϑ * quantumDim p a * (1 - cos (π / p))) := by
    have : (0 : ℝ) ≤ 1 - 1 / p := sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast prime.out.pos) p.cast_nonneg)
    have := zero_le_one.trans (one_le_quantumDim pos lt)
    have := sub_nonneg.2 (cos_le_one (π / p))
    exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have unit : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_of_pos_of_lt pos lt)
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  refine le_trans ?_ (Nat.cast_le.2 (rank_pow_kroneckerSum square M unit))
  have pairs := mul_le_mul_of_nonneg_left (add_le_add (hM a (by omega)) (hM (a + 2) lt)) N.rank.cast_nonneg
  have singles := mul_le_mul_of_nonneg_left (hM (a + 1) lt.le) (unpaired N).cast_nonneg
  have spare := mul_le_mul_of_nonneg_left rank slack
  rw [eq_sub_of_add_eq (quantumDim_step p a)] at pairs
  rw [Fintype.card_prod, decay]
  rw [← unpaired_add square] at spare ⊢
  push_cast at pairs singles spare ⊢
  linear_combination pairs + singles + 2 * spare

end ModThree
