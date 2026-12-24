import Vrf.Hash.SelfSalt.Statement
/-! The page's figures at 136 bits. -/
namespace Vrf.Hash.SelfSalt

theorem choose_le {N B : ℕ} (h : N ≤ B) : (N.choose 32 : ℝ) ≤ N * (B ^ 31 / (Nat.factorial 32 : ℕ)) := by
  refine (Nat.choose_le_pow_div 32 N).trans ?_
  rw [pow_succ', mul_div_assoc]; push_cast
  have : (N : ℝ) ≤ B := by exact_mod_cast h
  gcongr
theorem heavy_le {N : ℕ} (h : N ≤ 2 ^ 129) : heavy 17 N ≤ N / 2 ^ 170 := by
  have := choose_le h
  unfold heavy loads
  calc _ ≤ ((2 ^ 161 * 256 ^ 17 : ℕ) : ℝ) * (N * (((2 ^ 129 : ℕ) : ℝ) ^ 31 / (Nat.factorial 32 : ℕ)) * (1 / 256 ^ 17) ^ 32) := by gcongr
    _ = N * (((2 ^ 161 * 256 ^ 17 : ℕ) : ℝ) * ((((2 ^ 129 : ℕ) : ℝ) ^ 31 / (Nat.factorial 32 : ℕ)) * (1 / 256 ^ 17) ^ 32)) := by ring
    _ ≤ N * (1 / 2 ^ 170) := by gcongr; norm_num [Nat.factorial]
    _ = _ := by ring
theorem heavyQ_le {N : ℕ} (h : N ≤ 2 ^ 63) : heavyQ 17 N ≤ N / 2 ^ 138 := by
  have := choose_le h
  have a : √(loads 17 : ℝ) ≤ 2 ^ 149 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num [loads]⟩
  have b : √(10 * (1 / 256 ^ 17)) ^ 32 = (10 * (1 / 256 ^ 17) : ℝ) ^ 16 := by
    rw [show 32 = 2 * 16 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  unfold heavyQ
  rw [b]
  calc _ ≤ (2 ^ 149 : ℝ) * (N * (((2 ^ 63 : ℕ) : ℝ) ^ 31 / (Nat.factorial 32 : ℕ)) * (10 * (1 / 256 ^ 17)) ^ 16) := by gcongr
    _ = N * (2 ^ 149 * ((((2 ^ 63 : ℕ) : ℝ) ^ 31 / (Nat.factorial 32 : ℕ)) * (10 * (1 / 256 ^ 17)) ^ 16)) := by ring
    _ ≤ N * (1 / 2 ^ 138) := by gcongr; norm_num [Nat.factorial]
    _ = _ := by ring
theorem heavyQ_nonneg (w N : ℕ) : 0 ≤ heavyQ w N := by unfold heavyQ; positivity
theorem heavy_nonneg (w N : ℕ) : 0 ≤ heavy w N := by unfold heavy; positivity
theorem figures : Figures := fun n => by
  have z : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a := heavy_le (N := n + 2) (by omega); have b := heavy_le (N := n + 32) (by omega)
    unfold forkBound pairBound
    push_cast at a b ⊢
    constructor <;> norm_num at a b ⊢ <;> linarith
  · have a := heavyQ_le (N := n + 2) (by omega); have b := heavyQ_le (N := n + 32) h
    have c : √(10 * (31 / 256 ^ 17)) ≤ (17.61 / 2 ^ 68 : ℝ) := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have l : ((n + 2 : ℕ) : ℝ) ≤ 2 ^ 63 := by exact_mod_cast (by omega : n + 2 ≤ 2 ^ 63)
    have d : √(10 * (31 / 256 ^ 17)) + heavyQ 17 (n + 2) ≤ 17.62 / 2 ^ 68 := by
      have : ((n + 2 : ℕ) : ℝ) / 2 ^ 138 ≤ 2 ^ 63 / 2 ^ 138 := by gcongr
      norm_num at this c a ⊢; linarith
    have p : pairBoundQ 17 n ≤ 8 * ((n + 2) * (17.62 / 2 ^ 68)) ^ 2 := by
      have := heavyQ_nonneg 17 (n + 2)
      unfold pairBoundQ; push_cast; gcongr
    have q : heavyQ 17 (n + 32) ^ 2 ≤ (16 * (n + 2) / 2 ^ 138) ^ 2 := by
      have := heavyQ_nonneg 17 (n + 32)
      gcongr; refine b.trans ?_; push_cast; gcongr; linarith
    have s : (0 : ℝ) ≤ (n + 2) ^ 2 := by positivity
    unfold forkBoundQ
    rw [mul_pow] at p; rw [div_pow, mul_pow] at q
    constructor <;> norm_num at p q ⊢ <;> linarith
end Vrf.Hash.SelfSalt
