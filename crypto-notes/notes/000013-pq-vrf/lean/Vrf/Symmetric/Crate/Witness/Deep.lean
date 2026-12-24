import Vrf.Symmetric.Crate.Proof.IdealFigure
/-! The range in queries of CrateRange ends where rounds outnumber requests. -/
namespace Vrf.Symmetric.AsconVrf
/-- The premise on W for two roots needs (4 d + 1) q d ≤ 2^113, so it fails for queries in sequence from d = 2^37 on. -/
theorem deep_range (In : Type) (u : Setting) (q d h n : ℕ) (hW : (4 * d + 1) * idealWork In u q d h n ≤ 2 ^ 115) :
    (4 * d + 1) * q * d ≤ 2 ^ 113 ∧ (d ≤ q → d < 2 ^ 37) := by
  have lo : 4 * ((q : ℝ) * max (d : ℝ) (n + 2 : ℕ)) ≤ idealWork In u q d h n := (work_le _ _ _ (by positivity) (by positivity)).1
  have m : (q : ℝ) * d ≤ q * max (d : ℝ) (n + 2 : ℕ) := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have r : (4 * (d : ℝ) + 1) * q * d ≤ 2 ^ 113 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 4 * ((q : ℝ) * d) ≤ idealWork In u q d h n by linarith)
      (show (0 : ℝ) ≤ 4 * d + 1 by positivity)]
  have a : (4 * d + 1) * q * d ≤ 2 ^ 113 := by exact_mod_cast r
  refine ⟨a, fun hq => lt_of_not_ge fun hd => ?_⟩
  have := Nat.mul_le_mul (Nat.mul_le_mul (show 4 * 2 ^ 37 + 1 ≤ 4 * d + 1 by omega) (hd.trans hq)) hd
  exact absurd (this.trans a) (by norm_num)
attribute [local irreducible] Vole.Cipher.nvHide in
/-- At the crate's sets and after 2^32 requests, the premise still holds for 2^36 queries in sequence and 2^70 classical ones. -/
theorem deep_holds (In : Type) (u : Setting) (cr : u.Crate) : ((4 * (2 ^ 36 : ℕ) + 1 : ℝ)) * idealWork In u (2 ^ 36) (2 ^ 36) (2 ^ 70) (2 ^ 32) ≤ 2 ^ 115 := by
  have v : (Vole.Cipher.nvHide (params In u) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast crate_calls In u cr
  have w : idealWork In u (2 ^ 36) (2 ^ 36) (2 ^ 70) (2 ^ 32) ≤ 2 ^ 75 := by
    refine (work_le _ _ _ (by positivity) (by positivity)).2.trans ?_
    rw [max_eq_left (by push_cast; norm_num)]; push_cast; linarith
  generalize idealWork .. = x at w ⊢
  push_cast; linarith
end Vrf.Symmetric.AsconVrf
