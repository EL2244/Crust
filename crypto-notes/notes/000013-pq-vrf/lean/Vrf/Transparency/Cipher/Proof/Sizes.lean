import Vrf.Transparency.Cipher.Statement.Trees
import Vrf.Vole.Proof.Quantum.CipherSizes
/-! The numbers for salts of 96 bits and two proofs to a salt. -/
namespace Vrf.Transparency.Post.Ctr
open Fintype Vrf.Vole
theorem bound_le (F : Ciphered) (n : ℕ) {W : ℝ} (hN : card F.Seed = 2 ^ 128) (hB : card F.B = 2 ^ 96) (hA : card F.A = 1) (hh : F.h ≤ 2 ^ 13)
    (hn : 2 ≤ F.nb ∧ F.nb ≤ 512) (hl : (F.tree.1.leaves ++ F.tree.2.leaves).length ≤ 2 ^ 15) (hC : 2 ^ 256 ≤ card F.Com) (co : F.co.load = 0) (W0 : 0 ≤ W) :
    F.bound 2 n W (n.choose 3 / (2 ^ 96) ^ 2) ≤ cipherErr F.faker.stuck W n := by
  have h1 : (F.h : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hh
  have B : (card F.B : ℝ) = 2 ^ 96 := by exact_mod_cast hB
  have N : (card F.Seed : ℝ) = 2 ^ 128 := by exact_mod_cast hN
  have b : (F.blocks : ℝ) ≤ 514 * 2 ^ 15 := by exact_mod_cast Nat.mul_le_mul (by omega) hl
  have s : (F.h : ℝ) * (2 : ℕ) * card F.B / 2 ^ 128 ≤ 0.001 := by
    rw [B]; calc _ ≤ (2 : ℝ) ^ 13 * (2 : ℕ) * 2 ^ 96 / 2 ^ 128 := by gcongr
      _ ≤ _ := by norm_num
  have l : F.load 2 ≤ 4.001 / 2 ^ 128 := by rw [CipherTree.load, N]; gcongr; norm_num at s ⊢; linarith
  have c : F.clash 2 ≤ 1 / 2 ^ 100 := by
    rw [CipherTree.clash, N]
    calc _ ≤ (2 : ℝ) ^ 13 * ((2 : ℕ) + 2 ^ 13 + 0.001) / 2 ^ 128 + 514 * 2 ^ 15 * (4.001 / 2 ^ 128) := by
          have : 0 ≤ F.load 2 := by unfold CipherTree.load; positivity
          gcongr
      _ ≤ _ := by norm_num
  have k : F.classes ≤ 1 / 2 ^ 231 := by
    have a : (card (F.A × F.B) : ℝ) = 2 ^ 96 := by rw [card_prod, hA, one_mul, B]
    have c : ((F.tree.1.leaves ++ F.tree.2.leaves).length : ℝ) ≤ 2 ^ 15 := by exact_mod_cast hl
    have nb : (F.nb : ℝ) ≤ 512 := by exact_mod_cast hn.2
    have C : (2 : ℝ) ^ 256 ≤ card F.Com := by exact_mod_cast hC
    have M : (2 : ℝ) ^ 128 - 2 ^ 32 ≤ 2 ^ 128 - F.blocks := by linarith [show (514 : ℝ) * 2 ^ 15 ≤ 2 ^ 32 by norm_num]
    have p : ((2 : ℝ) ^ 128 / (2 ^ 128 - F.blocks)) ^ F.nb ≤ 2 := by
      have : (1 : ℝ) / 2 ≤ (1 + -(1 / 2 ^ 96)) ^ F.nb := le_trans (by nlinarith) (one_add_mul_le_pow (by norm_num) _)
      calc _ ≤ ((1 + -(1 / 2 ^ 96) : ℝ)⁻¹) ^ F.nb := by
            exact pow_le_pow_left₀ (div_nonneg (by positivity) (le_trans (by norm_num) M))
              ((div_le_div_of_nonneg_left (by positivity) (by norm_num) M).trans_eq (by norm_num)) _
        _ ≤ _ := by rw [inv_pow]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using this)
    have q : ((card F.Seed).choose 5 : ℝ) ≤ (2 ^ 128) ^ 5 / 120 := by rw [← N]; exact (choose_le_div ..).trans_eq (by norm_num [Nat.factorial])
    have M0 : (0 : ℝ) < 2 ^ 128 - F.blocks := lt_of_lt_of_le (by norm_num) M
    simp only [CipherTree.classes, N, a]
    have r1 : ((2 : ℝ) ^ 128 / (2 ^ 128 - F.blocks)) ^ F.nb / card F.Com ≤ 2 / 2 ^ 256 := div_le_div₀ (by norm_num) p (by positivity) C
    have r2 : (16 : ℝ) / (2 ^ 128 - F.blocks) ^ 2 ≤ 16 / (2 ^ 128 - 2 ^ 32) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) M _)
    have z1 : (0 : ℝ) ≤ (2 ^ 128 / (2 ^ 128 - F.blocks)) ^ F.nb / card F.Com :=
      div_nonneg (pow_nonneg (div_nonneg (by norm_num) M0.le) _) (Nat.cast_nonneg _)
    have z2 : (0 : ℝ) ≤ 16 / (2 ^ 128 - F.blocks) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    calc _ ≤ (2 : ℝ) ^ 96 * 2 ^ 15 * ((2 ^ 128) ^ 5 / 120) * ((2 / 2 ^ 256) ^ 4 + (16 / (2 ^ 128 - 2 ^ 32) ^ 2) ^ 4) := by gcongr
      _ ≤ _ := by norm_num
  have r1 : √(W * F.load 2) ≤ √(4.001 * W / 2 ^ 128) := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left l W0).trans_eq (by ring))
  have r2 : √(W * (16 / card F.Seed ^ 2)) = 4 * √W / 2 ^ 128 := by
    rw [N, Real.sqrt_mul W0, show (16 : ℝ) / (2 ^ 128) ^ 2 = (4 / 2 ^ 128) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  have r3 : ((F.h * n).choose 3 : ℝ) / (2 ^ 128) ^ 2 + n.choose 3 / (2 ^ 96) ^ 2 ≤ n ^ 3 / 2 ^ 194 := by
    have a := choose_le_div (F.h * n) 3
    have a' := choose_le_div n 3
    have : ((F.h * n : ℕ) : ℝ) ^ 3 ≤ (2 ^ 13 * n) ^ 3 := by push_cast; gcongr
    have n0 : (0 : ℝ) ≤ n ^ 3 := by positivity
    norm_num [Nat.factorial] at a a' this ⊢
    nlinarith
  have r4 : n * F.clash 2 ≤ n / 2 ^ 100 := (mul_le_mul_of_nonneg_left c n.cast_nonneg).trans_eq (by ring)
  rw [Ciphered.bound, co, r2, N, cipherErr, mul_zero, Real.sqrt_zero]
  norm_num at r3 r4 k r1 ⊢
  linarith
end Vrf.Transparency.Post.Ctr
