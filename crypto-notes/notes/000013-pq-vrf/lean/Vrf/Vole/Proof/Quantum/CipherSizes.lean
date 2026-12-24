import Vrf.Vole.Statement.QuantumCipher
/-! # The numbers for trees from a cipher -/
namespace Vrf.Vole
open Fintype
theorem choose_le_div (n k : ℕ) : (n.choose k : ℝ) ≤ n ^ k / k.factorial := Nat.choose_le_pow_div k n
theorem classes_last {a b c d e : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (e0 : 0 ≤ e) (ha : a ≤ 2 ^ 224) (hb : b ≤ 2 ^ 30)
    (hc : c ≤ (2 ^ 128) ^ 5 / 120) (hd : d ≤ 2 / 2 ^ 256) (he : e ≤ 16 / (2 ^ 128 - 2 ^ 32) ^ 2) : a * b * c * (d ^ 4 + e ^ 4) ≤ 1 / 2 ^ 118 := by
  have this (x y z u v : ℝ) (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ u) (he : e ≤ v) (x0 : 0 ≤ x) :
      a * b * c * (d ^ 4 + e ^ 4) ≤ x * y * z * (u ^ 4 + v ^ 4) := by
    have := b0.trans hb; have := c0.trans hc
    gcongr
  exact (this _ _ _ _ _ ha hb hc hd he (by norm_num)).trans (by norm_num)
theorem Ciphered.sizes : CipherSizes := by
  intro F μ hN hh hμ hB
  have h1 : (F.h : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hh
  have h2 : (μ : ℝ) ≤ 100 := by exact_mod_cast hμ
  have h3 : (card F.B : ℝ) ≤ 2 ^ 108 := by exact_mod_cast hB
  have N : (card F.Seed : ℝ) = 2 ^ 128 := by exact_mod_cast hN
  have s : (F.h : ℝ) * μ * card F.B / 2 ^ 128 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc _ ≤ (2 : ℝ) ^ 10 * 100 * 2 ^ 108 := by gcongr
      _ ≤ _ := by norm_num
  have l : F.load μ ≤ (2 * μ + 1) / 2 ^ 128 := by rw [CipherTree.load, N]; gcongr
  refine ⟨l, ?_, fun hA hb hn hC => ?_, (div_le_div_of_nonneg_right (choose_le_div ..) (by positivity)).trans (by norm_num [Nat.factorial])⟩
  · rw [CipherTree.clash, N]
    refine add_le_add ?_ (by gcongr)
    calc _ ≤ (2 : ℝ) ^ 10 * (100 + 2 ^ 10 + 1) / 2 ^ 128 := by gcongr
      _ ≤ _ := by norm_num
  · rcases Nat.eq_zero_or_pos (F.tree.1.leaves ++ F.tree.2.leaves).length with e | e
    · simp [CipherTree.classes, e]
    have a : (card (F.A × F.B) : ℝ) ≤ 2 ^ 224 := by exact_mod_cast hA
    have b : (F.blocks : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hb
    have c : ((F.tree.1.leaves ++ F.tree.2.leaves).length : ℝ) ≤ 2 ^ 30 := by
      have : 4 * (F.tree.1.leaves ++ F.tree.2.leaves).length ≤ 2 ^ 32 := (Nat.mul_le_mul_right _ (by omega)).trans hb
      exact_mod_cast (by omega : _ ≤ 2 ^ 30)
    have nb : (F.nb : ℝ) ≤ 2 ^ 32 := by
      have : 2 + F.nb ≤ 2 ^ 32 := (Nat.le_mul_of_pos_right _ e).trans hb
      exact_mod_cast (by omega : F.nb ≤ 2 ^ 32)
    have C : (2 : ℝ) ^ 256 ≤ card F.Com := by exact_mod_cast hC
    have M : (2 : ℝ) ^ 128 - 2 ^ 32 ≤ 2 ^ 128 - F.blocks := by linarith
    have p : ((2 : ℝ) ^ 128 / (2 ^ 128 - F.blocks)) ^ F.nb ≤ 2 := by
      have : (1 : ℝ) / 2 ≤ (1 + -(1 / 2 ^ 96)) ^ F.nb := le_trans (by nlinarith) (one_add_mul_le_pow (by norm_num) _)
      calc _ ≤ ((1 + -(1 / 2 ^ 96) : ℝ)⁻¹) ^ F.nb := by
            exact pow_le_pow_left₀ (div_nonneg (by positivity) (le_trans (by norm_num) M))
              ((div_le_div_of_nonneg_left (by positivity) (by norm_num) M).trans_eq (by norm_num)) _
        _ ≤ _ := by rw [inv_pow]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using this)
    have q : ((card F.Seed).choose 5 : ℝ) ≤ (2 ^ 128) ^ 5 / 120 := by rw [← N]; exact (choose_le_div ..).trans_eq (by norm_num [Nat.factorial])
    have M0 : (0 : ℝ) < 2 ^ 128 - F.blocks := lt_of_lt_of_le (by norm_num) M
    simp only [CipherTree.classes, N]
    have r1 : ((2 : ℝ) ^ 128 / (2 ^ 128 - F.blocks)) ^ F.nb / card F.Com ≤ 2 / 2 ^ 256 := div_le_div₀ (by norm_num) p (by positivity) C
    have r2 : (16 : ℝ) / (2 ^ 128 - F.blocks) ^ 2 ≤ 16 / (2 ^ 128 - 2 ^ 32) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) M _)
    have z1 : (0 : ℝ) ≤ (2 ^ 128 / (2 ^ 128 - F.blocks)) ^ F.nb / card F.Com :=
      div_nonneg (pow_nonneg (div_nonneg (by norm_num) M0.le) _) (Nat.cast_nonneg _)
    have z2 : (0 : ℝ) ≤ 16 / (2 ^ 128 - F.blocks) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    exact classes_last (Nat.cast_nonneg _) (Nat.cast_nonneg _) z1 z2 a c q r1 r2
end Vrf.Vole
