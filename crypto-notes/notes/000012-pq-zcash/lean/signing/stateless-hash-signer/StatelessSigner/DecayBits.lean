import StatelessSigner.DecayAndEncoding
/-! Bits of the forgery bound past the limit; the inputs of Λ in the ledger's signer. -/
set_option exponentiation.threshold 600
namespace HashSigs
theorem Cover.bits_at (e b' : ℝ) (he : e ≤ (2 : ℝ) ^ (-b')) (h1 : 46 ≤ b') (h2 : b' ≤ 128) :
    (∀ c b : ℝ, 0 ≤ c → c ≤ (2 : ℝ) ^ b → b ≤ b' - 1 / 10000 → c * (1 / 2 ^ 192 + e) + 1 / 2 ^ 194 < 1) ∧
    ∀ q c b : ℝ, q ≤ (2 : ℝ) ^ b → 0 ≤ c → c ≤ 2 ^ 20 → b ≤ b' / 2 - 1 - 1 / 200 →
      2 * q * (√(1 / 2 ^ 192) + √e) + √(c * (1 / 2 ^ 192 + e) + 1 / 2 ^ 194) < 1 := by
  have m : ∀ {x y : ℝ}, x ≤ y → (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine ⟨fun c b c0 hc hb => ?_, fun q c b hq c0 hc hb => ?_⟩
  · have a : c * e ≤ 99994 / 100000 := by
      refine (mul_le_mul_of_nonneg_left he c0).trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
      rw [← Real.rpow_add (by norm_num)]
      have := Cover.rpow_rat (99994 / 100000) (by norm_num) 1 10000 (by norm_num) (by decide +kernel)
      push_cast at this
      exact (m (by linarith)).trans this
    have d : c ≤ 2 ^ 128 := hc.trans ((m (show b ≤ (128 : ℕ) by push_cast; linarith)).trans_eq (Real.rpow_natCast _ _))
    linarith
  · have s : √e ≤ (2 : ℝ) ^ (-b' / 2) := Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [sq, ← Real.rpow_add (by norm_num)]; exact he.trans (m (by linarith))⟩
    have a : q * √e ≤ 4985 / 10000 := by
      refine (mul_le_mul hq s (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add (by norm_num)]
      have := Cover.rpow_rat (4985 / 10000) (by norm_num) 201 200 (by norm_num) (by decide +kernel)
      push_cast at this
      exact (m (by linarith)).trans this
    have d : q ≤ 2 ^ 64 := hq.trans ((m (show b ≤ (64 : ℕ) by push_cast; linarith)).trans_eq (Real.rpow_natCast _ _))
    have f : √(1 / 2 ^ 192) = (1 / 2 ^ 96 : ℝ) := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
    have g : e ≤ 1 / 2 ^ 46 := he.trans ((m (show -b' ≤ -(46 : ℕ) by push_cast; linarith)).trans_eq (by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]))
    have k : c * e ≤ 2 ^ 20 * (1 / 2 ^ 46) := (mul_le_mul_of_nonneg_left g c0).trans (by gcongr)
    have l : √(c * (1 / 2 ^ 192 + e) + 1 / 2 ^ 194) ≤ 1 / 2 ^ 12 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [f]; linarith
/-- 119.5, 108.2, 80.3, 46.4 classical and 58.7, 53.1, 39.1, 22.2 quantum bits (c at most 2^20). -/
theorem ConcreteParams.decay_bits (U : Type) [Fintype U] (hU : crd U ≤ 2 ^ 30) {Q m : ℕ} {b bq : ℝ} (hQ : Q = m * 2 ^ 64)
    (h : (m, b, bq) ∈ [(2, 119.5, 58.7), (4, 108.2, 53.1), (16, 80.3, 39.1), (64, 46.4, 22.2)]) :
    let e := ConcreteParams.par.eps2 U Q
    (∀ c : ℝ, 0 ≤ c → c ≤ (2 : ℝ) ^ b → c * (1 / 2 ^ 192 + e) + 1 / 2 ^ 194 < 1) ∧
    ∀ q c : ℝ, q ≤ (2 : ℝ) ^ bq → 0 ≤ c → c ≤ 2 ^ 20 →
      2 * q * (√(1 / 2 ^ 192) + √e) + √(c * (1 / 2 ^ 192 + e) + 1 / 2 ^ 194) < 1 := by
  obtain ⟨d1, d2, d3, d4⟩ := ConcreteParams.decay U hU (Q := Q)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have := Cover.bits_at _ _ (d1 hQ) (by norm_num) (by norm_num)
    exact ⟨fun c x y => this.1 c _ x y (by norm_num), fun q c x y z => this.2 q c _ x y z (by norm_num)⟩
  · have := Cover.bits_at _ _ (d2 hQ) (by norm_num) (by norm_num)
    exact ⟨fun c x y => this.1 c _ x y (by norm_num), fun q c x y z => this.2 q c _ x y z (by norm_num)⟩
  · have := Cover.bits_at _ _ (d3 hQ) (by norm_num) (by norm_num)
    exact ⟨fun c x y => this.1 c _ x y (by norm_num), fun q c x y z => this.2 q c _ x y z (by norm_num)⟩
  · have := Cover.bits_at _ _ (d4 hQ) (by norm_num) (by norm_num)
    exact ⟨fun c x y => this.1 c _ x y (by norm_num), fun q c x y z => this.2 q c _ x y z (by norm_num)⟩
namespace WordVerifier
open TowerField Leaf ChainSigSet LedgerRules.ChainCircuits
/-- Secret s is value number (encS s).2.2 of the stream on the two words of encS s (distinct by encodings_injective). -/
theorem B9_enc (c id path q) (s : par.SecF) : let e := ConcreteParams.encS s.1
    (fns c id path).B9 q s =
      ((xof c q ⟨n64 e.1, n64 e.2.1, 0, 0⟩ Z [e.2.2 / 4]).flatMap four).getD (e.2.2 % 4) (0, 0) := by
  rcases s with ⟨⟨l, α, i⟩ | ⟨I, i, J⟩, h1, h2, h3⟩
  · have l12 : l < 12 := h1
    have i64 : i < 64 := h3
    simp only [fns, secOf, ConcreteParams.encS, n0, bits_low _ _ h2, ad_aw (show 9 < 16 by omega) (show l < 1024 by omega)
      (show 0 < 2 ^ 50 by omega), aw]
    interval_cases i <;> rfl
  · have i23 : i < 23 := h2
    have a : ofBits ((low 8 J).take 2) = J % 4 := by
      have j : J < 256 := h3
      revert J; decide +kernel
    simp only [fns, secOf, ConcreteParams.encS, n0, bits_low 64 _ h1, ad_aw (show 10 < 16 by omega) (show 0 < 1024 by omega)
      (show 512 * i < 2 ^ 50 by omega), aw, bits_drop, bits_low 8 _ h3, a]
    rfl
end WordVerifier
end HashSigs
