import KRW.Chains.LowerBound
import KRW.Chains.UpperBound
import KRW.Towers.Secure

/-!
# The two bounds meet (Proposition 10.8)

The number `m` must be large enough that the matrix products are negligible, and not so large that the encryption can be broken in
depth `O(m)`. Then a chain with as many links as fit into `2ᵐ` bits needs depth `2m`, and any `f` on top of it needs no more.
-/

noncomputable section

namespace KRW

open Filter

/-- **Proposition 10.8**, with the error terms written out. -/
theorem Chain.bounds_meet : ∃ K C : ℕ, ∀ m u : ℕ, 2 ≤ m → lg m ≤ u → 6 * u ≤ m → K * m ≤ Δ .depth u →
    let t := m * 2 ^ u
    let N := 2 ^ m / (3 * t ^ 2)
    Fintype.card (ChainBit N (2 ^ u) t) ≤ 2 ^ m ∧ (chain N (2 ^ u) t).NonConstant ∧
      2 * m - 16 * u ≤ lg (L (chain N (2 ^ u) t)) ∧ ∀ f : BoolFn (Fin m), D (f ⋄ chain N (2 ^ u) t) ≤ 2 * m + C * (lg m * u) := by
  obtain ⟨K, lower⟩ := chain_is_slow_to_open
  obtain ⟨C, upper⟩ := maximum_on_chains
  refine ⟨K, 2 * C, fun m u hm hu room deep => ?_⟩
  intro t N
  have one := one_le_lg hm
  have hl := Nat.two_pow_pos u
  have ht : 2 * 2 ^ u ≤ t := Nat.mul_le_mul_right _ hm
  have lg_t : lg t ≤ 2 * u := by linarith [show lg t ≤ _ from lg_mul_le m (2 ^ u), lg_two_pow u]
  -- A link has only `2^O(u)` bits, so `log N = m - O(u)`.
  have t_le : t ≤ 3 * t ^ 2 := by linarith [Nat.le_mul_self t, Nat.zero_le (t ^ 2)]
  have link : lg (3 * t ^ 2) ≤ 6 * u := by
    have : lg 3 ≤ 2 := by simpa using lg_le_of_le_pow (show 3 ≤ 2 ^ 2 by decide)
    have : lg (t ^ 2) = 2 * lg t := by simpa using lg_pow t 2
    linarith [lg_mul_le 3 (t ^ 2)]
  have hN : 1 ≤ N := Nat.div_pos (lg_le_natCast_iff.1 (link.trans (by exact_mod_cast room))) (by omega)
  have fits : N * (3 * t ^ 2) ≤ 2 ^ m := Nat.div_mul_le_self _ _
  have fills : 2 ^ m < 3 * t ^ 2 * (N + 1) := Nat.lt_mul_div_succ _ (by omega)
  have many : m ≤ lg N + 1 + 6 * u := by
    linarith [lg_mono fills.le, lg_two_pow m, lg_mul_le (3 * t ^ 2) (N + 1), lg_add_le le_rfl (lg_mono hN)]
  have few : lg (N * t) ≤ m := lg_le_natCast_iff.2 ((Nat.mul_le_mul_left N t_le).trans fits)
  refine ⟨(Chain.card_le hN hl ht).trans fits, Chain.nonConstant hN, ?_, fun f => (upper m N _ f hm hl).trans ?_⟩
  · have := (lg_mono (lower u t N ht hN ((mul_le_mul_of_nonneg_left few K.cast_nonneg).trans deep)).le).trans (lg_mul_le _ _)
    rw [lg_pow, show lg 4 = (2 : ℕ) from lg_two_pow 2] at this
    push_cast at this
    linarith
  · rw [max_eq_left ((lg_mono (Nat.le_mul_of_pos_right N (by omega))).trans few)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (show lg (m * 2 ^ u) ≤ _ from lg_t) (mul_nonneg C.cast_nonneg (lg_nonneg m))]

/-- **In the secure case, every `f` is almost free on top of a chain.** -/
theorem chain_almost_free (secure : Secure .depth (3 / 4)) : ∀ (M : Measure), ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    let l := 2 ^ ⌈(m : ℝ) ^ (3 / 4 : ℝ)⌉₊
    let t := m * l
    let N := 2 ^ m / (3 * t ^ 2)
    Fintype.card (ChainBit N l t) ≤ 2 ^ m ∧ (chain N l t).NonConstant ∧
      ∀ f : BoolFn (Fin m), M.of (f ⋄ chain N l t) ≤ M.of (chain N l t) + ε * m := by
  intro M ε hε
  obtain ⟨K, C, meet⟩ := Chain.bounds_meet
  filter_upwards [secure K, eventually_negligible (θ := 3 / 4) (by norm_num) (by norm_num) hε (C + 16),
    eventually_negligible (θ := 3 / 4) (by norm_num) (by norm_num) one_pos 6] with m deep ⟨hm, hu, negligible⟩ ⟨_, _, room⟩
  generalize ⌈(m : ℝ) ^ (3 / 4 : ℝ)⌉₊ = u at *
  have u_le : u ≤ lg m * u := le_mul_of_one_le_left u.cast_nonneg (one_le_lg hm)
  obtain ⟨short, nonConstant, lower, upper⟩ := meet m u hm hu (by exact_mod_cast (by linarith : 6 * (u : ℝ) ≤ m)) deep
  refine ⟨short, nonConstant, fun f => ((M.of_le_depth _).trans (upper f)).trans ?_⟩
  linarith [lower.trans (M.logSize_le_of _)]

end KRW
