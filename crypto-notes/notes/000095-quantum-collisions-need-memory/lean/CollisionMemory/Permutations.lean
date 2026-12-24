import CollisionMemory.Reaction
import CollisionMemory.Loss
import CollisionMemory.Permutations.Hybrids
import CollisionMemory.Permutations.TwoToOne

/-!
# The collision problem and PRP/PRF switching (Section 9)

A random function has about `M` more collisions than a permutation. We add them one at a time, and hide each among positions
with independent values, where the bound on planted collisions applies. The hybrids are in the folder `Permutations`.
-/

noncomputable section
namespace CollisionMemory
open Finset Function Filter Real
variable {M T S h ℓ : ℕ}

theorem Parameters.unnoticed (p : Parameters M (M ^ 2) T S h ℓ) (small : W T S h ℓ / M ≤ 1) :
    Unnoticed M T S (W T S h ℓ / M) := by
  have cancel : W T S h ℓ / M * M = W T S h ℓ := div_mul_cancel₀ _ (Nat.cast_pos.2 (two_pos.trans_le p.two_le_M)).ne'
  refine ⟨fun accepts hX hZ => (accepts.abs_plantedEffect_le p hX hZ).trans_eq ?_, p.one_le_S.trans p.S_le_T,
    p.million_le_W.trans_eq cancel.symm, small⟩
  rw [Υ_sq, cancel]
  ring

theorem Unnoticed.switching [NeZero M] {ζ : ℝ} (u : Unnoticed M T S ζ) {a : (Fin M → Fin M) → ℝ} (accepts : Accepts T S a) :
    |(randomPermutation _).ex a - (unif _).ex a| ≤ 5 * ζ * logb 2 M ^ 2 ∧
      (Even M → |(randomTwoToOne _).ex a - (unif _).ex a| ≤ ζ * logb 2 M) := by
  obtain ⟨b, accepts', blind, value⟩ := accepts.exists_shuffled
  have card := Fintype.card_fin M
  rw [← withFree_all value, card]
  rw [card] at accepts'
  refine ⟨?_, fun even => ?_⟩
  · have singles := blind.eq_profile (empty_subset univ)
    rw [empty_val, zero_add, card_empty, card_univ, card, ← Multiset.map_id univ.val] at singles
    have permutation : shuffled a id = (randomPermutation _).ex a :=
      (Law.ex_congr _ fun σ => ex_unif_comp (law_mul_left σ) fun τ : Equiv.Perm (Fin M) => a τ).trans (Law.ex_const _ _)
    rw [← permutation, ← value, bag, singles]
    exact no_pairs_like_random u card accepts' blind
  · have : DecidablePred (IsTwoToOne (X := Fin M) (Y := Fin M)) := Classical.decPred _
    have pairs (f : Fin M → Fin M) (two : IsTwoToOne f) : shuffled a f = profile b (M / 2) (M / 2) := by
      obtain ⟨P, eq⟩ := two.exists_bag_eq
      have size := congrArg Multiset.card eq
      rw [bag, Multiset.card_map, Multiset.card_add, card_val, card_val, card_univ] at size
      rw [← value, eq, blind.eq_profile (Subset.refl P), show #P = M / 2 by omega]
    have mean : (randomTwoToOne _).ex a = (randomTwoToOne (Fin M)).ex fun _ => profile b (M / 2) (M / 2) := by
      rw [randomTwoToOne, Law.ex_cond (pr_twoToOne_pos even), Law.ex_cond (pr_twoToOne_pos even),
        ← ex_shuffled_on a IsTwoToOne isTwoToOne_shuffle]
      exact congrArg (· / _) (Law.ex_congr _ fun f => ite_congr rfl (pairs f) fun _ => rfl)
    rw [mean, Law.ex_const]
    exact all_pairs_like_random u card accepts' blind (by obtain ⟨n, hn⟩ := even; omega)

theorem Accepts.switching [NeZero M] {a : (Fin M → Fin M) → ℝ} (accepts : Accepts T S a) (p : Parameters M (M ^ 2) T S h ℓ) :
    |(randomPermutation _).ex a - (unif _).ex a| ≤ 5 * W T S h ℓ * logb 2 M ^ 2 / M ∧
      (Even M → |(randomTwoToOne _).ex a - (unif _).ex a| ≤ W T S h ℓ * logb 2 M / M) := by
  rw [show 5 * W T S h ℓ * logb 2 M ^ 2 / M = 5 * (W T S h ℓ / M) * logb 2 M ^ 2 by ring, mul_div_right_comm]
  rcases le_total (W T S h ℓ / M) 1 with small | large
  · exact (p.unnoticed small).switching accepts
  have at_most_one (μ ν : Law (Fin M → Fin M)) : |μ.ex a - ν.ex a| ≤ 1 :=
    abs_sub_le_of_nonneg_of_le (μ.const_le_ex accepts.nonneg) (μ.ex_le_const accepts.le_one) (ν.const_le_ex accepts.nonneg)
      (ν.ex_le_const accepts.le_one)
  have log : 1 ≤ logb 2 M := one_le_logb one_lt_two (mod_cast p.two_le_M)
  exact ⟨(at_most_one _ _).trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ log)),
    fun _ => (at_most_one _ _).trans (one_le_mul_of_one_le_of_one_le large log)⟩

/-- **Theorem 9.1.** -/
theorem switching_bound : SwitchingBound := fun _ _ _ _ _ _ p _ fits => fits.accepts.switching p

/-- Telling any two of the three distributions apart with advantage `p` needs `W lg² M = Ω(pM)`. -/
theorem Accepts.le_of_distinguishes [NeZero M] {a : (Fin M → Fin M) → ℝ} (accepts : Accepts T S a) (M2 : 2 ≤ M)
    (parameters : Parameters (M ^ 2) (M ^ 2) T S h ℓ) {p : ℝ} (hp : 0 < p)
    (success : p ≤ |(randomPermutation _).ex a - (unif _).ex a| ∨ Even M ∧ p ≤ |(randomTwoToOne _).ex a - (unif _).ex a| ∨
      Even M ∧ p ≤ |(randomTwoToOne _).ex a - (randomPermutation _).ex a|) :
    (M : ℝ) ^ 1 ≤ 10 / p * logb 2 M ^ 2 * W T S h ℓ := by
  obtain ⟨permutation, twoToOne⟩ :=
    accepts.switching (parameters.shrink M2 (Nat.le_self_pow two_ne_zero M) parameters.two_le_N le_rfl)
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have W0 := W_nonneg T S h ℓ
  have log : 1 ≤ logb 2 M := one_le_logb one_lt_two (mod_cast M2)
  have weaker : W T S h ℓ * logb 2 M / M ≤ 5 * W T S h ℓ * logb 2 M ^ 2 / M :=
    div_le_div_of_nonneg_right (mul_le_mul (by linarith) ((pow_one _).ge.trans (pow_le_pow_right₀ log one_le_two))
      (by linarith) (by linarith)) M0.le
  have bound : p / 2 ≤ 5 * W T S h ℓ * logb 2 M ^ 2 / M := by
    rcases success with success | ⟨even, success⟩ | ⟨even, success⟩
    · linarith
    · linarith [twoToOne even]
    · rw [abs_sub_comm] at permutation
      linarith [twoToOne even, abs_sub_le ((randomTwoToOne _).ex a) ((unif _).ex a) ((randomPermutation _).ex a)]
  rw [le_div_iff₀ M0] at bound
  rw [pow_one, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

/-- **Telling a permutation from a function needs `T²S ≥ M ^ (1 - o(1))`.** -/
theorem switching_tradeoff : SwitchingTradeoff := by
  intro p hp
  rw [← Nat.cast_one (R := ℝ)]
  refine tradeoff_of_bound 1 2 one_lt_two (10 / p) 2 ?_
  filter_upwards [eventually_ge_atTop 2] with M M2
  rintro _ T S h ℓ - parameters ⟨A, within, success⟩
  exact within.fits.accepts.le_of_distinguishes M2 parameters hp success

/-- **The collision problem needs `T²S ≥ M ^ (1 - o(1))`.** An algorithm for it tells a permutation from a two-to-one function. -/
theorem collision_problem_tradeoff : CollisionProblemTradeoff := by
  rw [CollisionProblemTradeoff, ← Nat.cast_one (R := ℝ)]
  refine tradeoff_of_bound 1 2 one_lt_two (10 / (1 / 3)) 2 ?_
  filter_upwards [eventually_ge_atTop 2] with M M2
  rintro _ T S h ℓ - parameters ⟨even, N, range, A, within, yes, no⟩
  let a (f : Fin M → Fin M) : ℝ := A.acceptance fun j => Fin.castLE range (f j)
  have accepts : Accepts T (min S T) a := within.fits.accepts.substitute id fun _ => Fin.castLE range
  have low : (randomPermutation _).ex a ≤ 1 / 3 :=
    (unif (Equiv.Perm (Fin M))).ex_le_const fun σ => no _ ((Fin.castLE_injective range).comp σ.injective)
  have high : 2 / 3 ≤ (randomTwoToOne _).ex a := Law.const_le_ex_support _ fun f hf =>
    yes _ (IsTwoToOne.relabel (f := f) ((Law.mem_support_cond (pr_twoToOne_pos even)).1 hf).2 (Fin.castLE_injective range) 1)
  exact accepts.le_of_distinguishes M2 parameters (by norm_num) (.inr (.inr ⟨even, le_trans (by linarith) (le_abs_self _)⟩))

end CollisionMemory
