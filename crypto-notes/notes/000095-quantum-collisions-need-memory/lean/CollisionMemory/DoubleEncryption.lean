import CollisionMemory.Reaction
import CollisionMemory.Loss
import CollisionMemory.DoubleEncryption.Reduction
import Shared.Probability.Birthday
import Shared.Probability.Part

/-! # Double encryption (Proposition 8.1) -/

noncomputable section
namespace CollisionMemory
open Finset Function Filter

/-- The bound on planted collisions holds for values of any length, such as whole permutations. Let the coins hold a list of
`M⁴` random values, and let the input point into the list. Two positions rarely point to the same entry. -/
theorem Accepts.abs_plantedEffect_le_of_long_values {Y : Type} [Fintype Y] [Nonempty Y] {M T S h ℓ : ℕ}
    {a : (Fin M → Y) → ℝ} (accepts : Accepts T S a) (p : Parameters M (M ^ 4) T S h ℓ) :
    |plantedEffect a| ≤ 45 * Υ T S h ℓ ^ 2 + 2 := by
  have : Nonempty (Fin (M ^ 4)) := ⟨⟨0, two_pos.trans_le p.two_le_N⟩⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (two_pos.trans_le p.two_le_M)
  let listed (f : Fin M → Fin (M ^ 4)) : ℝ := (unif (Fin (M ^ 4) → Y)).ex fun F => a fun j => F (f j)
  have short : Accepts T S listed := .mix _ fun F : Fin (M ^ 4) → Y => accepts.substitute id fun _ => F
  have alike {φ : (Fin M → Y) → ℝ} (bounded : ∀ f, |φ f| ≤ 1) :
      |(unif (Fin M → Y)).ex φ - (unif (Fin M → Fin (M ^ 4))).ex fun f =>
        (unif (Fin (M ^ 4) → Y)).ex fun F => φ fun j => F (f j)| ≤ 2 / (M : ℝ) ^ 2 := by
    classical
    rw [← Law.ex_const (unif (Fin M → Fin (M ^ 4))) ((unif (Fin M → Y)).ex φ)]
    refine (Law.abs_ex_sub_le _ (e := fun f => if ¬Injective f then 2 else 0) fun f => ?_).trans ?_
    · by_cases injective : Injective f
      · rw [ite_eq_right (not_not.2 injective), ex_unif_comp (law_restrict injective) φ, sub_self, abs_zero]
      · rw [ite_eq_left injective]
        exact (abs_sub _ _).trans ((add_le_add (Law.abs_ex_le_const _ bounded)
          (Law.abs_ex_le_const _ fun _ => bounded _)).trans_eq one_add_one_eq_two)
    · have rare := pr_not_injective (ι := Fin M) (α := Fin (M ^ 4))
      rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at rare
      rw [Law.ex_ite, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_right rare zero_le_two).trans_eq (by field_simp)
  have close : |plantedEffect a - plantedEffect listed| ≤ ∑ _i : Fin M, ∑ _j : Fin M, 2 / (M : ℝ) ^ 2 := by
    have look_up (F : Fin (M ^ 4) → Y) (f : Fin M → Fin (M ^ 4)) (j y) :
        (fun l => F (update f j y l)) = update (fun l => F (f l)) j (F y) := comp_update F f j y
    simp only [plantedEffect, listed, look_up, ← sum_sub_distrib, ← Law.ex_sub]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    exact alike (φ := fun f => a (update f j (f i)) - a f) fun f =>
      abs_sub_le_of_nonneg_of_le (accepts.nonneg _) (accepts.le_one _) (accepts.nonneg f) (accepts.le_one f)
  have two : ∑ _i : Fin M, ∑ _j : Fin M, 2 / (M : ℝ) ^ 2 = 2 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith [short.abs_plantedEffect_le p (Fintype.card_fin _).le (Fintype.card_fin _).le,
    abs_sub_abs_le_abs_sub (plantedEffect a) (plantedEffect listed)]

/-- **Proposition 8.1(b).** -/
theorem double_encryption_bound : DoubleEncryptionBound := by
  intro M n T S h ℓ _ p A fits
  let a (ϖ : Equiv.Perm (Fin n)) := (A ϖ).acceptance
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have plain : Accepts T S (plainAttack a) := .mix _ fun ϖ => (fits ϖ).accepts
  have twisted (side : Fin M → Bool) : Accepts T S (twistedAttack a side) :=
    .mix _ fun ϖ => (fits ϖ).accepts.substitute id fun k => twist ϖ (side k)
  have different : |sumPairs (doubleGain a)| ≤ W T S h ℓ := by
    have first := (unif (Fin M → Bool)).abs_ex_le_const fun side => (twisted side).abs_plantedEffect_le_of_long_values p
    have second := plain.abs_plantedEffect_le_of_long_values p
    have T1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (p.one_le_S.trans p.S_le_T))
    rw [Υ_sq, abs_le] at first second
    rw [sumPairs_doubleGain, abs_le]
    constructor <;> linarith [p.million_le_W, first.1, first.2, second.1, second.2]
  have equal : |∑ i, doubleGain a i i| ≤ M := by
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun _ => 1) fun i _ => ?_)).trans_eq (by simp)
    refine Law.abs_ex_sub_le_const _ fun E => ?_
    have : Accepts T S (a (E i * E i)) := (fits _).accepts
    exact abs_sub_le_of_nonneg_of_le (this.nonneg E) (this.le_one E) (plain.nonneg E) (plain.le_one E)
  have mean : doubleEncryptionAdvantage A = |(unif (Fin M × Fin M)).ex fun k => doubleGain a k.1 k.2| := by
    simp only [doubleEncryptionAdvantage, doubleGain, Law.ex_sub, Law.ex_const]
    rw [Law.ex_comm (unif (Fin M × Fin M))]
    rfl
  rw [sumPairs_eq] at different
  rw [mean, ex_unif, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, abs_div,
    abs_of_pos (mul_pos M0 M0), div_le_iff₀ (mul_pos M0 M0),
    show (W T S h ℓ / M ^ 2 + 2 / M) * (M * M) = W T S h ℓ + 2 * M by field_simp]
  dsimp only
  linarith [abs_sub_abs_le_abs_sub (∑ i, ∑ j, doubleGain a i j) (∑ i, doubleGain a i i)]

/-- **Breaking double encryption needs `T²S ≥ M ^ (2 - o(1))`.** -/
theorem double_encryption_tradeoff : DoubleEncryptionTradeoff := by
  intro p hp
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num]
  refine tradeoff_of_bound 2 4 (by norm_num) (2 / p) 0 ?_
  have large (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) := by growth
  filter_upwards [large (4 / p), eventually_ge_atTop 2] with M many M2
  rintro _ T S h ℓ - parameters ⟨n, A, within, success⟩
  have bound := double_encryption_bound M n T _ h ℓ
    (parameters.shrink M2 (Nat.le_self_pow (by norm_num) M) parameters.two_le_N le_rfl) A fun ϖ => (within ϖ).fits
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have error : 2 / (M : ℝ) ≤ p / 2 := (div_le_iff₀ M0).2 (by linarith [(div_le_iff₀ hp).1 many])
  have := (le_div_iff₀ (pow_pos M0 2)).1 (show p / 2 ≤ W T (min S T) h ℓ / M ^ 2 by linarith)
  rw [pow_zero, mul_one, div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

end CollisionMemory
