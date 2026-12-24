import OneKey.OnePermutation.BadKeys
import OneKey.Game.KeyLists
import OneKey.Numerics

/-!
# One permutation suffices

We give up `M ≈ n ^ (3r) · q ^ ((r + 1) / r)` keys. The others are good, and each of them loses `O(M / N)` of its ratio.
This proves the theorem for a uniform key from a short list, and any key distribution reduces to such a list.
-/

noncomputable section
namespace OneKey
open Cryptography Equiv Finset

namespace OnePermutation

/-- The choice of `base`, the paper's `1 / ρ`. -/
theorem exists_base {r : ℕ} {W q c M : ℝ} (hr : 1 ≤ r) (hW : 1 ≤ W) (hq : 1 ≤ q) (hc : 2 ≤ c)
    (hM : M = c * (W ^ r * q ^ ((r + 1) / r : ℝ))) :
    ∃ base, 2 ≤ base ∧ c * M ≤ base ^ (r + 1) ∧
      ∀ ℓ ≤ r, W ^ (ℓ + 1).choose 2 * q ^ (ℓ + 1) / M ^ ℓ * base ^ (ℓ + 1) ≤ M := by
  have r_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have q_pos : 0 < q := by linarith
  have c_pos : 0 < c := by linarith
  obtain ⟨s, hs, square⟩ : ∃ s : ℝ, 1 ≤ s ∧ s ^ 2 = W ^ r :=
    ⟨√(W ^ r), Real.one_le_sqrt.2 (one_le_pow₀ hW), Real.sq_sqrt (by positivity)⟩
  obtain ⟨z, hz, root, more⟩ : ∃ z : ℝ, 1 ≤ z ∧ z ^ r = q ∧ q ^ ((r + 1) / r : ℝ) = q * z :=
    ⟨q ^ (1 / r : ℝ), Real.one_le_rpow hq (by positivity),
      by rw [one_div, Real.rpow_inv_natCast_pow q_pos.le (by omega)],
      by rw [add_div, div_self r_pos.ne', Real.rpow_add q_pos, Real.rpow_one]⟩
  rw [← square, more] at hM
  have M_pos : 0 < M := by rw [hM]; positivity
  have two : 2 ≤ c * s := hc.trans (le_mul_of_one_le_right c_pos.le hs)
  refine ⟨c * s * z, two.trans (le_mul_of_one_le_right (by positivity) hz), ?_, fun ℓ le => ?_⟩
  · calc c * M = (c * s) ^ 2 * z ^ (r + 1) := by rw [hM, ← root]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)).trans
        (mul_pow _ _ _).ge
  · have half : W ^ (ℓ + 1).choose 2 ≤ s ^ (ℓ + 1) := by
      rw [← pow_le_pow_iff_left₀ (n := 2) (by positivity) (by positivity) two_ne_zero, pow_right_comm s, square, ← pow_mul,
        ← pow_mul, Nat.choose_two_right, mul_comm r]
      exact pow_le_pow_right₀ hW ((Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ le))
    calc _ ≤ s ^ (ℓ + 1) * q ^ (ℓ + 1) / M ^ ℓ * (c * s * z) ^ (ℓ + 1) := by gcongr
      _ = M := by
        rw [div_mul_eq_mul_div, ← mul_pow, ← mul_pow, show s * q * (c * s * z) = M by rw [hM]; ring, pow_succ,
          mul_div_cancel_left₀ _ (pow_pos M_pos ℓ).ne']

/-- The theorem for a uniform key from a set of at most `N` keys (Theorem 12.1). -/
theorem uniform_key {r : ℕ} (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n q : ℕ) (K : Type) [Fintype K] [Nonempty K] (γ : K → Fin (r + 1) → Block n),
      1 ≤ n → 1 ≤ q → Fintype.card K ≤ 2 ^ n → RareSums γ →
      Adv (unif K) (fun j => onePermutation (γ j)) q q ≤ C * (loss r n ^ r * q ^ ((r + 1) / r : ℝ)) / Fintype.card K := by
  obtain ⟨c, hc⟩ : ∃ c, c = rate r (sizeBound r (startSize r)) * wordCount r := ⟨_, rfl⟩
  have two : 2 ≤ c := by
    have := le_mul_of_one_le_right (rate_pos r (sizeBound r (startSize r))).le
      (Nat.one_le_cast.2 (show 1 ≤ wordCount r from Nat.mul_pos r.succ_pos Fintype.card_pos))
    linarith [le_rate r (sizeBound r (startSize r)), (sizeBound r (startSize r)).cast_nonneg (α := ℝ)]
  have c_pos : 0 < c := by linarith
  refine ⟨(c * (sizeBound r (startSize r) + 1) + (Fintype.card (LinkSet r) + 2 * wordCount r)) * c, by positivity,
    fun n q K _ _ γ hn hq hK rare => Adv_le_of_lt_one ?_⟩
  have hW : (n : ℝ) ≤ loss r n := by
    rw [loss]
    exact_mod_cast (Nat.le_mul_of_pos_left n (show 0 < 64 * r by omega)).trans (Nat.le_self_pow three_ne_zero _)
  have one : 1 ≤ loss r n := (Nat.one_le_cast.2 hn).trans hW
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  obtain ⟨M, hM⟩ : ∃ M, M = c * (loss r n ^ r * q ^ ((r + 1) / r : ℝ)) := ⟨_, rfl⟩
  obtain ⟨base, hbase, moderate, thin⟩ := exists_base hr one hq' two hM
  have large : loss r n ^ r * q ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hM ▸ le_mul_of_one_le_left (by positivity) (by linarith))
    exact Real.self_le_rpow_of_one_le hq' ((one_le_div (Nat.cast_pos.2 hr)).2 (by linarith))
  have n_le : n ≤ M :=
    ((hW.trans (le_self_pow₀ one (show r ≠ 0 by omega))).trans (le_mul_of_one_le_right (by positivity) hq')).trans large
  have M_pos : 0 < M := (Nat.cast_pos.2 hn).trans_le n_le
  have K_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have K_le : (Fintype.card K : ℝ) ≤ Fintype.card (Block n) := Nat.cast_le.2 (by simpa using hK)
  rw [mul_assoc _ c, ← hM, div_lt_one K_pos]
  intro nontrivial
  have regime : Regime r (startSize r) (Fintype.card (Block n)) base (wordCount r * M) := by
    refine ⟨hbase, one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos r.succ_pos Fintype.card_pos))
      ((Nat.one_le_cast.2 hn).trans n_le), ?_, ?_⟩ <;> rw [← mul_assoc, ← hc]
    · have : 0 ≤ (c * sizeBound r (startSize r) + (Fintype.card (LinkSet r) + 2 * wordCount r)) * M := by positivity
      linarith
    · exact moderate
  refine Adv_le_of_deficit fun D hD => ?_
  have hD : Within D fun _ => q := fun i => by cases i <;> exact hD _
  have each (ω) := (unif K).ex_le_add_pr (φ := fun j => deficit (onePermutation (γ j)) (history D ω))
    (bad := fun j => ¬Good γ (history D ω) base M j) (c := c * (sizeBound r (startSize r) + 1) * M / Fintype.card K)
    (by positivity) (fun _ => deficit_le_one _ _) fun j good =>
      ((not_not.1 good).deficit_le hr (consistent_history D ω) (fun i => (Nat.cast_le.2 (hD.card_table_le ω (i, true))).trans
        ((le_mul_of_one_le_left q.cast_nonneg (one_le_pow₀ one)).trans large)) regime).trans
        (div_le_div₀ (by positivity) (le_of_eq (by rw [hc]; ring)) K_pos K_le)
  have bad := rare.ex_card_bad_le hr hn hq hK hD (by linarith) large thin
  classical
  refine (Law.ex_mono _ each).trans ?_
  simp only [pr_unif, Law.ex_add, Law.ex_div_const, Law.ex_const]
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left n_le (Fintype.card (LinkSet r)).cast_nonneg]) K_pos.le

end OnePermutation

open OnePermutation in
/-- **Theorem 1.3.** -/
theorem one_permutation_suffices : OnePermutationSuffices := by
  intro r two
  have hr : 1 ≤ r := by omega
  obtain ⟨C, hC, uniform⟩ := uniform_key hr
  refine ⟨(2 * C + Fintype.card (LinkSet r)) * (64 * r) ^ (3 * r), fun n q δ keys hn hq rare => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = loss r n ^ r * q ^ ((r + 1) / r : ℝ) := ⟨_, rfl⟩
  refine le_of_le_of_eq (Adv_le_of_lt_one (ε := (2 * C + Fintype.card (LinkSet r)) * (Z * δ)) fun nontrivial => ?_)
    (by rw [hZ, loss, ← pow_mul, mul_pow _ (n : ℝ)]; ring)
  have least : 1 ≤ 2 ^ n * δ := by
    have := keys.pr_exists_le_card_mul_const fun a => rare _ a (isLinkSet_singleton 0)
    simpa using this
  have δ_pos : 0 < δ := pos_of_mul_pos_right (zero_lt_one.trans_le least) (by positivity)
  have one : 1 ≤ loss r n ^ r := one_le_pow₀ (le_trans (by norm_num) (le_loss hr hn))
  have le_Z : loss r n ^ r ≤ Z :=
    hZ ▸ le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (Nat.one_le_cast.2 hq) (by positivity))
  have Z_pos : 0 < Z := by linarith
  have small : Z * δ < 1 := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_of_le (by positivity) (Nat.one_le_cast.2 Fintype.card_pos))) nontrivial
  have δ_le : δ ≤ Z * δ := le_mul_of_one_le_left δ_pos.le (one.trans le_Z)
  have long := (large_of_loss_pow_le hr hn (le_Z.trans (le_of_mul_le_mul_right (small.le.trans least) δ_pos))).1
  -- The list has `⌊1 / δ⌋` keys.
  obtain ⟨m, m_pos, below, above⟩ : ∃ m : ℕ, 0 < m ∧ m * δ ≤ 1 ∧ 1 < (m + 1) * δ :=
    ⟨⌊1 / δ⌋₊, Nat.floor_pos.2 ((one_le_div δ_pos).2 (by linarith)), (le_div_iff₀ δ_pos).1 (Nat.floor_le (by positivity)),
      (div_lt_iff₀ δ_pos).1 (Nat.lt_floor_add_one _)⟩
  have : NeZero m := ⟨m_pos.ne'⟩
  have m_le : m ≤ 2 ^ n := by exact_mod_cast le_of_mul_le_mul_right (below.trans least) δ_pos
  rw [add_mul]
  refine (Adv_le_of_lists (n := n) (ε := 2 * C * (Z * δ)) (fun (t : LinkSet r × Block n) k => ∑ i ∈ t.1.val, k i = t.2)
    (fun t => rare _ _ t.1.2) below (by positivity) fun list few => ?_).trans (add_le_add le_rfl ?_)
  · refine (uniform n q (Fin m) list hn hq (by rwa [Fintype.card_fin]) fun S a => few (S, a)).trans ?_
    have half : 1 ≤ 2 * (m * δ) := by
      linarith [le_mul_of_one_le_left δ_pos.le (show (1 : ℝ) ≤ m from Nat.one_le_cast.2 m_pos)]
    rw [← hZ, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 m_pos)]
    linarith [le_mul_of_one_le_right (mul_nonneg hC Z_pos.le) half]
  · have factorial : (2 ^ n : ℝ) ^ 2 ≤ n.factorial := by
      exact_mod_cast ((Nat.pow_le_pow_right (Nat.two_pow_pos n) (show 2 ≤ 3 by omega)).trans
        (Nat.le_mul_of_pos_left _ (show 0 < 2 * n ^ 2 by positivity))).trans (factorial_large long)
    rw [Fintype.card_prod, Nat.cast_mul, mul_div_assoc, show (Fintype.card (Block n) : ℝ) = 2 ^ n by simp]
    refine mul_le_mul_of_nonneg_left (le_trans ((div_le_iff₀ (Nat.cast_pos.2 n.factorial_pos)).2 ?_) δ_le)
      (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_left factorial δ_pos.le,
      le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 ^ n by positivity) least]

end OneKey
