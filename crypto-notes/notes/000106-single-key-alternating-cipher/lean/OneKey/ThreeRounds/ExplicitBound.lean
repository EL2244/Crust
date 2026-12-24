import OneKey.Statements
import OneKey.Game.Advantage
import OneKey.Ratio.RatioLemma
import OneKey.ThreeRounds.Bias
import OneKey.ThreeRounds.LengthFour

/-!
# The explicit bound

Each position of the cycle contributes to the deficit of a key: in full if a chain of length four starts there, and
otherwise a little for each chain of length two or three. We know the mean of all three over the keys, and the advantage
is at most the mean deficit.
-/

noncomputable section
namespace OneKey
open Cryptography Equiv Finset Real

namespace ThreeRounds

variable {ι K X A : Type} [DecidableEq ι] [Fintype X] [DecidableEq X] {n q r : ℕ}

/-- What the chains that start at position `i` add to the deficit of the key `k`. -/
def contribution (n q : ℕ) (w : Word ι K X) (h : History ι X) (k : K) (i : ℕ) : ℝ :=
  (if 0 < w.chains h k i (i + 4) then 1 else 0) +
    (peak n q / 2 ^ n / 30 + 11 / 5 / √(2 ^ n) * w.chains h k i (i + 2) + 8 / 2 ^ n * (q * w.chains h k i (i + 3)))

/-- The deficit of a key without a chain of length four, which has `m₂` and `m₃` chains of lengths two and three in all. -/
theorem deficit_le_of_short {D : QueryAlg (Query (Fin r) X) X A} (S : Setting n q D) (hr : 3 ≤ r)
    (φ : K → Fin (r + 1) → Perm X) (k : K) (ω : World (Option (Fin r)) X) {m₂ m₃ : ℝ}
    (two : m₂ = ∑ i ∈ range (r + 1), ((cycle φ).chains (history D ω) k i (i + 2) : ℝ))
    (three : m₃ = ∑ i ∈ range (r + 1), ((cycle φ).chains (history D ω) k i (i + 3) : ℝ))
    (four : ∀ i ≤ r, (cycle φ).chains (history D ω) k i (i + 4) = 0) :
    deficit (sequential (φ k)) (history D ω) ≤ 24 * (peak n q / 2 ^ n) ^ 2 + 32 * (peak n q / 2 ^ n) * (m₂ / √(2 ^ n)) +
      4 * (m₂ / √(2 ^ n)) ^ 2 + 8 / 2 ^ n * (q * m₃) := by
  have consistent := consistent_history D ω
  have table_le := S.within.card_table_le ω
  have ratio := deficit_le_chains φ k consistent fun i => by
    linarith [table_le (none, true), table_le (some i, true), S.four_mul_le, S.card]
  rw [show (Fintype.card X : ℝ) = 2 ^ n by exact_mod_cast S.card] at ratio
  set c := (cycle φ).chains (history D ω) k
  have shorter {i j l : ℕ} (long : i + l ≤ j) : c i j ≤ c i (i + l) :=
    (cycle φ).chains_anti k consistent le_rfl (by omega) long
  have total (l i j : ℕ) (hi : i ≤ r) (long : i + l ≤ j) :
      2 * (c i j : ℝ) / 2 ^ n ≤ 2 * (∑ i ∈ range (r + 1), (c i (i + l) : ℝ)) / 2 ^ n := by
    gcongr
    exact (Nat.cast_le.2 (shorter long)).trans
      (single_le_sum (f := fun i => (c i (i + l) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_range.2 (by omega)))
  have short : Short (fun i j => 2 * c i j / 2 ^ n) r (2 * q / 2 ^ n) (2 * m₂ / 2 ^ n) (2 * m₃ / 2 ^ n) :=
    { nonneg := fun _ _ => by positivity
      one := fun i j _ lt => by gcongr; exact ((cycle φ).chains_le_card_table k lt).trans (table_le _)
      two := two ▸ total 2
      three := three ▸ total 3
      four := fun i j hi long => by simp [Nat.le_zero.1 (four i hi ▸ shorter long)]
      sparse := by rw [← mul_div_assoc]; exact div_le_one_of_le₀ (by linarith [S.ratio, S.le_q]) (by positivity) }
  have cuts := mul_le_mul_of_nonneg_left (short.sum_cuts_le hr (by rw [two, mul_sum, sum_div])
    (by rw [three, mul_sum, sum_div]))
    (by positivity : (0 : ℝ) ≤ 2 ^ n / 2)
  refine ratio.trans (le_trans (le_of_eq ?_) (cuts.trans_eq ?_))
  · simp only [mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by field_simp
  · obtain ⟨s, pos, hs⟩ : ∃ s : ℝ, 0 < s ∧ 2 ^ n = s ^ 2 := ⟨√(2 ^ n), by positivity, (sq_sqrt (by positivity)).symm⟩
    rw [peak, hs, sqrt_sq pos.le]
    field_simp
    ring

theorem deficit_le_sum_contribution {D : QueryAlg (Query (Fin r) X) X A} (S : Setting n q D) (hr : 3 ≤ r)
    (φ : K → Fin (r + 1) → Perm X) (k : K) (ω : World (Option (Fin r)) X) :
    deficit (sequential (φ k)) (history D ω) ≤ ∑ i ∈ range (r + 1), contribution n q (cycle φ) (history D ω) k i := by
  have short := deficit_le_of_short S hr φ k ω rfl rfl
  have le_one := deficit_le_one (sequential (φ k)) (history D ω)
  simp only [contribution, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_range, nsmul_eq_mul]
  set c := (cycle φ).chains (history D ω) k
  rw [div_mul_eq_mul_div (11 / 5), mul_div_assoc]
  set u := (∑ i ∈ range (r + 1), (c i (i + 2) : ℝ)) / √(2 ^ n)
  set v := 8 / 2 ^ n * (q * ∑ i ∈ range (r + 1), (c i (i + 3) : ℝ))
  set η := peak n q / 2 ^ n
  have u0 : 0 ≤ u := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sqrt_nonneg _)
  have v0 : 0 ≤ v := mul_nonneg (by positivity) (mul_nonneg q.cast_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have η0 : 0 ≤ η := div_nonneg (peak_nonneg n q) (by positivity)
  have η1 : η ≤ 1 / 180 := (div_le_iff₀ (by positivity)).2 (by linarith [S.small])
  have rounds : 4 * (η / 30) ≤ (r + 1 : ℕ) * (η / 30) := mul_le_mul_of_nonneg_right (by norm_cast; omega) (by linarith)
  obtain none | some := Nat.eq_zero_or_pos #{i ∈ range (r + 1) | 0 < c i (i + 4)}
  · rw [none, Nat.cast_zero]
    have := short fun i hi => by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 none) (mem_range.2 (Nat.lt_succ_of_le hi))
    obtain few | many := le_total u (1 / 2)
    · linarith [mul_le_mul_of_nonneg_left few u0, mul_le_mul_of_nonneg_left η1 u0, mul_le_mul_of_nonneg_left η1 η0]
    · linarith
  · linarith [(Nat.one_le_cast (α := ℝ)).2 some]

variable [Fintype K] [DecidableEq K]

theorem IsPlain.ex_sum_contribution [Fintype ι] {w : Word ι K X} (hw : IsPlain w) {D : QueryAlg (ι × Bool × X) X A}
    (S : Setting n q D) (hK : Fintype.card K = 2 ^ n) (i : ℕ) :
    ((unif (World ι X)).ex fun ω => ∑ k, contribution n q w (history D ω) k i) ≤
      (31 / 20 * entryCost n q + 18) * peak n q + 4006 * (n * q * entryCost n q) := by
  simp only [contribution, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, hK, nsmul_eq_mul, Law.ex_add,
    Law.ex_const, Law.ex_const_mul]
  have four := hw.few_keys_have_a_chain S hK.le i
  have three := (mul_le_mul_of_nonneg_left (hw.ex_sum_chains_three S hK.le i) (by positivity : (0 : ℝ) ≤ 8 / 2 ^ n)).trans_eq
    (show _ = 8 * (9 / 500) * peak n q by field_simp)
  have two := (mul_le_mul_of_nonneg_left ((unif (World ι X)).ex_le_const fun ω => hw.sum_chains_two S ω i)
    (by positivity : 0 ≤ 11 / 5 / √(2 ^ n))).trans_eq (show _ = 11 / 5 * peak n q by rw [peak]; ring)
  have one : (2 ^ n : ℕ) * (peak n q / 2 ^ n / 30) = peak n q / 30 := by push_cast; field_simp
  linarith [peak_nonneg n q]

omit [Fintype X] [DecidableEq K] in
theorem isPlain_cycle (hr : 1 ≤ r) {φ : K → Fin (r + 1) → Perm X} (hφ : ∀ i, Multiplicity (φ · i) 1) :
    IsPlain (cycle φ) := by
  refine ⟨fun t => hφ _, fun t => ?_⟩
  have here := Nat.mod_lt t (show 0 < r + 1 by omega)
  have next : (t + 1) % (r + 1) = if t % (r + 1) < r then t % (r + 1) + 1 else 0 := by
    rw [← Nat.mod_add_mod]
    split_ifs
    exacts [Nat.mod_eq_of_lt (by omega), by rw [show t % (r + 1) = r by omega, Nat.mod_self]]
  simp only [cycle]
  split_ifs at next ⊢ <;> simp <;> omega

/-- The bound for any keyed permutations of multiplicity 1 between the rounds. -/
theorem Regime.Adv_le [Nonempty K] (R : Regime n q) (hr : 3 ≤ r) (hX : Fintype.card X = 2 ^ n) (hK : Fintype.card K = 2 ^ n)
    {φ : K → Fin (r + 1) → Perm X} (hφ : ∀ i, Multiplicity (φ · i) 1) :
    Adv (unif K) (fun k => sequential (φ k)) q q ≤
      (r + 1) * ((31 / 20 * entryCost n q + 18) * peak n q + 4006 * (n * q * entryCost n q)) / 2 ^ n := by
  refine Adv_le_of_deficit fun D hD => ?_
  have S : Setting n q D := ⟨R, hX, fun i => by cases i <;> exact hD _⟩
  refine (Law.ex_mono _ fun ω => Law.ex_mono _ fun k => deficit_le_sum_contribution S hr φ k ω).trans ?_
  simp only [ex_unif K, Law.ex_div_const, hK, Nat.cast_pow, Nat.cast_ofNat, sum_comm (s := (univ : Finset K))]
  rw [Law.ex_sum]
  gcongr
  exact (sum_le_card_nsmul _ _ _ fun i _ => (isPlain_cycle (by omega) hφ).ex_sum_contribution S hK i).trans_eq
    (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])

theorem entryCost_add_le (hq : 1 ≤ q) : entryCost n q + 3 / 4 ≤ log (6 * 2 ^ n / q) := by
  have six : 7 / 4 ≤ log 6 := by numerical
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [entryCost, mul_div_assoc, log_mul (by norm_num) (by positivity)]
  linarith

/-- If the bound for three rounds is less than 1, then there are far fewer queries than keys. -/
theorem regime_of_bound_lt_one (hn : 64 ≤ n) (hq : 1 ≤ q) (le : q ≤ 2 ^ n)
    (h : 4 * log (6 * 2 ^ n / q) * (5 / 2 * peak n q + 2 ^ 12 * (n * q)) < 2 ^ n) : Regime n q := by
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have cost := entryCost_add_le (n := n) hq
  have peak0 := peak_nonneg n q
  have large : (64 : ℝ) * q ≤ n * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) pos.le
  -- A lower bound on `N / q` gives one on the logarithm, and so a better one on `N / q`.
  have improve (l x : ℝ) (hx : exp l ≤ x) (ratio : x * q ≤ 2 ^ n) :
      (4 * l + 7) * (5 / 2 * peak n q + 2 ^ 12 * (n * q)) < 2 ^ n := by
    have := (le_log_iff_exp_le (by positivity)).2 (hx.trans ((le_div_iff₀ pos).2 ratio))
    rw [entryCost] at cost
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h
  have first := improve 0 1 exp_zero.le (by rw [one_mul]; exact_mod_cast le)
  have second := improve 14 (7 * 2 ^ 18) (by numerical) (by linarith)
  have third := improve (65 / 4) (63 * 2 ^ 18) (by numerical) (by linarith)
  exact ⟨hn, hq, by linarith, by linarith⟩

end ThreeRounds

open ThreeRounds in
/-- **Theorem 1.2.** -/
theorem explicit_bound : ExplicitBound := by
  intro n r q γ hn hr hq le
  have shape : 5 * q ^ 2 / (2 * (2 ^ n : ℝ) ^ (3 / 2 : ℝ)) + 2 ^ 12 * n * q / 2 ^ n =
      (5 / 2 * peak n q + 2 ^ 12 * (n * q)) / 2 ^ n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by positivity), rpow_one, ← sqrt_eq_rpow, peak]
    field_simp
  dsimp only
  rw [shape, ← mul_div_assoc]
  refine Adv_le_of_lt_one fun lt => ?_
  have cost := entryCost_add_le (n := n) hq
  have peak0 := peak_nonneg n q
  have R : Regime n q := by
    refine regime_of_bound_lt_one hn hq le (lt_of_le_of_lt ?_ ((div_lt_one (by positivity)).1 lt))
    have : 0 ≤ log (6 * 2 ^ n / q) := log_nonneg ((one_le_div (by exact_mod_cast hq)).2 (by norm_cast; omega))
    gcongr
    norm_cast
    omega
  have size : Fintype.card (Block n) = 2 ^ n := by simp
  rw [bijectiveSchedule, law, Adv_map]
  simp only [keyAlternating_eq_sequential]
  refine (R.Adv_le hr size size fun i v u => card_le_one.2 fun k hk k' hk' => ?_).trans ?_
  · exact (γ i).injective (add_right_cancel (b := v) ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm))
  · have large := R.le_entryCost
    rw [mul_assoc (r + 1 : ℝ)]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    linarith [mul_le_mul_of_nonneg_right (by linarith : 31 / 20 * entryCost n q + 18 ≤ 5 / 2 * log (6 * 2 ^ n / q)) peak0,
      mul_le_mul_of_nonneg_right (by linarith : 4006 * entryCost n q ≤ 2 ^ 12 * log (6 * 2 ^ n / q))
        (by positivity : (0 : ℝ) ≤ n * q)]

end OneKey
