import Shared.Probability.Concentration.Binomial
import Shared.Probability.Concentration.Jensen

/-!
# A coin for the gap between two coins

Two coins show heads with unknown probabilities `x` and `y`. Toss each of them many times, and ask whether a random threshold
separates the two counts of heads. The answer is yes with probability close to `|x - y|`.
-/

noncomputable section
namespace TwoWeak.Uniform
open Finset

/-- The probability of heads. -/
def chance (coin : Law Bool) : ℝ := coin.pr (· = true)

theorem chance_mem (coin : Law Bool) : chance coin ∈ Set.Icc 0 1 := ⟨coin.pr_nonneg _, coin.pr_le_one _⟩

/-- The number of heads in `L` tosses. -/
def heads (L : ℕ) (coin : Law Bool) : Law ℕ := (coin.iid (Fin L)).map fun tosses => #{i | tosses i = true}

/-- Whether a random threshold separates the numbers of heads in `L + 1` tosses of each coin. -/
def gap (L : ℕ) (coin coin' : Law Bool) : Law Bool :=
  (unif (Fin (L + 1))).bind fun θ => ((heads (L + 1) coin).prod (heads (L + 1) coin')).map fun c => decide ¬(θ < c.1 ↔ θ < c.2)

theorem heads_eq (L : ℕ) (coin : Law Bool) : heads L coin = binomial L (chance coin) := by
  simpa [heads, chance] using coin.iid_map_count (univ : Finset (Fin L)) (· = true)

/-- The frequency of heads is close to their probability. -/
theorem ex_heads_le {L : ℕ} (pos : 0 < L) (coin : Law Bool) :
    ((heads L coin).ex fun i : ℕ => |i / L - chance coin|) ≤ 1 / √L / 2 := by
  have ⟨nonneg, le_one⟩ := chance_mem coin
  have variance := variance_binomial nonneg le_one L
  rw [Law.variance, ex_binomial_cast nonneg le_one, ← heads_eq] at variance
  have quarter : chance coin * (1 - chance coin) ≤ 1 / 4 := by linarith [sq_nonneg (chance coin - 1 / 2)]
  refine (Law.ex_abs_le_sqrt_ex_sq _ _).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  calc _ = ((heads L coin).ex fun i : ℕ => (i - L * chance coin) ^ 2) / L ^ 2 := by
        rw [← Law.ex_div_const]
        exact Law.ex_congr _ fun i => by field_simp
    _ ≤ L * (1 / 4) / L ^ 2 := by rw [variance]; gcongr
    _ = _ := by rw [div_pow, div_pow, Real.sq_sqrt L.cast_nonneg]; field_simp; norm_num

theorem pr_separates {L i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1) :
    ((unif (Fin (L + 1))).pr fun θ => ¬(θ < i ↔ θ < j)) = |(i : ℝ) / (L + 1 : ℕ) - j / (L + 1 : ℕ)| := by
  wlog le : j ≤ i generalizing i j
  · rw [abs_sub_comm, ← this hj hi (by omega)]
    exact Law.pr_congr _ fun _ => by omega
  have below {i : ℕ} (hi : i ≤ L + 1) : ((unif (Fin (L + 1))).ex fun θ => if θ < i then 1 else 0) = i / (L + 1 : ℕ) := by
    rw [← Law.pr_eq, pr_unif, Fin.card_filter_val_lt, min_eq_right hi, Fintype.card_fin]
  rw [abs_of_nonneg (sub_nonneg.2 (by gcongr)), ← below hi, ← below hj, ← Law.ex_sub, Law.pr_eq]
  exact Law.ex_congr _ fun θ => by split_ifs <;> first | omega | norm_num

/-- If the two coins show heads with probabilities near `x` and `y`, then the new one does with probability near `|x - y|`. -/
theorem abs_chance_gap_sub_le (L : ℕ) (coin coin' : Law Bool) (x y : ℝ) :
    abs (chance (gap L coin coin') - |x - y|) ≤ 1 / √(L + 1 : ℕ) + |chance coin - x| + |chance coin' - y| := by
  let counts := (heads (L + 1) coin).prod (heads (L + 1) coin')
  have separated : chance (gap L coin coin') = counts.ex fun c => |(c.1 : ℝ) / (L + 1 : ℕ) - c.2 / (L + 1 : ℕ)| := by
    simp only [chance, gap, Law.pr_bind, Law.pr_map, decide_eq_true_eq]
    simp only [Law.pr_eq]
    rw [Law.ex_comm, Law.ex_prod, Law.ex_prod]
    refine Law.ex_congr_support _ fun i hi => Law.ex_congr_support _ fun j hj => ?_
    rw [heads_eq] at hi hj
    exact (Law.pr_eq _ _).symm.trans (pr_separates (le_of_mem_support_binomial hi) (le_of_mem_support_binomial hj))
  have triangle (i j p q : ℝ) : abs (|i - j| - |x - y|) ≤ |i - p| + |j - q| + |p - x| + |q - y| := by grind
  rw [separated, ← counts.ex_const |x - y|]
  refine (counts.abs_ex_sub_le fun c => triangle _ _ (chance coin) (chance coin')).trans ?_
  simp only [counts, Law.ex_prod, Law.ex_add, Law.ex_const]
  linarith [ex_heads_le L.succ_pos coin, ex_heads_le L.succ_pos coin']

end TwoWeak.Uniform
