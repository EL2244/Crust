import UniqueSink.Construction
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Concentration.WithoutReplacement

/-!
# A fresh secret spreads the witnesses

The two tail bounds of the proof. A random string disagrees with a given vertex on about half of the coordinates. And if a
decoy has `4 h` persistent coordinates per block, then a random string and a random partition put `h` witnesses among them
in every block (Lemma 5.5).
-/

noncomputable section
namespace UniqueSink
open Finset Real

variable {n h b k : ℕ} {W : Finset (Fin n)}

/-- A random string disagrees with `v` on at least a quarter of `W`, except with probability e^(−|W|/8). -/
theorem pr_few_witnesses_le (v : Vertex n) (W : Finset (Fin n)) :
    (unif (Secret n)).pr (fun x => 4 * #(Block.witnesses ⟨W, x.1⟩ v) < #W) ≤ exp (-(#W / 8)) := by
  have half (i) : 1 / 2 ≤ (unif Bool).pr (· ≠ v i) := by rw [Law.pr_eq, ex_unif_bool]; cases v i <;> simp
  rw [pr_unif_fst fun y : Vertex n => 4 * #(Block.witnesses ⟨W, y⟩ v) < #W, unif_fun]
  refine (Law.pr_mono _ fun y few => ?_).trans
    ((Law.hoeffding_count_lower (fun _ => unif Bool) W (fun i o => o ≠ v i) (ε := 1 / 4) (fun i _ => half i)
      (by norm_num)).trans_eq (congrArg exp (by ring)))
  have : 4 * (#{i ∈ W | y i ≠ v i} : ℝ) < #W := by exact_mod_cast few
  linarith

/-- Maclaurin's inequality: the mean of a product over a random subset is at most the power of the mean. -/
theorem ex_prod_pick_le {places : Finset ℕ} (nonempty : W.Nonempty) (inside : ∀ m ∈ places, m < #W) {w : Fin n → ℝ}
    (pos : ∀ i, 0 < w i) : (unif (Shuffle n)).ex (fun σ => ∏ i ∈ σ.pick W places, w i) ≤ ((∑ i ∈ W, w i) / #W) ^ #places := by
  have : Nonempty W := nonempty.to_subtype
  have bound := ex_perm_exp_le ({x | (W.equivFin x : ℕ) ∈ places} : Finset W) fun x => log (w x)
  simp only [exp_sum, exp_log (pos _)] at bound
  rw [Shuffle.card_places W inside, ex_unif W, sum_coe_sort W w, Fintype.card_coe] at bound
  refine le_of_eq_of_le ?_ bound
  rw [unif_pi, ← Law.ex_pi_apply (fun W : Finset (Fin n) => unif (Equiv.Perm W)) W]
  exact Law.ex_congr _ fun σ => prod_map ..

/-- The number `Y` of witnesses that one block keeps among the persistent coordinates has E 2^(−Y) ≤ e^(−h). -/
theorem ex_half_pow_witnesses_le {j : ℕ} {v : Vertex n} {τ : Trace n} (hb : 0 < b) (size : #W = k * b) (hj : j < k)
    (many : 4 * h * k ≤ #(persistent v τ W)) :
    (unif (Secret n)).ex (fun x => (1 / 2) ^ #(persistent v τ (((x.phase W b).block j).witnesses v))) ≤ exp (-h) := by
  let K := persistent v τ univ
  have inK (U) : persistent v τ U = {i ∈ U | i ∈ K} :=
    filter_congr fun i _ => by simp only [K, mem_persistent, mem_univ, true_and]
  let places := range ((j + 1) * b) \ range (j * b)
  have length : #places = b := by
    rw [card_sdiff_of_subset (range_mono (Nat.mul_le_mul_right b j.le_succ)), card_range, card_range, Nat.succ_mul]
    omega
  have inside (m) (hm : m ∈ places) : m < #W := size ▸ (mem_range.1 (mem_sdiff.1 hm).1).trans_le (Nat.mul_le_mul_right b hj)
  have hW : 0 < #W := size ▸ Nat.mul_pos (by omega) hb
  -- Averaging over the string leaves a factor 3/4 for each persistent coordinate of the block.
  have string (B : Finset (Fin n)) : (unif (Vertex n)).ex (fun y => (1 / 2) ^ #(persistent v τ (Block.witnesses ⟨B, y⟩ v))) =
      ∏ i ∈ B, if i ∈ K then 3 / 4 else 1 := by
    have product (y : Vertex n) : (1 / 2 : ℝ) ^ #(persistent v τ (Block.witnesses ⟨B, y⟩ v)) =
        ∏ i ∈ B, if y i ≠ v i ∧ i ∈ K then 1 / 2 else 1 := by rw [inK, Block.witnesses, filter_filter, ← prod_const, prod_filter]
    rw [Law.ex_congr _ product, unif_fun,
      Law.ex_pi_prod_finset _ B fun i (o : Bool) => if o ≠ v i ∧ i ∈ K then 1 / 2 else 1]
    refine prod_congr rfl fun i _ => ?_
    rw [ex_unif_bool]
    by_cases hi : i ∈ K <;> cases v i <;> norm_num [hi]
  have mean : (∑ i ∈ W, if i ∈ K then (3 / 4 : ℝ) else 1) / #W ≤ exp (-h / b) := by
    have sum : (∑ i ∈ W, if i ∈ K then (3 / 4 : ℝ) else 1) = #W - #(persistent v τ W) / 4 := by
      rw [inK, sum_ite, sum_const, sum_const, ← card_filter_add_card_filter_not (s := W) (· ∈ K)]
      simp only [nsmul_eq_mul, Nat.cast_add]
      ring
    have many : (4 * h * k : ℝ) ≤ #(persistent v τ W) := by exact_mod_cast many
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    refine le_trans ?_ (add_one_le_exp _)
    rw [sum, div_le_iff₀ (by exact_mod_cast hW), size, Nat.cast_mul,
      show (-h / b + 1 : ℝ) * (k * b) = k * b - h * k by field_simp; ring]
    linarith
  have pos (i) : (0 : ℝ) < if i ∈ K then 3 / 4 else 1 := by split <;> norm_num
  calc _ = (unif (Shuffle n)).ex fun σ => ∏ i ∈ σ.pick W places, if i ∈ K then 3 / 4 else 1 := by
        rw [ex_unif_pair, Law.ex_comm]
        refine Law.ex_congr _ fun σ => Eq.trans (Law.ex_congr _ fun y => ?_) (string _)
        rw [← Secret.block_coords (y, σ)]
        rfl
    _ ≤ ((∑ i ∈ W, if i ∈ K then (3 / 4 : ℝ) else 1) / #W) ^ b := length ▸ ex_prod_pick_le (card_pos.1 hW) inside pos
    _ ≤ exp (-h / b) ^ b := pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => (pos i).le) (Nat.cast_nonneg _)) mean b
    _ = exp (-h) := by rw [← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hb.ne')]

/-- **Lemma 5.5.** If the writes `τ` have `4 h` persistent coordinates per block, then every block of a fresh secret survives
them, except with probability `k e^(−h/4)`. -/
theorem pr_not_survives_le {v : Vertex n} {τ : Trace n} (hb : 0 < b) (size : #W = k * b)
    (many : 4 * h * k ≤ #(persistent v τ W)) :
    (unif (Secret n)).pr (fun x => ∃ j < k, ¬((x.phase W b).block j).Survives h v τ) ≤ k * exp (-h / 4) := by
  have one (j) (hj : j ∈ range k) : (unif (Secret n)).pr (fun x => ¬((x.phase W b).block j).Survives h v τ) ≤ exp (-h / 4) := by
    have two : 2 ≤ exp (3 / 4) := (quadratic_le_exp_of_nonneg (by norm_num)).trans' (by norm_num)
    calc _ ≤ (unif (Secret n)).pr fun x => (1 / 2 : ℝ) ^ h ≤ (1 / 2) ^ #(persistent v τ (((x.phase W b).block j).witnesses v)) :=
          Law.pr_mono _ fun x few => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_le few)
      _ ≤ exp (-h) / (1 / 2) ^ h :=
          (Law.pr_ge_le _ (fun _ => pow_nonneg (by norm_num) _) (by positivity)).trans
            (div_le_div_of_nonneg_right (ex_half_pow_witnesses_le hb size (mem_range.1 hj) many) (by positivity))
      _ = exp (-h) * 2 ^ h := by rw [one_div, inv_pow, div_inv_eq_mul]
      _ ≤ exp (-h) * exp (3 / 4) ^ h := by gcongr
      _ = exp (-h / 4) := by rw [← exp_nat_mul, ← exp_add]; exact congrArg exp (by ring)
  simpa using Law.pr_exists_mem_le_card_mul _ _ one

end UniqueSink
