import CoinFlipping.Constructions.Nations
import CoinFlipping.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# Two examples (Section 2.2)

A single nation shows that Theorem 1.1 cannot prescribe the value. Disjoint nations show that the exponent `√K` in
Theorem 2.1 is optimal. Each has `2 t 2ᵗ` tribes, so there are about `exp (2 t)` nations where the paper takes `2ᵗ`.
-/

namespace CoinFlipping

open Filter Finset Nation Real

/-- Some number of tribes, at most `2 ^ t`, makes a nation nearly balanced. -/
theorem exists_tribe_count (t : ℕ) : ∃ m ≤ 2 ^ t, 1 / 2 - 1 / 2 ^ t ≤ noChance m t ∧ noChance m t ≤ 1 / 2 := by
  have start : noChance (2 ^ t) t ≤ 1 / 2 :=
    (one_sub_pow_le_inv (by positivity) (inv_two_pow_le_one t) _).trans_eq (by push_cast; field_simp; norm_num)
  generalize 2 ^ t = M at start
  induction M with
  | zero => norm_num [noChance] at start
  | succ M ih =>
    rcases le_total (noChance M t) (1 / 2) with le | ge
    · exact (ih le).imp fun m h => ⟨h.1.trans M.le_succ, h.2⟩
    refine ⟨M + 1, le_rfl, ?_, start⟩
    rw [noChance, pow_succ, ← noChance]
    linarith [mul_le_mul_of_nonneg_right ge (sub_nonneg.2 (inv_two_pow_le_one t)), show (0 : ℝ) < 1 / 2 ^ t by positivity]

/-- Against the tribes function, a coalition that wants `false` needs a member in a good fraction of the tribes. -/
theorem valueCannotBePrescribed : ValueCannotBePrescribed := by
  classical
  refine fun δ hδ => ⟨δ / 4, by positivity, ?_⟩
  have large : ∀ᶠ t : ℕ in atTop, 1 ≤ t ∧ 1 / (2 : ℝ) ^ t ≤ δ := by growth
  filter_upwards [eventually_exists_size (fun t => Nat.le_mul_of_pos_left t (Nat.two_pow_pos t)) large]
    with n ⟨t, ⟨ht, bias⟩, fits, tight⟩
  obtain ⟨m, hm, lower, upper⟩ := exists_tribe_count t
  obtain ⟨ν⟩ : Nonempty (Nation n m t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.mul_le_mul_right t hm).trans fits)
  refine ⟨fun x => ¬ν.SaysNo (fun _ => true) x, ?_, fun Q small => ?_⟩
  · simp only [decide_eq_false_iff_not, not_not]
    exact le_trans (by linarith) (ν.pr_saysNo _).ge
  have pow : 2 ^ t ≤ n := (Nat.le_mul_of_pos_right _ ht).trans fits
  have log : t ≤ logb 2 n :=
    (logb_two_two_pow t).ge.trans (logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast pow))
  have tight : (n : ℝ) ≤ 2 ^ (t + 1) * (t + t) := by exact_mod_cast tight.le.trans (by gcongr)
  have t0 : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have few : #Q / 2 ^ t ≤ δ := (div_le_iff₀ (by positivity)).2 <| calc
    _ ≤ δ / 4 * (2 ^ (t + 1) * (t + t)) / t := small.trans (by gcongr)
    _ = _ := by field_simp; ring
  refine le_trans (Law.pr_mono _ fun x h => by simpa [CanForce] using h) ((ν.pr_can_say_no_le (fun _ => true) Q).trans ?_)
  linarith

/-- Disjoint nations with tribes of size `t` have total influence `O(t²)`, and `2 ^ t / 2` players have hardly any
influence on them. -/
theorem exists_disjoint_nations {t : ℕ} (ht : 1 ≤ t) : ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
    totalInfluence (unif _) f ≤ 32 * t ^ 2 ∧ |(unif _).pr (f · = true) - 1 / 2| ≤ exp (-(2 * t)) ∧
      ∀ Q, 2 * #Q ≤ 2 ^ t → influence (unif _) f Q ≤ 4 * exp (-(2 * t)) * #Q := by
  obtain ⟨rare, N, enough, barely⟩ := exists_count ht
  obtain ⟨n, hn⟩ : ∃ n, n = N * (2 * t * 2 ^ t * t) := ⟨_, rfl⟩
  obtain ⟨e⟩ : Nonempty (Fin N × Fin (2 * t * 2 ^ t) × Fin t ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp [hn])
  let ν (a : Fin N) : Nation n (2 * t * 2 ^ t) t := ⟨fun w => e (a, w), fun _ _ h => (Prod.mk.inj (e.injective h)).2⟩
  have disjoint (Q : Finset (Fin n)) : ∑ a, (#{w | ν a w ∈ Q} : ℝ) ≤ #Q := by
    rw [← Nat.cast_sum, Nat.cast_le]
    refine le_trans ?_ (card_preimage_le Q e)
    simp only [card_filter]
    exact (Fintype.sum_prod_type fun w => if e w ∈ Q then 1 else 0).ge
  obtain ⟨f, balanced, resilient⟩ := exists_balanced ν enough
  have p0 := noChance_nonneg (2 * t * 2 ^ t) t
  refine ⟨n, f, ?_, balanced.trans rare, fun Q small => (resilient Q small).trans ?_⟩
  · have single (i : Fin n) : ∑ a, (ν a).exposure {i} ≤ 1 * 2 ^ 1 / 2 ^ t := by
      refine (sum_le_sum fun a _ => (ν a).exposure_le {i} (s := 1) fun j => ?_).trans ?_
      · exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
          (((ν a).sum_card_seats {i}).trans_le (card_preimage_le {i} _))
      · rw [← sum_div, ← sum_mul]
        gcongr
        simpa using disjoint {i}
    calc _ ≤ ∑ _i : Fin n, 4 * noChance (2 * t * 2 ^ t) t * (1 * 2 ^ 1 / 2 ^ t) := sum_le_sum fun i _ =>
          (resilient {i} (Nat.pow_le_pow_right two_pos ht)).trans (mul_le_mul_of_nonneg_left (single i) (by linarith))
      _ = 16 * t ^ 2 * (N * noChance (2 * t * 2 ^ t) t) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hn]; push_cast; field_simp; ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left barely (sq_nonneg (t : ℝ))]
  · exact mul_le_mul (by linarith) ((sum_le_sum fun a _ => (ν a).exposure_le_card Q).trans (disjoint Q))
      (sum_nonneg fun a _ => exposure_nonneg _ _) (by positivity)

/-- Take `t = ⌊√K / 6⌋`. -/
theorem squareRootIsOptimal : SquareRootIsOptimal := by
  refine ⟨log 2 / 12, by positivity, fun δ hδ => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ t ≥ T, 3 ≤ t ∧ exp (-(2 * t)) ≤ δ ∧ 4 * exp (-t) ≤ δ := by growth
  have large : ∀ᶠ K : ℝ in atTop, (6 * T) ^ 2 ≤ K := eventually_ge_atTop _
  filter_upwards [large] with K hK
  have K0 := (sq_nonneg _).trans hK
  obtain ⟨three, bias, weak⟩ := hT ⌊√K / 6⌋₊ (Nat.le_floor (by linarith [le_sqrt_of_sq_le hK]))
  have below : (⌊√K / 6⌋₊ : ℝ) ≤ √K / 6 := Nat.floor_le (by positivity)
  have above := Nat.lt_floor_add_one (√K / 6)
  generalize ⌊√K / 6⌋₊ = t at *
  obtain ⟨n, f, total, balanced, resilient⟩ := exists_disjoint_nations (t := t) (by omega)
  refine ⟨n, f, ?_, balanced.trans bias, fun Q small => ?_⟩
  · linarith [pow_le_pow_left₀ t.cast_nonneg below 2, sq_sqrt K0]
  have three : (3 : ℝ) ≤ t := by exact_mod_cast three
  have log0 := log_pos one_lt_two
  have small : (#Q : ℝ) ≤ exp (t * log 2 - log 2) := small.trans <| exp_le_exp.2 <| by
    linarith [mul_le_mul_of_nonneg_left (by linarith : √K / 12 ≤ t - 1) log0.le]
  have half : 2 * (#Q : ℝ) ≤ 2 ^ t := by rw [exp_sub, exp_nat_mul, exp_log two_pos] at small; linarith
  have : (#Q : ℝ) ≤ exp t := small.trans <| exp_le_exp.2 <| by
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos two_pos) t.cast_nonneg]
  calc _ ≤ 4 * exp (-(2 * t)) * exp t :=
        (resilient Q (by exact_mod_cast half)).trans (mul_le_mul_of_nonneg_left this (by positivity))
    _ = 4 * exp (-t) := by rw [mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ δ := weak

end CoinFlipping
