import Shared.Probability.Birthday
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Estimates

/-! # Three random choices: a hash without collisions, a balanced partition, and a covering family -/

noncomputable section

namespace KRW

open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The birthday bound. -/
theorem le_pr_injOn (S : Finset ι) (q : ℕ) [NeZero q] :
    1 - (#S : ℝ) ^ 2 / q ≤ (unif (ι → Fin q)).pr fun ψ => Set.InjOn ψ S := by
  have collides := pr_not_injective (ι := S) (α := Fin q)
  rw [unif_fun, Law.iid, ← Law.pi_map_comp (fun _ : ι => unif (Fin q)) Subtype.val_injective, Law.pr_map, Law.pr_not,
    Fintype.card_coe, Fintype.card_fin] at collides
  simp only [unif_fun, Set.injOn_iff_injective]
  exact sub_le_comm.1 collides

/-- A Chernoff bound for the number of elements of `S` that fall into one of `k` buckets. -/
theorem pr_overfull_le (S : Finset ι) {k : ℕ} [NeZero k] (j : Fin k) (y : ℕ) :
    ((unif (ι → Fin k)).pr fun h => 2 * #S + y * k < #{i ∈ S | h i = j} * k) ≤ 1 / 2 ^ y := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have one : ((unif (Fin k)).ex fun a => if a = j then 2 else 1) = 1 + 1 / k := by
    rw [Law.ex_ite, pr_unif_eq, Fintype.card_fin]
    ring
  have moment : ((unif (ι → Fin k)).ex fun h => 2 ^ #{i ∈ S | h i = j}) ≤ exp (#S * (1 / k)) := by
    simp only [← prod_const, prod_filter]
    rw [unif_fun, Law.ex_pi_prod_finset _ S fun _ a => if a = j then 2 else 1, one, prod_const]
    exact one_add_pow_le_exp_mul (by linarith [one_div_pos.2 hk]) _
  refine le_trans (Law.pr_mono _ fun h big => ?_) ((Law.pr_ge_le _ (φ := fun h : ι → Fin k => 2 ^ #{i ∈ S | h i = j})
    (fun _ => by positivity) (c := 2 ^ y * exp (#S * (1 / k))) (by positivity)).trans ?_)
  · have big : 2 * (#S * (1 / k : ℝ)) + y ≤ #{i ∈ S | h i = j} := by
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (show 2 * (#S : ℝ) + y * k ≤ _ by exact_mod_cast big.le)) hk
      field_simp
    have mean : (0 : ℝ) ≤ #S * (1 / k) := by positivity
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp, Real.log_pow,
      Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right big log_two_pos.le, mul_le_mul_of_nonneg_left half_lt_log_two.le mean]
  · exact (div_le_div_of_nonneg_right moment (by positivity)).trans_eq (by field_simp)

/-- Some partition into `k` buckets spreads every set of a family evenly: no bucket gets more than `2 |S| / k + y` elements. -/
theorem exists_balanced_partition (𝒮 : Finset (Finset ι)) {k y : ℕ} (hk : 1 ≤ k) (few : #𝒮 * k < 2 ^ y) :
    ∃ h : ι → Fin k, ∀ S ∈ 𝒮, ∀ j, #{i ∈ S | h i = j} * k ≤ 2 * #S + y * k := by
  have : NeZero k := ⟨by omega⟩
  have union := (unif (ι → Fin k)).pr_exists_mem_le_card_mul 𝒮 fun S _ =>
    (unif (ι → Fin k)).pr_exists_le_card_mul_const fun j => pr_overfull_le S j y
  obtain ⟨h, -, good⟩ := Law.exists_not_of_pr_lt_one _ (union.trans_lt (by
    rw [Fintype.card_fin, ← mul_assoc, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast few))
  exact ⟨h, fun S hS j => not_lt.1 fun big => good ⟨S, hS, j, big⟩⟩

/-- About `m 2ᵐ / (s choose h)` sets of size `h` suffice for every set of size `s` to contain one of them. -/
theorem exists_covering {m s h : ℕ} (pos : 0 < m) (hs : h ≤ s) (hm : s ≤ m) :
    ∃ 𝓕 : Finset (Finset (Fin m)), (∀ T ∈ 𝓕, #T = h) ∧ #𝓕 * s.choose h ≤ (m + 1) * 2 ^ m ∧
      ∀ W : Finset (Fin m), #W = s → ∃ T ∈ 𝓕, T ⊆ W := by
  obtain ⟨n, enough, few⟩ : ∃ n, m * 2 ^ m < n * s.choose h ∧ n * s.choose h ≤ (m + 1) * 2 ^ m :=
    ⟨m * 2 ^ m / s.choose h + 1, by linarith [Nat.lt_mul_div_succ (m * 2 ^ m) (Nat.choose_pos hs)], by
      linarith [Nat.div_mul_le_self (m * 2 ^ m) (s.choose h), Nat.choose_le_choose h hm, m.choose_le_two_pow h]⟩
  let μ : Law (Finset (Fin m)) := unifOn (univ.powersetCard h) (card_pos.1 (by simpa using Nat.choose_pos (hs.trans hm)))
  have hit (W : Finset (Fin m)) (hW : #W = s) : s.choose h / 2 ^ m ≤ μ.pr (· ⊆ W) := by
    rw [pr_unifOn, show (univ.powersetCard h).filter (· ⊆ W) = W.powersetCard h by ext; simp [and_comm], card_powersetCard,
      card_powersetCard, hW, card_univ, Fintype.card_fin]
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.2 (Nat.choose_pos (hs.trans hm)))
      (by exact_mod_cast m.choose_le_two_pow h)
  have miss (W : Finset (Fin m)) : ((μ.iid (Fin n)).pr fun T => #W = s ∧ ∀ i, ¬ T i ⊆ W) ≤ exp (-m) := by
    by_cases hW : #W = s
    · simp only [hW, true_and]
      rw [μ.pr_iid_forall fun T => ¬ T ⊆ W, μ.pr_not, Fintype.card_fin]
      refine (one_sub_pow_le_exp_neg_mul (μ.pr_le_one _) n).trans (exp_le_exp.2 (neg_le_neg ?_))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit W hW) n.cast_nonneg)
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact_mod_cast enough.le
    · simp [hW, (exp_pos _).le]
  obtain ⟨T, hT, good⟩ := Law.exists_not_of_pr_lt_one _ ((Law.pr_exists_le_card_mul_const _ miss).trans_lt (by
    rw [Fintype.card_finset, Fintype.card_fin, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _),
      ← log_lt_iff_lt_exp (by positivity)]
    push_cast
    rw [Real.log_pow]
    exact mul_lt_of_lt_one_right (Nat.cast_pos.2 pos) log_two_lt_one))
  refine ⟨univ.image T, by simpa [μ] using hT, (Nat.mul_le_mul_right _ (card_image_le.trans (by simp))).trans few, ?_⟩
  simpa using good

end KRW
