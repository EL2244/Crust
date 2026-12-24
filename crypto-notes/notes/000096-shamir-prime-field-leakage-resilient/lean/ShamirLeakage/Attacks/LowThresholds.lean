import Shared.LinearAlgebra.Logb
import ShamirLeakage.Attacks.Relations
import ShamirLeakage.Background.Counting

/-!
# Low thresholds fail (Section 6)

The paper cites this result from Nielsen and Simkin. Sharings of different secrets differ at `n - t` or more parties,
so random questions give them the same answers with probability at most `2 ^ (t - n)`. If there are far fewer than
`2 ^ (n - t)` sharings, the answers nearly always determine the secret.
-/

namespace ShamirLeakage

open Filter Finset Real

namespace Attacks

/-- If every outcome is rarely bad for a random `a`, then for some `a` none of the laws `ν i` has many bad outcomes. -/
theorem exists_rarely_bad {α β ι : Type} [Fintype ι] (μ : Law α) (ν : ι → Law β) (bad : α → ι → β → Prop) {δ : ℝ}
    (rare : ∀ i, ∀ b ∈ (ν i).support, μ.pr (bad · i b) ≤ δ) : ∃ a, ∀ i, (ν i).pr (bad a i) ≤ Fintype.card ι * δ := by
  classical
  have each (i) : μ.ex (fun a => (ν i).pr (bad a i)) ≤ δ :=
    calc _ = (ν i).ex fun b => μ.pr (bad · i b) := by simp only [Law.pr_eq]; rw [Law.ex_comm]
      _ ≤ δ := Law.ex_le_const_support _ (rare i)
  obtain ⟨a, typical⟩ := μ.exists_le_ex fun a => ∑ i, (ν i).pr (bad a i)
  rw [Law.ex_sum] at typical
  refine ⟨a, fun i => le_trans ?_ (typical.trans ((sum_le_sum fun i _ => each i).trans_eq (by simp)))⟩
  exact single_le_sum (fun i _ => (ν i).pr_nonneg (bad a i)) (mem_univ i)

variable {F : Type} {n t m : ℕ} {z : Fin n → F} {s s' : F} {x x' : Fin n → F}

/-- Some sharing of a secret other than `s` leaks the same bits as `x`. -/
def Ambiguous (S : Scheme F n) (L : Leakage F n m) (s : F) (x : Fin n → F) : Prop :=
  ∃ s', ∃ x' ∈ (S s').support, s ≠ s' ∧ ∀ i, L i (x i) = L i (x' i)

/-- The adversary checks whether the leakage is possible for `s'`. -/
theorem one_sub_ambiguous_le (S : Scheme F n) (L : Leakage F n m) (ne : s ≠ s') :
    1 - (S s).pr (Ambiguous S L s) ≤ S.advantage L s s' := by
  have test := (close_statDist ((S s).map fun x i => L i (x i)) ((S s').map fun x i => L i (x i))).symm.pr_le
    fun b => ∃ x' ∈ (S s').support, ∀ i, b i = L i (x' i)
  rw [Law.pr_map, Law.pr_map, (S s').pr_eq_one_iff.2 fun x' hx' => ⟨x', hx', fun _ => rfl⟩] at test
  exact sub_le_iff_le_add'.2 <| test.trans <|
    add_le_add (Law.pr_mono _ fun x ⟨x', hx', same⟩ => ⟨s', x', hx', ne, same⟩) le_rfl

variable [Field F] [Fintype F]

theorem card_sharings_le (t : ℕ) (z : Fin n → F) (s : F) : #(shamir t z s).support ≤ Fintype.card F ^ t := by
  refine (card_le_card_of_surjOn (s := univ) _ fun x hx =>
    (mem_support_law.1 hx).imp fun a ha => ⟨mem_univ a, ha⟩).trans ?_
  simpa using Nat.pow_le_pow_right Fintype.card_pos (t.sub_le 1)

/-- Any `t` shares determine the secret, so sharings of different secrets agree at few parties. -/
theorem card_agree_le [DecidableEq F] (hz : ValidPoints z) (ne : s ≠ s') (hx : x ∈ (shamir t z s).support)
    (hx' : x' ∈ (shamir t z s').support) : #{i | x i = x' i} ≤ t := by
  refine le_of_not_gt fun many => ne ?_
  have many : 1 * (t - 1) < #{i | x i = x' i} := by omega
  rw [← pow_one s, ← pow_one s', ← sum_weight_mul_pow hz many hx, ← sum_weight_mul_pow hz many hx']
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem pr_same_answers_le (hz : ValidPoints z) (ne : s ≠ s') (hx : x ∈ (shamir t z s).support)
    (hx' : x' ∈ (shamir t z s').support) :
    (unif (Leakage F n 1)).pr (fun L => ∀ i, L i (x i) = L i (x' i)) ≤ 2 ^ t / 2 ^ n := by
  classical
  rw [unif_fun, Law.pr_pi_forall _ fun i (f : F → Fin 1 → Bool) => f (x i) = f (x' i)]
  calc _ = ∏ i, (if x i = x' i then 2 else 1 : ℝ) / 2 := prod_congr rfl fun i _ => by
        split_ifs with same
        · simp [same]
        · simp [pr_same_value same]
    _ ≤ _ := by
        rw [prod_div_distrib, ← prod_filter, prod_const, prod_const, card_univ, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_agree_le hz ne hx hx')) (by positivity)

/-- A union bound over all the other sharings. -/
theorem pr_ambiguous_le (hz : ValidPoints z) (hx : x ∈ (shamir t z s).support) :
    (unif (Leakage F n 1)).pr (Ambiguous (shamir t z) · s x) ≤
      Fintype.card F * (Fintype.card F ^ t * (2 ^ t / 2 ^ n)) := by
  refine Law.pr_exists_le_card_mul_const _ fun s' =>
    (Law.pr_exists_mem_le_card_mul (p := 2 ^ t / 2 ^ n) _ _ fun x' hx' => ?_).trans <|
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_sharings_le t z s') (by positivity)
  by_cases same : s = s'
  · exact (Law.pr_eq_zero _ fun _ h => h.1 same).trans_le (by positivity)
  · exact (Law.pr_mono _ fun _ => And.right).trans (pr_same_answers_le hz same hx hx')

/-- Some questions are no more ambiguous than random ones, summed over the secrets. -/
theorem exists_unambiguous (hz : ValidPoints z) (t : ℕ) : ∃ L : Leakage F n 1, ∀ s,
    (shamir t z s).pr (Ambiguous (shamir t z) L s) ≤ Fintype.card F ^ (t + 2) * 2 ^ t / 2 ^ n := by
  obtain ⟨L, rare⟩ := exists_rarely_bad _ (shamir t z) (Ambiguous (shamir t z)) fun _ _ => pr_ambiguous_le hz
  exact ⟨L, fun s => (rare s).trans_eq (by ring)⟩

/-- Below `β n / log n`, the leaked bits far outnumber the dealer's random bits. -/
theorem eventually_outnumbered {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ t : ℕ, t ≤ β * n / logb 2 n → (4 * n) ^ (t + 2) / 2 ^ n ≤ ε := by
  obtain ⟨g, hg, rfl⟩ : ∃ g : ℝ, 0 < g ∧ β = 1 - 8 * g := ⟨(1 - β) / 8, by linarith, by ring⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_logb_atTop one_lt_two).eventually_ge_atTop (1 / g),
    isLittleO_log_id_atTop.def hg, eventually_ge_atTop ((4 - logb 2 ε) / (2 * g))] with n one long short large t low
  have pos : 0 < n := by linarith
  rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) long)] at low
  rw [norm_eq_abs, norm_eq_abs, id, abs_of_pos pos] at short
  have few : t ≤ g * n := by
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hg).1 long) t.cast_nonneg, mul_le_mul_of_nonneg_left low hg.le,
      mul_pos (mul_pos hg hg) pos]
  calc _ = (2 : ℝ) ^ (((2 : ℕ) + logb 2 n) * (t + 2 : ℕ) - n) := by
        rw [rpow_sub two_pos, rpow_mul zero_le_two, rpow_add two_pos, two_rpow_logb pos, rpow_natCast, rpow_natCast]
        norm_num
    _ ≤ 2 ^ logb 2 ε := rpow_le_rpow_of_exponent_le one_le_two <| by
        push_cast
        linarith [logb_two_le_two_mul_log one, le_abs_self (log n), (div_le_iff₀ (by positivity)).1 large]
    _ = ε := two_rpow_logb hε

end Attacks

open Attacks in
theorem low_thresholds_fail : LowThresholdsFail := by
  intro β ε hβ hε
  filter_upwards [(eventually_outnumbered hβ hε).natCast_atTop] with n small t low p _ hp z hz
  obtain ⟨L, rare⟩ := exists_unambiguous hz t
  refine ⟨L, fun s s' ne => le_trans (sub_le_sub_left ((rare s).trans (le_trans ?_ (small t low))) 1)
    (one_sub_ambiguous_le _ L ne)⟩
  rw [ZMod.card, rpow_natCast, show (4 * n : ℝ) = (2 * n : ℕ) * 2 by push_cast; ring, mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ p.cast_nonneg (Nat.cast_le.2 hp) _)
    (pow_le_pow_right₀ one_le_two (by omega)) (by positivity) (by positivity)) (by positivity)

end ShamirLeakage
