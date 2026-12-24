import Shared.Complexity.Bits.Basic
import SparseSearchToDecision.Lpn.Symmetries

/-!
# A wrong key satisfies fewer samples (Lemma 6.3)

A wrong key disagrees with the right one on a fraction `1 / (2 n)` of the tuples at least. On such a tuple exactly one
of the two satisfies the sample, and it is the right key unless the label is noisy.
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography Finset Function

variable {n k M : ℕ}

/-- The number of samples that the string `y` satisfies. -/
def score (samples : Fin M → Sample n k) (y : Str n) : ℕ := #{i | parity y (samples i).1 = (samples i).2}

variable [NeZero n] (model : Positions)

/-! ## Two keys disagree on many tuples -/

/-- Most tuples have distinct positions and avoid a given one. -/
theorem half_le_pr_avoids (large : 4 * k ^ 2 ≤ n) (v : Fin n) :
    1 / 2 ≤ (model.tuple n k).pr fun a => Injective a ∧ ∀ e, a e ≠ v := by
  have distinct : 1 - (unif (Tuple n k)).pr Injective ≤ k ^ 2 / n := by
    simpa only [Law.pr_not, Fintype.card_fin] using pr_not_injective (ι := Fin k) (α := Fin n)
  have hits (e : Fin k) : ((unif (Tuple n k)).pr fun a => a e = v) = 1 / n := by
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Fin n)) e (· = v), pr_unif_eq, Fintype.card_fin]
  have avoids : 1 - ((unif (Tuple n k)).pr fun a => ∀ e, a e ≠ v) ≤ k * (1 / n) := by
    simpa only [← Law.pr_not, not_forall, not_not, Fintype.card_fin] using
      Law.pr_exists_le_card_mul_const _ fun e => (hits e).le
  have rare : (k : ℝ) ^ 2 / n + k * (1 / n) ≤ 1 / 2 := by
    have few : 2 * ((k : ℝ) ^ 2 + k) ≤ n := mod_cast (by linarith [Nat.le_self_pow two_ne_zero k] : 2 * (k ^ 2 + k) ≤ n)
    rw [mul_one_div, ← add_div, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]
    linarith
  calc (1 / 2 : ℝ) ≤ (unif (Tuple n k)).pr fun a => Injective a ∧ ∀ e, a e ≠ v := by
        linarith [(unif (Tuple n k)).le_pr_and Injective fun a => ∀ e, a e ≠ v]
    _ ≤ (unif (Tuple n k)).pr fun a => model.Allows a ∧ Injective a ∧ ∀ e, a e ≠ v :=
        Law.pr_mono _ fun a good => ⟨fun _ => good.1, good⟩
    _ ≤ _ := by
        rw [← Law.pr_mul_pr_cond]
        exact mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

/-- By symmetry, a share `1 / n` of those tuples has the position `u` at a given entry. -/
theorem le_pr_entry_eq (large : 4 * k ^ 2 ≤ n) (first : Fin k) {u v : Fin n} (other : v ≠ u) :
    1 / (2 * n) ≤ (model.tuple n k).pr fun a => a first = u ∧ Injective a ∧ ∀ e, a e ≠ v := by
  have symmetric (w : Fin n) : ((model.tuple n k).pr fun a => a first = w ∧ Injective a ∧ ∀ e, a e ≠ v) ≤
      (model.tuple n k).pr fun a => a first = u ∧ Injective a ∧ ∀ e, a e ≠ v := by
    conv_rhs => rw [← model.tuple_map_perm (Equiv.swap w u), Law.pr_map]
    refine Law.pr_mono _ fun a ⟨starts, distinct, avoids⟩ =>
      ⟨by simp [starts], (Equiv.injective _).comp distinct, fun e => ?_⟩
    rw [comp_apply, Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (starts ▸ (avoids first).symm) other]
    exact avoids e
  have total := (half_le_pr_avoids model large v).trans
    ((Law.pr_eq_sum_fiber _ _ fun a : Tuple n k => a first).trans_le (sum_le_sum fun w _ => symmetric w))
  rw [sum_const, card_fin, nsmul_eq_mul] at total
  rw [div_le_iff₀ (mul_pos two_pos (Nat.cast_pos.2 (NeZero.pos n)))]
  linarith

/-- A string with two different bits, at `u` and `v`, has an odd sum on many tuples. Indeed, if a tuple contains `u`
once and avoids `v`, then exchanging the two changes the sum. -/
theorem le_pr_parity_eq_one (k_pos : 0 < k) (large : 4 * k ^ 2 ≤ n) {Δ : Str n} {u v : Fin n} (differ : Δ u ≠ Δ v) :
    1 / (2 * n) ≤ (model.tuple n k).pr fun a => parity Δ a = 1 := by
  have other : v ≠ u := fun same => differ (same ▸ rfl)
  obtain ⟨first⟩ : Nonempty (Fin k) := ⟨⟨0, k_pos⟩⟩
  have changes {a : Tuple n k} (starts : a first = u) (distinct : Injective a) (avoids : ∀ e, a e ≠ v) :
      parity Δ a + parity Δ (Equiv.swap u v ∘ a) = 1 := by
    rw [parity, parity, ← sum_add_distrib, Fintype.sum_eq_single first]
    · rwa [comp_apply, starts, Equiv.swap_apply_left, F2.add_eq_one_iff]
    · intro e later
      rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (starts ▸ distinct.ne later) (avoids e), CharTwo.add_self_eq_zero]
  have one_of_two : ∀ p q : F2, p + q = 1 → p = 1 ∨ q = 1 := by decide
  calc _ ≤ _ := le_pr_entry_eq model large first other
    _ ≤ ((model.tuple n k).pr fun a => a first = u ∧ parity Δ a = 1) +
          ((model.tuple n k).map (Equiv.swap u v ∘ ·)).pr fun a => a first = v ∧ parity Δ a = 1 := by
        rw [Law.pr_map]
        exact Law.pr_le_add _ fun a ⟨starts, distinct, avoids⟩ =>
          (one_of_two _ _ (changes starts distinct avoids)).imp (⟨starts, ·⟩) (⟨by simp [starts], ·⟩)
    _ = (model.tuple n k).pr fun a => a first = u ∧ parity Δ a = 1 ∨ a first = v ∧ parity Δ a = 1 := by
        rw [model.tuple_map_perm]
        exact (Law.pr_or_of_disjoint _ fun a at_u at_v => other (at_v.1.symm.trans at_u.1)).symm
    _ ≤ _ := Law.pr_mono _ fun a odd => odd.elim And.right And.right

/-- A wrong key disagrees with the right one on a fraction `1 / (2 n)` of the tuples. -/
theorem le_pr_disagree (k_pos : 0 < k) (large : 4 * k ^ 2 ≤ n) {x y : Str n} (wrong : ¬IsKey k x y) :
    1 / (2 * n) ≤ (model.tuple n k).pr fun a => parity (x + y) a = 1 := by
  by_cases mixed : ∃ u, (x + y) u ≠ (x + y) 0
  · exact le_pr_parity_eq_one model k_pos large mixed.choose_spec
  -- Otherwise `y` is the complement of `x`, so `k` is odd and they disagree on every tuple.
  have constant : x + y = fun _ => (x + y) 0 := funext (not_exists_not.1 mixed)
  have recover : y = x + (x + y) := (LinearBits.add_add_cancel_left x y).symm
  obtain zero | one := F2.eq_zero_or_one ((x + y) 0)
  · rw [zero] at constant
    exact (wrong (.inl (recover.trans (by rw [constant]; exact add_zero x)))).elim
  rw [one] at constant
  have odd_sum : (k : F2) = 1 := Odd.natCast_zmod_two <|
    Nat.not_even_iff_odd.1 fun even => wrong (.inr ⟨even, recover.trans (congrArg (x + ·) constant)⟩)
  have one_le_n : (1 : ℝ) ≤ n := mod_cast NeZero.pos n
  rw [constant, Law.pr_eq_one _ fun a => by simpa [parity] using odd_sum, div_le_one (by linarith)]
  linarith

/-! ## The Chernoff bound -/

/-- A string gains this factor from a sample: `1 + (1 - 2η)` if it satisfies the sample, and 1 otherwise. -/
private def gain (η : ℝ) (y : Str n) (z : Sample n k) : ℝ := if parity y z.1 = z.2 then 2 - 2 * η else 1

private theorem ex_gain_div_gain {η : ℝ} (nonneg : 0 ≤ η) (lt_half : η < 1 / 2) (x y : Str n) :
    ((model.sample (noisyXor η : Predicate k) x).ex fun z => gain η y z / gain η x z) =
      1 - (1 - 2 * η) ^ 2 / 2 * (model.tuple n k).pr fun a => parity (x + y) a = 1 := by
  have given_tuple (a : Tuple n k) :
      ((bernoulliBit η).ex fun noise => gain η y (a, parity x a + noise) / gain η x (a, parity x a + noise)) =
        1 - (1 - 2 * η) ^ 2 / 2 * ind (parity (x + y) a = 1) := by
    have noisy : ∀ p q : F2, q = p + 1 ↔ p + q = 1 := by decide
    have clean : ∀ p q : F2, q = p + 0 ↔ ¬p + q = 1 := by decide
    have same : ∀ p : F2, ¬p + p = 1 := by decide
    have nonzero : 2 - 2 * η ≠ 0 := by linarith
    have half : (1 - η) * (1 / (2 - 2 * η)) = 1 / 2 := by rw [mul_one_div, div_eq_iff nonzero]; ring
    rw [ex_bernoulliBit nonneg (by linarith), parity_add]
    by_cases disagree : parity x a + parity y a = 1 <;>
      simp only [gain, noisy, clean, same, disagree, not_true, not_false_iff, ite_true, ite_false, ind_true, ind_false,
        half, div_self nonzero] <;>
      ring
  simp only [sample_noisyXor, Law.ex_bind, Law.ex_map, given_tuple, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ex_ind]

/-- **Lemma 6.3.** A wrong key is unlikely to satisfy as many of `M` samples as the right one. -/
theorem pr_score_le (k_pos : 0 < k) (large : 4 * k ^ 2 ≤ n) {η : ℝ} (nonneg : 0 ≤ η) (lt_half : η < 1 / 2)
    {x y : Str n} (wrong : ¬IsKey k x y) :
    (((model.sample (noisyXor η : Predicate k) x).iid (Fin M)).pr fun samples => score samples x ≤ score samples y) ≤
      Real.exp (-((1 - 2 * η) ^ 2 * M / (4 * n))) := by
  set μ := model.sample (noisyXor η : Predicate k) x
  have ratio_nonneg (z : Sample n k) : 0 ≤ gain η y z / gain η x z := by
    apply div_nonneg <;> unfold gain <;> split_ifs <;> linarith
  have total_gain (samples : Fin M → Sample n k) (y : Str n) :
      ∏ i, gain η y (samples i) = (2 - 2 * η) ^ score samples y := by
    rw [score, ← prod_const, prod_filter]
    rfl
  have one_sample : (μ.ex fun z => gain η y z / gain η x z) ≤ Real.exp (-((1 - 2 * η) ^ 2 / 2 * (1 / (2 * n)))) := by
    rw [ex_gain_div_gain model nonneg lt_half]
    refine le_trans ?_ (Real.one_sub_le_exp_neg _)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_pr_disagree model k_pos large wrong) (by positivity)) 1
  calc _ ≤ (μ.iid (Fin M)).ex fun samples => ∏ i, gain η y (samples i) / gain η x (samples i) :=
        Law.pr_le_ex _ (fun _ => prod_nonneg fun _ _ => ratio_nonneg _) fun samples as_many => by
          rw [prod_div_distrib, total_gain, total_gain, one_le_div (pow_pos (by linarith) _)]
          exact pow_le_pow_right₀ (by linarith) as_many
    _ = (μ.ex fun z => gain η y z / gain η x z) ^ M := by
        rw [Law.ex_pi_prod (fun _ => μ) fun _ z => gain η y z / gain η x z, prod_const, card_fin]
    _ ≤ Real.exp (-((1 - 2 * η) ^ 2 / 2 * (1 / (2 * n)))) ^ M :=
        pow_le_pow_left₀ (μ.ex_nonneg _ ratio_nonneg) one_sample M
    _ = _ := by
        rw [← Real.exp_nat_mul]
        exact congrArg Real.exp (by ring)

end SparseSearchToDecision.Lpn
