import Shared.Probability.Uniform
import Shared.Probability.Concentration.SubGaussian

/-!
# Multiplicative weights and strategies of small support

The regret bound of Freund and Schapire's Hedge algorithm gives the theorem of Lipton, Young and Althöfer: a nearly
optimal strategy can be a uniform entry of a list whose length is logarithmic in the opponent's number of choices.
-/

noncomputable section

open Finset

variable {ι κ : Type*} {a b η ε v : ℝ}

namespace Law

/-- The prior `μ`, with the weight of each `i` multiplied by `exp (-η L i)`. -/
def hedge (μ : Law ι) (η : ℝ) (L : ι → ℝ) : Law ι :=
  have pos := μ.ex_pos fun i => Real.exp_pos (-η * L i)
  μ.tilt (fun i => Real.exp (-η * L i) / μ.ex fun i => Real.exp (-η * L i))
    (fun _ => (div_pos (Real.exp_pos _) pos).le) (by rw [ex_div_const, div_self pos.ne'])

theorem ex_hedge (μ : Law ι) (η : ℝ) (L φ : ι → ℝ) :
    (μ.hedge η L).ex φ = (μ.ex fun i => Real.exp (-η * L i) * φ i) / μ.ex fun i => Real.exp (-η * L i) := by
  simp only [hedge, ex_tilt, div_mul_eq_mul_div, ex_div_const]

/-- The regret bound: with losses `ℓ t i` in `[a, b]`, Hedge loses little more than any fixed choice `i`. -/
theorem hedge_regret (μ : Law ι) (η : ℝ) (ℓ : ℕ → ι → ℝ) (T : ℕ) (bound : ∀ t < T, ∀ i, a ≤ ℓ t i ∧ ℓ t i ≤ b) {i : ι}
    (hi : 0 < μ.mass i) : η * ∑ t ∈ range T, (μ.hedge η fun i => ∑ s ∈ range t, ℓ s i).ex (ℓ t) ≤
      η * ∑ t ∈ range T, ℓ t i - Real.log (μ.mass i) + T * (η ^ 2 * (b - a) ^ 2 / 8) := by
  have potential : (μ.ex fun i => Real.exp (-η * ∑ t ∈ range T, ℓ t i)) ≤
      Real.exp (∑ t ∈ range T, (η ^ 2 * (b - a) ^ 2 / 8 - η * (μ.hedge η fun i => ∑ s ∈ range t, ℓ s i).ex (ℓ t))) := by
    induction T with
    | zero => simp
    | succ T ih =>
      have step := subGaussian_of_bounded (μ := μ.hedge η fun i => ∑ s ∈ range T, ℓ s i) (X := ℓ T)
        (fun i _ => bound T T.lt_succ_self i) (-η)
      rw [sum_range_succ, Real.exp_add]
      generalize (μ.hedge η fun i => ∑ s ∈ range T, ℓ s i).ex (ℓ T) = m at step ⊢
      rw [ex_hedge, div_le_iff₀ (μ.ex_pos fun _ => Real.exp_pos _)] at step
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih fun t ht => bound t (by omega)) (Real.exp_pos _).le)
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right step (Real.exp_pos (-η * m)).le).trans_eq ?_)
      · rw [← ex_mul_const]
        refine μ.ex_congr fun i => ?_
        rw [← Real.exp_add, ← Real.exp_add, sum_range_succ]
        exact congrArg Real.exp (by ring)
      · rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        exact congrArg (_ * Real.exp ·) (by ring)
  have le := (μ.mass_mul_le_ex (fun _ => (Real.exp_pos _).le) i).trans potential
  rw [← Real.exp_log hi, ← Real.exp_add, Real.exp_le_exp, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at le
  linarith

end Law

/-- The minimax theorem with a short list. Suppose that payoffs lie in `[a, b]`, and that for every law of inputs some
strategy of the class `Q` has mean payoff at least `v`. Then `(b - a)² ln |ι| / 2ε²` strategies of the class have
average payoff at least `v - ε` on every input. -/
theorem minimax_sparse [Fintype ι] [Nonempty ι] (Q : κ → Prop) (A : ι → κ → ℝ) (hab : a < b)
    (bound : ∀ i j, Q j → a ≤ A i j ∧ A i j ≤ b) (h : ∀ μ : Law ι, ∃ j, Q j ∧ v ≤ μ.ex (A · j)) (hε : 0 < ε) {N : ℕ}
    (long : (b - a) ^ 2 * Real.log (Fintype.card ι) ≤ 2 * N * ε ^ 2) :
    ∃ js : Fin N → κ, (∀ t, Q (js t)) ∧ ∀ i, N * (v - ε) ≤ ∑ t, A i (js t) := by
  choose reply inClass good using h
  have width : 0 < (b - a) ^ 2 := pow_pos (sub_pos.2 hab) 2
  obtain ⟨η, pos, rfl⟩ : ∃ η, 0 < η ∧ ε = η * (b - a) ^ 2 / 4 :=
    ⟨4 * ε / (b - a) ^ 2, div_pos (by linarith) width, by rw [div_mul_cancel₀ _ width.ne']; ring⟩
  -- the inputs are played by Hedge, and each strategy is the reply to its current law
  let L (t : ℕ) : ι → ℝ := (fun L i => L i + A i (reply ((unif ι).hedge η L)))^[t] 0
  let js (t : ℕ) : κ := reply ((unif ι).hedge η (L t))
  have total (t) (i) : ∑ s ∈ range t, A i (js s) = L t i := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [sum_range_succ, ih]
      simp only [L, js, Function.iterate_succ_apply']
  refine ⟨fun t => js t, fun _ => inClass _, fun i => ?_⟩
  have regret := (unif ι).hedge_regret η (fun t i => A i (js t)) N (fun t _ i => bound i _ (inClass _)) (i := i)
    (by rw [mass_unif]; exact one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
  have won : N * v ≤ ∑ t ∈ range N, ((unif ι).hedge η (L t)).ex (A · (js t)) := by
    simpa using sum_le_sum fun t (_ : t ∈ range N) => good ((unif ι).hedge η (L t))
  have entropy : Real.log (Fintype.card ι) ≤ N * (η ^ 2 * (b - a) ^ 2 / 8) :=
    le_of_mul_le_mul_left (long.trans_eq (by ring)) width
  simp only [total, mass_unif, one_div, Real.log_inv] at regret
  rw [Fin.sum_univ_eq_sum_range (fun t => A i (js t)), total]
  refine le_of_mul_le_mul_left ?_ pos
  linarith [(mul_le_mul_of_nonneg_left won pos.le).trans regret]

/-- A short list of samples from `ν` reproduces the means of finitely many bounded functions. -/
theorem Law.exists_sparse_approximation [Fintype ι] [Nonempty ι] (ν : Law κ) (A : ι → κ → ℝ) (hab : a < b)
    (bound : ∀ i, ∀ j ∈ ν.support, a ≤ A i j ∧ A i j ≤ b) (hε : 0 < ε) {N : ℕ}
    (long : 2 * (b - a) ^ 2 * Real.log (2 * Fintype.card ι) ≤ N * ε ^ 2) :
    ∃ js : Fin N → κ, (∀ t, js t ∈ ν.support) ∧ ∀ i, |∑ t, A i (js t) - N * ν.ex (A i)| ≤ N * ε := by
  obtain ⟨js, mem, close⟩ := minimax_sparse (a := a - b) (b := b - a) (v := 0) (N := N) (· ∈ ν.support)
    (fun (k : Bool × ι) j => (if k.1 then 1 else -1) * (A k.2 j - ν.ex (A k.2))) (by linarith)
    (fun k j hj => by
      have lo := ν.const_le_ex_support fun j hj => (bound k.2 j hj).1
      have hi := ν.ex_le_const_support fun j hj => (bound k.2 j hj).2
      obtain ⟨lo', hi'⟩ := bound k.2 j hj
      beta_reduce
      split_ifs <;> constructor <;> linarith)
    (fun μ => by
      obtain ⟨j, hj, le⟩ := ν.exists_mem_ex_le fun j => μ.ex fun k => (if k.1 then 1 else -1) * (A k.2 j - ν.ex (A k.2))
      refine ⟨j, hj, le_trans (le_of_eq ?_) le⟩
      rw [Law.ex_comm]
      simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_const, sub_self, mul_zero])
    hε (by rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]; linarith)
  refine ⟨js, mem, fun i => ?_⟩
  have up := close (true, i)
  have down := close (false, i)
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ite_true,
    Bool.false_eq_true, ite_false] at up down
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Greedy covering. If under every law on `s` some strategy of the class succeeds with probability `p`, and
`|s| (1 - p)^N < 1`, then on every input of `s` one of `N` fixed strategies succeeds. -/
theorem exists_short_cover (s : Finset ι) (Q : κ → Prop) (wins : ι → κ → Prop) {p : ℝ} (one : p ≤ 1)
    (h : ∀ μ : Law ι, μ.support ⊆ s → ∃ j, Q j ∧ p ≤ μ.pr (wins · j)) {N : ℕ} (long : s.card * (1 - p) ^ N < 1) :
    ∃ J : Finset κ, J.card ≤ N ∧ (∀ j ∈ J, Q j) ∧ ∀ i ∈ s, ∃ j ∈ J, wins i j := by
  classical
  induction N generalizing s with
  | zero =>
    obtain rfl : s = ∅ := card_eq_zero.1 (Nat.lt_one_iff.1 (by rw [pow_zero, mul_one] at long; exact_mod_cast long))
    exact ⟨∅, by simp⟩
  | succ N ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, by simp⟩
    obtain ⟨j, hj, good⟩ := h (unifOn s ne) fun i hi => by
      by_contra out
      exact Law.mem_support.1 hi (by rw [unifOn, Law.mass_ofFinset, ite_eq_right out])
    rw [pr_unifOn, le_div_iff₀ (Nat.cast_pos.2 ne.card_pos)] at good
    have split : ((s.filter (wins · j)).card : ℝ) + (s.filter fun i => ¬wins i j).card = s.card := by
      exact_mod_cast card_filter_add_card_filter_not _
    obtain ⟨J, card, inClass, cover⟩ := ih (s.filter fun i => ¬wins i j) (fun μ sub => h μ (sub.trans (filter_subset _ _))) (by
      rw [pow_succ', ← mul_assoc] at long
      exact (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sub_nonneg.2 one) N)).trans_lt long)
    refine ⟨insert j J, (card_insert_le _ _).trans (by omega), (forall_mem_insert _ _ _).2 ⟨hj, inClass⟩, fun i hi => ?_⟩
    by_cases win : wins i j
    · exact ⟨j, mem_insert_self _ _, win⟩
    · exact (cover i (mem_filter.2 ⟨hi, win⟩)).imp fun _ h => ⟨mem_insert_of_mem h.1, h.2⟩
