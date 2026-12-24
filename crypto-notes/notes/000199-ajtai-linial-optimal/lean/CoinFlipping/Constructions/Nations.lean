import CoinFlipping.Constructions.Nation

/-!
# Many nations

The output is `true` if every nation says yes. The nations may share their players, so they are not independent, and
Ajtai and Linial need a delicate estimate of the probability of `true`. We avoid it in two steps. If each nation decides
at random which bits count as yes, then at any fixed input the nations *are* independent, so some choice makes the
probability at most `1/2`. Then we drop nations, one at a time, until it is about to exceed `1/2`.
-/

noncomputable section

namespace CoinFlipping.Nation

open Filter Finset

variable {n m t N : ℕ}

/-- Some choice of the bits that count as yes makes it likely that a nation says no. -/
theorem exists_signs (ν : Fin N → Nation n m t) (enough : 1 ≤ N * noChance m t) :
    ∃ yes : Fin N → Fin n → Bool, ((unif (Fin n → Bool)).pr fun x => ∀ a, ¬(ν a).SaysNo (yes a) x) ≤ 1 / 2 := by
  classical
  have fixed (x : Fin n → Bool) :
      (((unif (Fin n → Bool)).iid (Fin N)).pr fun yes => ∀ a, ¬(ν a).SaysNo (yes a) x) = (1 - noChance m t) ^ N := by
    have one (a : Fin N) : ((unif (Fin n → Bool)).pr fun yes => ¬(ν a).SaysNo yes x) = 1 - noChance m t := by
      rw [Law.pr_not, ← (ν a).pr_saysNo x]
      exact congrArg _ (Law.pr_congr _ fun yes => by simp only [SaysNo, eq_comm])
    rw [Law.pr_pi_forall _ fun a yes => ¬(ν a).SaysNo yes x]
    simp [one]
  obtain ⟨yes, h⟩ := ((unif (Fin n → Bool)).iid (Fin N)).exists_le_ex fun yes =>
    (unif (Fin n → Bool)).pr fun x => ∀ a, ¬(ν a).SaysNo (yes a) x
  refine ⟨yes, h.trans ((Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun x => (fixed x).trans_le ?_))⟩
  have le_one : noChance m t ≤ 1 := pow_le_one₀ (sub_nonneg.2 (inv_two_pow_le_one t)) (sub_le_self _ (by positivity))
  rw [one_div]
  exact (Real.one_sub_pow_le_inv (noChance_nonneg m t) le_one N).trans (inv_anti₀ two_pos (by linarith))

/-- Among unlikely events that together are likely, some have a union of probability close to `1/2`. -/
theorem exists_balanced_subfamily {α κ : Type} (μ : Law α) {E : κ → α → Prop} {p : ℝ} (rare : ∀ a, μ.pr (E a) ≤ p)
    (s : Finset κ) (h : (μ.pr fun x => ∀ a ∈ s, ¬E a x) ≤ 1 / 2) :
    ∃ s : Finset κ, |(μ.pr fun x => ∀ a ∈ s, ¬E a x) - 1 / 2| ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [μ.pr_eq_one (by simp)] at h; norm_num at h
  | insert a s _ ih =>
    rcases le_total (μ.pr fun x => ∀ a ∈ s, ¬E a x) (1 / 2) with le | ge
    · exact ih le
    have : (μ.pr fun x => ∀ a ∈ s, ¬E a x) ≤ (μ.pr fun x => ∀ b ∈ insert a s, ¬E b x) + μ.pr (E a) :=
      μ.pr_le_add fun x hx => or_iff_not_imp_right.2 fun ha => (forall_mem_insert _ _ _).2 ⟨ha, hx⟩
    exact ⟨insert a s, abs_le.2 ⟨by linarith [rare a], by linarith [rare a, μ.pr_nonneg (E a)]⟩⟩

/-- Enough nations give a nearly balanced function, on which the influence of a small coalition is governed by their
total exposure to it. -/
theorem exists_balanced (ν : Fin N → Nation n m t) (enough : 1 ≤ N * noChance m t) :
    ∃ f : (Fin n → Bool) → Bool, |(unif _).pr (f · = true) - 1 / 2| ≤ noChance m t ∧
      ∀ Q, 2 * #Q ≤ 2 ^ t → influence (unif _) f Q ≤ 4 * noChance m t * ∑ a, (ν a).exposure Q := by
  classical
  obtain ⟨yes, h⟩ := exists_signs ν enough
  obtain ⟨s, balanced⟩ := exists_balanced_subfamily (unif _) (fun a => ((ν a).pr_saysNo (yes a)).le) univ (by simpa using h)
  refine ⟨fun x => ∀ a ∈ s, ¬(ν a).SaysNo (yes a) x, by simpa only [decide_eq_true_eq] using balanced, fun Q small => ?_⟩
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun a _ => (ν a).influence_le (yes a) Q small)
  refine le_trans (Law.pr_mono _ fun x ⟨y, hy, differ⟩ => ?_) (Law.pr_exists_le _ _)
  by_contra! same
  exact differ (by simp only [same _ y hy])

/-! ## Sizes -/

/-- With `2 t 2 ^ t` tribes each, it takes about `exp (2 t)` nations for one of them to say no. -/
theorem exists_count (ht : 1 ≤ t) : noChance (2 * t * 2 ^ t) t ≤ Real.exp (-(2 * t)) ∧
    ∃ N : ℕ, 1 ≤ N * noChance (2 * t * 2 ^ t) t ∧ N * noChance (2 * t * 2 ^ t) t ≤ 2 := by
  have rare : noChance (2 * t * 2 ^ t) t ≤ Real.exp (-(2 * t)) :=
    (Real.one_sub_pow_le_exp_neg_mul (inv_two_pow_le_one t) _).trans_eq (by push_cast; field_simp)
  have pos : 0 < noChance (2 * t * 2 ^ t) t :=
    pow_pos (sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))) _
  have le_one := rare.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  generalize noChance (2 * t * 2 ^ t) t = p at *
  refine ⟨rare, ⌈1 / p⌉₊, (div_le_iff₀ pos).1 (Nat.le_ceil _), ?_⟩
  have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (one_div_pos.2 pos).le) pos
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at this
  linarith

/-- If tribes of size `t` need `players t` players, then for large `n` the largest size that fits is large. -/
theorem eventually_exists_size {players : ℕ → ℕ} (unbounded : ∀ t, t ≤ players t) {P : ℕ → Prop}
    (hP : ∀ᶠ t in atTop, P t) : ∀ᶠ n in atTop, ∃ t, P t ∧ players t ≤ n ∧ n < players (t + 1) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hP
  refine eventually_atTop.2 ⟨players T, fun n hn => ?_⟩
  by_contra! h
  have fits : ∀ t ≥ T, players t ≤ n := Nat.le_induction hn fun t ht => h t (hT t ht)
  linarith [fits (T + n + 1) (by omega), unbounded (T + n + 1), T.zero_le]

end CoinFlipping.Nation
