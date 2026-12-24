import AlekhnovichSize.Size.FewVectors.Near
import AlekhnovichSize.Size.FewVectors.Overlap

/-!
# On a small set of positions, a vector of fixed weight has nearly independent bits

This is Step 3 of Lemma A.10. Reveal the positions one at a time. As long as few ones have been seen, the next position is a one
with probability close to `t / n`. Many ones are seen so rarely, under either law, that this case can be ignored. The argument
gives both bounds at once, and does not need Stirling's formula.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Cryptography Finset Real

variable {n t : ℕ} {U : Finset (Fin n)} {a : Fin n} {x : Str n} {γ ε J : ℝ}

/-- `f` agrees with `x` on the positions in `U`. -/
abbrev Agree (U : Finset (Fin n)) (x f : Str n) : Prop := Set.EqOn f x U

theorem Agree.hits_eq {f : Str n} (h : Agree U x f) : hits U f = hits U x :=
  congrArg card (filter_congr fun ν hν => by rw [h hν])

/-- The ones that have not been seen are spread evenly over the other positions. -/
theorem pr_agree_and_one (le : t ≤ n) (x : Str n) (fresh : a ∉ U) :
    ((fixedWeight n t).pr fun f => Agree U x f ∧ f a = 1) = (t - hits U x) / (n - #U) * (fixedWeight n t).pr (Agree U x) := by
  classical
  have same (b) (hb : b ∈ Uᶜ) :
      ((fixedWeight n t).pr fun f => Agree U x f ∧ f b = 1) = (fixedWeight n t).pr fun f => Agree U x f ∧ f a = 1 := by
    conv_rhs => rw [← fixedWeight_map_perm le (Equiv.swap a b), Law.pr_map]
    refine Law.pr_congr _ fun f => and_congr (forall₂_congr fun ν hν => ?_) (by simp)
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact fresh hν) (by rintro rfl; exact mem_compl.1 hb hν)]
  have total : ∑ b ∈ Uᶜ, ((fixedWeight n t).pr fun f => Agree U x f ∧ f b = 1) =
      (t - hits U x) * (fixedWeight n t).pr (Agree U x) := by
    rw [← Law.ex_card_filter, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_congr_support _ fun f hf => ?_
    by_cases h : Agree U x f
    · rw [← h.hits_eq, ← (mem_support_fixedWeight le).1 hf, ← hits_add_hits_compl U f]
      simp [h, hits]
    · simp [h]
  have rest : (n - #U : ℝ) = #Uᶜ := by rw [card_compl, Nat.cast_sub (card_le_univ U), Fintype.card_fin]
  have pos : (0 : ℝ) < #Uᶜ := by exact_mod_cast card_pos.2 ⟨a, mem_compl.2 fresh⟩
  rw [div_mul_eq_mul_div, ← total, sum_congr rfl same, sum_const, nsmul_eq_mul, rest, mul_div_cancel_left₀ _ pos.ne']

theorem pr_fixedWeight_one (le : t ≤ n) (a : Fin n) : ((fixedWeight n t).pr fun f => f a = 1) = t / n := by
  have := pr_agree_and_one le 0 (notMem_empty a)
  unfold Agree at this
  simpa [hits] using this

theorem pr_agree_insert (le : t ≤ n) (x : Str n) (fresh : a ∉ U) : (fixedWeight n t).pr (Agree (insert a U) x) =
    (if x a = 1 then (t - hits U x) / (n - #U) else 1 - (t - hits U x) / (n - #U) : ℝ) * (fixedWeight n t).pr (Agree U x) := by
  split_ifs with h
  · rw [← pr_agree_and_one le x fresh]
    exact Law.pr_congr _ fun f => by simp [Set.EqOn, h, and_comm]
  · rw [one_sub_mul, ← pr_agree_and_one le x fresh, ← Law.pr_and_add_pr_and_not _ (Agree U x) (· a = 1), add_sub_cancel_left]
    exact Law.pr_congr _ fun f => by simp [Set.EqOn, F2.ne_one_iff.1 h, F2.ne_one_iff, and_comm]

/-- After `j` ones have been seen in `u` positions, the rate of the rest is still close to `t / n`. -/
private theorem abs_rate_sub_le {n t j u : ℝ} (n0 : 0 < n) (t0 : 0 ≤ t) (j0 : 0 ≤ j) (u0 : 0 ≤ u) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1 / 2)
    (hj : j ≤ γ * t) (hu : u ≤ γ * n / 2) : |(t - j) / (n - u) - t / n| ≤ γ * (t / n) := by
  have room : 0 < n - u := by nlinarith
  obtain ⟨η, η0, rfl⟩ : ∃ η, 0 ≤ η ∧ t = η * n := ⟨t / n, by positivity, by field_simp⟩
  rw [mul_div_cancel_right₀ _ n0.ne', abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ room, div_le_iff₀ room]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu η0, mul_le_mul_of_nonneg_left γ1 (mul_nonneg η0 u0), mul_nonneg η0 u0]

/-- A light assignment to few positions has nearly the same probability as under independent bits. -/
theorem near_pr_agree (pos : 0 < n) (sparse : 2 * t ≤ n) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1 / 2) (light : hits U x ≤ γ * t)
    (few : #U ≤ γ * n / 2) : Near (2 * γ * hits U x + 4 * γ * (#U * (t / n))) ((fixedWeight n t).pr (Agree U x))
      ((bernoulliBits (Fin n) (t / n)).pr (Agree U x)) := by
  have n0 : (0 : ℝ) < n := by positivity
  have η0 : (0 : ℝ) ≤ t / n := by positivity
  have η1 : (t / n : ℝ) ≤ 1 / 2 := (div_le_iff₀ n0).2 (by linarith [show (2 * t : ℝ) ≤ n by exact_mod_cast sparse])
  rw [show (bernoulliBits (Fin n) (t / n)).pr (Agree U x) = ∏ ν ∈ U, (bernoulliBit (t / n)).mass (x ν) from
    Law.pr_pi_forall_mem _ U fun ν b => b = x ν]
  induction U using Finset.induction with
  | empty => simpa [hits, Law.pr_eq_one _ (E := Agree ∅ x) (by simp [Agree])] using Near.refl 1
  | insert a U fresh ih =>
    have light' : hits U x ≤ γ * t := le_trans (by exact_mod_cast hits_mono (subset_insert a U) x) light
    have few' : #U ≤ γ * n / 2 := le_trans (by exact_mod_cast card_le_card (subset_insert a U)) few
    have rate := abs_rate_sub_le n0 t.cast_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) γ0 γ1 light' few'
    have small := mul_nonneg γ0 η0
    rw [pr_agree_insert (by omega) x fresh, prod_insert fresh, mass_bernoulliBit η0 (by linarith), card_insert_of_notMem fresh,
      show hits (insert a U) x = (if x a = 1 then 1 else 0) + hits U x by simp only [hits, card_filter, sum_insert fresh]]
    split_ifs
    · exact ((Near.of_abs_sub_le η0 γ0 γ1 rate).mul (ih light' few')).mono (by push_cast; linarith)
    · refine ((Near.of_abs_sub_le (γ := 2 * γ * (t / n)) (by linarith) (by linarith) (by nlinarith) ?_).mul (ih light' few')).mono
        (by push_cast; linarith)
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      linarith [mul_le_mul_of_nonneg_left η1 small]

/-- An event that depends on few positions, and is not too rare, has nearly the same probability as under independent bits. The
number `J` is a generous bound on the ones in these positions. -/
theorem near_pr_fixedWeight {G : Str n → Prop} (pos : 0 < t) (sparse : 2 * t ≤ n) (depends : DependsOn G U)
    (mean : 6 * (#U * (t / n)) ≤ J) (light : J ≤ γ * t) (γ1 : γ ≤ 1 / 2) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2)
    (likely : 2 ^ (-J) ≤ ε * (bernoulliBits (Fin n) (t / n)).pr G) :
    Near (3 * γ * J + 2 * ε) ((fixedWeight n t).pr G) ((bernoulliBits (Fin n) (t / n)).pr G) := by
  have npos : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by positivity
  have t0 : (0 : ℝ) < t := by positivity
  have η0 : (0 : ℝ) < t / n := by positivity
  have η1 : (t / n : ℝ) ≤ 1 := (div_le_one n0).2 (by exact_mod_cast show t ≤ n by omega)
  have J0 : 0 ≤ J := by linarith [mul_nonneg (Nat.cast_nonneg #U) η0.le]
  have γ0 : 0 ≤ γ := le_of_mul_le_mul_right (by linarith) t0
  have few : #U ≤ γ * n / 2 := le_of_mul_le_mul_right (by rw [show γ * n / 2 * (t / n) = γ * t / 2 by field_simp]; linarith) η0
  -- The light assignments, one by one.
  have main : Near (3 * γ * J) ((fixedWeight n t).pr fun f => G f ∧ hits U f < J)
      ((bernoulliBits (Fin n) (t / n)).pr fun f => G f ∧ hits U f < J) := by
    simp only [Law.pr_eq_sum_fiber _ (fun f => G f ∧ hits U f < J) fun f (ν : U) => f ν]
    refine Near.sum _ (by positivity) (fun _ => Law.pr_nonneg ..) fun y => ?_
    by_cases h : ∃ x : Str n, (fun ν : U => x ν) = y ∧ G x ∧ hits U x < J
    · obtain ⟨x, rfl, hG, lt⟩ := h
      have event (f : Str n) : ((fun ν : U => f ν) = (fun ν : U => x ν) ∧ G f ∧ hits U f < J) ↔ Agree U x f :=
        ⟨fun h ν hν => congrFun h.1 ⟨ν, hν⟩, fun h => ⟨funext fun ν => h ν.2, (depends h).mpr hG, by rwa [h.hits_eq]⟩⟩
      simp only [event]
      exact (near_pr_agree npos sparse γ0 γ1 (by linarith) few).mono
        (by linarith [mul_le_mul_of_nonneg_left lt.le γ0, mul_le_mul_of_nonneg_left mean γ0, mul_nonneg γ0 J0])
    · simp only [Law.pr_eq_zero _ (not_exists.1 h)]
      exact (Near.refl 0).mono (by positivity)
  -- The heavy ones are negligible under both laws.
  have heavy {μ : Law (Str n)} (h : μ.SubPoisson (fun f => hits U f) (#U * (t / n))) :
      μ.pr G ≤ (μ.pr fun f => G f ∧ hits U f < J) + ε * (bernoulliBits (Fin n) (t / n)).pr G :=
    (μ.pr_le_add fun f hG => (lt_or_ge (hits U f : ℝ) J).imp_left (And.intro hG)).trans
      (add_le_add le_rfl ((h.six_times mean J0).trans likely))
  have fixed := heavy (subPoisson_hits npos (by omega) U)
  have independent := heavy (μ := bernoulliBits (Fin n) (t / n)) <| by
    have := Law.subPoisson_count_iid (bernoulliBit (t / n)) U (· = 1)
    rwa [← Law.mass_def, mass_bernoulliBit η0.le η1, ite_eq_left rfl] at this
  have part (μ : Law (Str n)) : (μ.pr fun f => G f ∧ hits U f < J) ≤ μ.pr G := μ.pr_mono fun _ => And.left
  have y0 := (bernoulliBits (Fin n) (t / n)).pr_nonneg G
  refine Near.of_le (by positivity) y0 (le_trans ?_ ((main.ge (Law.pr_nonneg ..)).trans (part _))) ?_
  · rw [neg_add, exp_add, mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right (exp_neg_two_mul_le_one_sub ε0 ε1) y0]) (exp_pos _).le
  · have upper := (main.le (Law.pr_nonneg ..)).trans (mul_le_mul_of_nonneg_left (part _) (exp_pos _).le)
    have : exp (3 * γ * J) + ε ≤ exp (3 * γ * J + 2 * ε) := by
      rw [exp_add]
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (2 * ε)) (exp_pos (3 * γ * J)).le,
        mul_le_mul_of_nonneg_left (one_le_exp (x := 3 * γ * J) (by positivity)) ε0]
    linarith [mul_le_mul_of_nonneg_right this y0]

end AlekhnovichSize.FewVectors
