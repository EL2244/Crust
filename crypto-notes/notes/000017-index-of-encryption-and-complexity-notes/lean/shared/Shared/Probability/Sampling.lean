import Shared.Probability.Coupling

/-! # Sampling from uniform coins, and by rejection -/

noncomputable section

variable {α Ω : Type*}

/-- A law with `m` possible outcomes can be sampled from one of `N` equally likely values, with error `m / N`. -/
theorem Law.exists_law_close (μ : Law α) (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    ∃ X : Ω → α, (∀ ω, X ω ∈ μ.support) ∧ Close (μ.support.card / Fintype.card Ω) (law X) μ := by
  classical
  have pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  let share (a : α) : ℕ := ⌊μ.mass a * Fintype.card Ω⌋₊
  have room : Fintype.card (Σ a : μ.support, Fin (share a)) ≤ Fintype.card Ω := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.sum_coe_sort μ.support share, ← Nat.cast_le (α := ℝ), Nat.cast_sum]
    refine (Finset.sum_le_sum fun a _ => Nat.floor_le (mul_nonneg (μ.mass_nonneg a) pos.le)).trans ?_
    rw [← Finset.sum_mul, sum_support_mass, one_mul]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  obtain ⟨a₀, h₀⟩ := μ.support_nonempty
  let X : Ω → μ.support := Function.extend e Sigma.fst fun _ => ⟨a₀, h₀⟩
  have enough (a) (ha : a ∈ μ.support) : μ.mass a - 1 / Fintype.card Ω ≤ (law fun ω => (X ω).1).mass a := by
    have count : share a ≤ (Finset.univ.filter fun ω => (X ω).1 = a).card :=
      (Finset.card_fin _).ge.trans (Finset.card_le_card_of_injOn (fun i => e ⟨⟨a, ha⟩, i⟩)
        (fun i _ => by simp [X, e.injective.extend_apply]) fun i _ j _ h => by simpa using h)
    rw [mass_def (law _), pr_law, pr_unif, le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact (sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)).le.trans (Nat.cast_le.2 count)
  refine ⟨fun ω => X ω, fun ω => (X ω).2, (close_of_mass_ratio_ex (bad := fun _ => False)
    (e := fun a => 1 / Fintype.card Ω / μ.mass a) (fun a => by positivity) fun a ha _ => ?_).mono ?_⟩
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ (mem_support.1 ha)]
    exact enough a ha
  · rw [pr_false, add_zero, ex_eq_sum_support, Finset.sum_congr rfl fun a ha => mul_div_cancel₀ _ (mem_support.1 ha),
      Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Rejection sampling: the first of `t` independent samples that passes a test has the conditional law. -/
theorem Law.ex_iid_find? (μ : Law α) (E : α → Prop) [DecidablePred E] (t : ℕ) (φ : Option α → ℝ) :
    ((μ.iid (Fin t)).ex fun x => φ ((List.ofFn x).find? (E ·))) =
      (1 - μ.pr E) ^ t * φ none + (1 - (1 - μ.pr E) ^ t) * (μ.cond E).ex fun a => φ (some a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have first (a : α) : ((μ.iid (Fin t)).ex fun x => φ ((a :: List.ofFn x).find? (E ·))) =
        (if E a then φ (some a) else 0) + if E a then 0 else (μ.iid (Fin t)).ex fun x => φ ((List.ofFn x).find? (E ·)) := by
      by_cases h : E a <;> simp [h]
    rw [iid, pi_finCons]
    simp only [ex_bind, ex_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [μ.ex_congr first, ex_add, ← pr_mul_ex_cond, ex_ite, ih]
    ring

theorem Law.close_iid_find? (μ : Law α) (E : α → Prop) [DecidablePred E] (t : ℕ) (default : α) :
    Close ((1 - μ.pr E) ^ t) ((μ.iid (Fin t)).map fun x => ((List.ofFn x).find? (E ·)).getD default) (μ.cond E) := by
  classical
  refine close_of_pr_le fun F => ?_
  have nonneg : 0 ≤ (1 - μ.pr E) ^ t := pow_nonneg (sub_nonneg.2 (μ.pr_le_one E)) t
  have h := μ.ex_iid_find? E t fun o => if F (o.getD default) then 1 else 0
  simp only [Option.getD_some, Option.getD_none, ← pr_eq] at h
  rw [pr_map, h]
  split_ifs <;> linarith [mul_nonneg nonneg ((μ.cond E).pr_nonneg F)]
