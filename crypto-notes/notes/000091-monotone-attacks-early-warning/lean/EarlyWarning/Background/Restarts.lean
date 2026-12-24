import Shared.Probability.Basic

/-! # Repeating a trial until it succeeds -/

noncomputable section
namespace EarlyWarning
open scoped Classical

variable {α β : Type} {μ ν : Law α} {good : α → Prop} {p : ℝ}

/-- Independent samples of `μ` up to the first good one, but at most `m` of them. -/
def untilSuccess (μ : Law α) (good : α → Prop) : (m : ℕ) → Law (List α)
  | 0 => .pure []
  | m + 1 => μ.bind fun a => if good a then .pure [a] else (untilSuccess μ good m).map (a :: ·)

theorem ex_untilSuccess_succ (m : ℕ) (φ : List α → ℝ) : (untilSuccess μ good (m + 1)).ex φ =
    μ.ex fun a => if good a then φ [a] else (untilSuccess μ good m).ex fun l => φ (a :: l) :=
  μ.ex_congr fun a => by by_cases h : good a <;> simp [h]

theorem untilSuccess_map (f : α → β) {good' : β → Prop} (h : ∀ a, good' (f a) ↔ good a) (m : ℕ) :
    untilSuccess (μ.map f) good' m = (untilSuccess μ good m).map (List.map f) := by
  induction m with
  | zero => rfl
  | succ m ih => exact Law.ext' fun φ => by simp [ex_untilSuccess_succ, ih, h]

theorem close_untilSuccess {ε : ℝ} (h : Close ε μ ν) (good : α → Prop) (m : ℕ) :
    Close (m * ε) (untilSuccess μ good m) (untilSuccess ν good m) := by
  induction m with
  | zero => exact .of_eq rfl (by simp)
  | succ m ih =>
    refine (h.bind_bind (δ := m * ε) fun a => ?_).mono (by push_cast; linarith)
    split_ifs
    exacts [.of_eq rfl ih.nonneg, ih.map _]

variable (likely : p ≤ μ.pr good)
include likely

theorem pr_untilSuccess_fails_le (m : ℕ) : ((untilSuccess μ good m).pr fun l => ∀ a ∈ l, ¬good a) ≤ (1 - p) ^ m := by
  induction m with
  | zero => exact (Law.pr_le_one _ _).trans (by simp)
  | succ m ih =>
    have nonneg : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith [μ.pr_le_one good]) m
    calc _ ≤ μ.ex fun a => if good a then 0 else (1 - p) ^ m := by
          rw [untilSuccess, Law.pr_bind]
          exact μ.ex_mono fun a => by by_cases h : good a <;> simp [h, ih, Law.pr_pure]
      _ ≤ _ := by rw [Law.ex_ite, pow_succ]; nlinarith

theorem ex_length_untilSuccess_le (pos : 0 < p) (m : ℕ) : ((untilSuccess μ good m).ex fun l => l.length) ≤ 1 / p := by
  have inverse : 0 < 1 / p := by positivity
  induction m with
  | zero => simpa [untilSuccess] using pos.le
  | succ m ih =>
    calc _ ≤ μ.ex fun a => if good a then 1 else 1 / p + 1 := by
          rw [ex_untilSuccess_succ]
          exact μ.ex_mono fun a => by split_ifs; exacts [by simp, by simpa [Law.ex_add] using ih]
      _ ≤ _ := by rw [Law.ex_ite]; nlinarith [mul_one_div_cancel pos.ne']

/-- Let `φ` vanish when all the trials fail. If a success after `i` failures contributes at most `x + y i`, then the failures
multiply this by `(1 - p) ^ i` or less, and the contributions form a geometric series. -/
theorem abs_ex_untilSuccess_le (pos : 0 < p) {φ : List α → ℝ} {x y : ℝ} (hy : 0 ≤ y)
    (failure : ∀ past, (∀ a ∈ past, ¬good a) → φ past = 0)
    (success : ∀ past, (∀ a ∈ past, ¬good a) → |μ.ex fun a => if good a then φ (past ++ [a]) else 0| ≤ x + y * past.length)
    (m : ℕ) : |(untilSuccess μ good m).ex φ| ≤ x / p + y * (1 - p) / p ^ 2 := by
  have fails : 0 ≤ 1 - p := by linarith [μ.pr_le_one good]
  induction m generalizing φ x with
  | zero =>
    have hx : 0 ≤ x := (abs_nonneg _).trans ((success [] nofun).trans (by simp))
    rw [untilSuccess, Law.ex_pure, failure [] nofun, abs_zero]
    positivity
  | succ m ih =>
    set later := (x + y) / p + y * (1 - p) / p ^ 2 with hlater
    have first : |μ.ex fun a => if good a then φ [a] else 0| ≤ x := by simpa using success [] nofun
    have nonneg : 0 ≤ later := by have := (abs_nonneg _).trans first; positivity
    have rest (a : α) : |if good a then 0 else (untilSuccess μ good m).ex fun l => φ (a :: l)| ≤ if good a then 0 else later := by
      split_ifs with h
      · simp
      refine ih (fun past bad => failure _ (List.forall_mem_cons.2 ⟨h, bad⟩)) fun past bad => ?_
      exact (success _ (List.forall_mem_cons.2 ⟨h, bad⟩)).trans (by simp; linarith)
    calc _ = |(μ.ex fun a => if good a then φ [a] else 0) +
            μ.ex fun a => if good a then 0 else (untilSuccess μ good m).ex fun l => φ (a :: l)| := by
          rw [ex_untilSuccess_succ, ← Law.ex_add]
          exact congrArg _ (μ.ex_congr fun a => by split_ifs <;> simp)
      _ ≤ x + μ.ex fun a => if good a then 0 else later :=
          (abs_add_le _ _).trans (add_le_add first ((μ.abs_ex_le _).trans (μ.ex_mono rest)))
      _ ≤ x + (1 - p) * later := by rw [Law.ex_ite]; linarith [mul_le_mul_of_nonneg_right likely nonneg]
      _ = _ := by rw [hlater]; field_simp; ring

end EarlyWarning
