import OneWayToHiding.Transform.Deterministic
import OneWayToHiding.Walk.TimeAverage

/-! # Steps 3 and 4: the bounds for the transform (Theorems 15.5 and 15.6)

Each bound uses the statement about its extractor and nothing else about it. -/

noncomputable section
namespace OneWayToHiding
variable {a b d n : ℕ} {A : Attacker a b} {P : Scheme} {T : Transform P}

/-- A walk that catches her breaks IND-CPA security, even if it keeps some of its reports to itself. The mean of its 4t² false
alarms gives the term in n². -/
theorem Attack.walk_le_cpaAdvantage (X : Attack A T) (m₁ : P.M) (large : 128 ≤ n) {E : ℕ → Extractor A}
    (alarms : ∀ t, (E t).FalseAlarms (4 * t ^ 2)) {reports : ℕ → Environment A → ℝ} (nonneg : ∀ t e, 0 ≤ reports t e)
    (fewer : ∀ t e, reports t e ≤ (E t).outputs e Set.univ) :
    30.7 * (timeAverage n fun t => X.challenge.ex fun s => reports t s.toEnvironment) ≤
      31 * P.cpaAdvantage (X.cpaReduction m₁ fun e => timeAverage n (reports · e)) + 250 * n ^ 2 / Nat.card P.M := by
  have mean (μ : Law (Setting A)) := HasTimeAverage.ex μ fun s =>
    hasTimeAverage_of_le n (nonneg · s.toEnvironment) fun t => (fewer t _).trans ((E t).outputs_le_one ..)
  have caught := X.reports_le_cpaAdvantage m₁ (fun e => timeAverage n (reports · e)) fun ν unknown =>
    (mean ν).le ((hasTimeAverage_sq n).const_mul (4 / Nat.card P.M)) fun t =>
      (ν.ex_mono fun s => fewer t _).trans ((alarms t ν _ unknown).trans_eq (by ring))
  have : (128 : ℝ) ≤ n := by exact_mod_cast large
  have constants : (30.7 * 4 * (2 * n ^ 2 + n) / Nat.card P.M : ℝ) ≤ 250 * n ^ 2 / Nat.card P.M :=
    div_le_div_of_nonneg_right (by nlinarith only [this]) (Nat.cast_nonneg _)
  have : 0 ≤ P.cpaAdvantage (X.cpaReduction m₁ fun e => timeAverage n (reports · e)) := abs_nonneg _
  rw [(mean X.challenge).eq]
  simp only [div_eq_mul_inv] at caught constants ⊢
  linarith

theorem TransformByWalk.of (sparse : UnpredictableSet) (walk : DetectingCircuit) : TransformByWalk := by
  intro a b A d k h n l depth fits large small
  obtain ⟨E, good, loss⟩ := walk a b A k h n l fits large small
  refine ⟨E, fun t => (good t).1, fun P T X m₁ => (X.ccaAdvantage_le sparse depth).trans (add_le_add ?_ le_rfl)⟩
  exact (loss X.challenge).1.trans
    (X.walk_le_cpaAdvantage m₁ large (fun t => (good t).2) (fun t e => (E t).outputs_nonneg _ e) fun _ _ => le_rfl)

theorem TransformInStrictTime.of (sparse : UnpredictableSet) (walk : DetectingCircuit) : TransformInStrictTime := by
  intro a b A d k h n l depth fits large small
  obtain ⟨E, good, loss⟩ := walk a b A k h n l fits large small
  refine ⟨E, fun t => (good t).1, fun P T X m₁ r => ?_⟩
  have early := X.walk_le_cpaAdvantage m₁ large (fun t => (good t).2)
    (reports := fun t e => if t < r * (n + 1) then (E t).outputs e Set.univ else 0)
    (fun t e => by split_ifs; exacts [(E t).outputs_nonneg .., le_rfl])
    fun t e => by split_ifs; exacts [le_rfl, (E t).outputs_nonneg ..]
  have late := timeAverage_le_truncated (p := fun t => (E t).detects X.challenge) n r
    (fun t => Law.ex_nonneg _ _ fun _ => (E t).outputs_nonneg ..) fun t => Law.ex_le_const _ fun _ => (E t).outputs_le_one ..
  have same (t : ℕ) : (X.challenge.ex fun s => if t < r * (n + 1) then (E t).outputs s.toEnvironment Set.univ else 0) =
      if t < r * (n + 1) then (E t).detects X.challenge else 0 := by
    split_ifs
    exacts [rfl, Law.ex_const ..]
  simp only [same] at early
  linarith [X.ccaAdvantage_le sparse depth, (loss X.challenge).1, Real.exp_pos (-r)]

theorem TransformByMeasuredRun.of (sparse : UnpredictableSet) (measured : MeasuredRun) : TransformByMeasuredRun :=
  fun a b A d depth =>
    let ⟨E, cost, alarms, loss⟩ := measured a b A d depth
    ⟨E, cost, fun _ _ X m₁ => X.ccaAdvantage_le_cpa sparse depth m₁ (Real.sqrt_nonneg _) loss alarms⟩

theorem TransformBySegment.of (sparse : UnpredictableSet) (segment : AmplifiedSegment) : TransformBySegment := by
  intro a b A d p depth deep
  obtain ⟨E, Λ, cost, pos, small, alarms, loss⟩ := segment a b A d p depth (by omega)
  refine ⟨E, cost, fun P T X m₁ => (X.ccaAdvantage_le_cpa sparse depth m₁ pos.le loss (alarms deep)).trans (add_le_add ?_ le_rfl)⟩
  rw [mul_add, ← mul_div_assoc, mul_div_cancel₀ _ pos.ne']
  exact add_le_add (mul_le_mul_of_nonneg_right small.le (abs_nonneg _)) le_rfl

theorem TransformOneWay.of (sparse : UnpredictableSet) (guess : WithoutTest) : TransformOneWay := by
  intro a b A d depth
  obtain ⟨E, cost, never, loss⟩ := guess a b A d depth
  exact ⟨E, cost, fun P T X =>
    (X.ccaAdvantage_le sparse depth).trans (add_le_add (X.finds_eq_owAdvantage never ▸ loss X.challenge) le_rfl)⟩

theorem TransformDeterministic.of (sparse : UnpredictableSet) (weak : WeakMeasurements) : TransformDeterministic := by
  intro a b A d depth some
  obtain ⟨E, cost, loss⟩ := weak a b A d depth some
  refine ⟨E, cost, fun P T X deterministic => ?_⟩
  have := (Nat.card_eq_one_iff_unique.1 deterministic).1
  have := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 some : (1 : ℝ) ≤ d)
  exact X.ccaAdvantage_le_ow sparse depth (by positivity) loss

end OneWayToHiding
