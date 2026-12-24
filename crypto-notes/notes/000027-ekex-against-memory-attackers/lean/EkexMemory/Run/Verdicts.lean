import EkexMemory.Run.Plans
import EKEX.DirectProduct.Runs

/-! # What becomes of a run

A run is *hidden* if the parties agree and Alice could have decoded the samples under either coset. The second event depends only on
the noise, and on it the first depends only on the story and the dialogues. -/

noncomputable section
namespace EkexMemory.Parameters
open EKEX
variable {P : Parameters}

open Classical in
def Plan.verdict (x : P.Plan) : Verdict :=
  if x.guess = some x.story.a then (if ∀ j, P.Quiet x.noise j then .hidden else .exposed)
  else if x.guess = none then .discarded else .disagreeing

theorem Plan.verdict_discarded (x : P.Plan) : x.verdict = .discarded ↔ x.guess = none := by
  unfold verdict; split_ifs <;> simp [*]

theorem Plan.verdict_disagreeing (x : P.Plan) : x.verdict = .disagreeing ↔ x.guess = some (!x.story.a) := by
  have other : ∀ (g : Option Bool) (a : Bool), g = some (!a) ↔ g ≠ some a ∧ g ≠ none := by decide
  rw [other, verdict]; split_ifs <;> simp [*]

theorem Plan.verdict_hidden (x : P.Plan) : x.verdict = .hidden ↔ (∀ j, P.Quiet x.noise j) ∧ x.guess = some x.story.a := by
  unfold verdict; split_ifs <;> simp [-Bool.forall_bool, *]

theorem decoded_of_quiet {s : Story P.last} {d : P.Noise} (h : P.Quiet d s.a) : P.decoded s d = s.plain := h.decode_eq _

variable (P)

/-- The noise, given that the samples can be decoded under both cosets. -/
def quietLaw : Law P.Noise := P.noiseLaw.cond fun d => ∀ j, P.Quiet d j

/-- The probability that the samples can be decoded under both cosets. -/
def quiet : ℝ := P.noiseLaw.pr fun d => ∀ j, P.Quiet d j

/-- The plan of a real run with the tale `t`. -/
def agreeingPlan (t : Tale P.last) (d : P.Noise) : P.Plan := P.realPlan t.1 (d, t.2.2, some t.1.a)

/-- The plan of an ideal run that shows the tale `t`. -/
def idealPlan (t : Tale P.last) (d : P.Noise) : Law P.Plan := law fun blind => ⟨true, t.1, t.2.1, d, t.2.2, some false, blind⟩

theorem ex_hidden (pos : 0 < P.last) (a : Bool) (φ : P.Plan → ℝ) :
    ((P.planLaw a).ex fun x => if x.verdict = .hidden then φ x else 0) =
      P.strategy.agrees * P.quiet * (tales P.strategy P.last a).ex fun t => P.quietLaw.ex fun d => φ (P.agreeingPlan t d) := by
  classical
  rw [mul_comm _ P.quiet, mul_assoc, Law.ex_comm (tales ..), ← Law.ex_const_mul, quiet, quietLaw, Law.pr_mul_ex_cond]
  simp only [planLaw, choices, Law.ex_bind, Law.ex_map]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun d => ?_)
  by_cases h : ∀ j, P.Quiet d j
  · refine Eq.trans (Law.ex_congr _ fun s => ?_)
      ((ex_talk_agreeing pos P.strategy a fun s talk => φ (P.realPlan s (d, talk, some s.a))).trans (ite_eq_left h).symm)
    rw [decoded_of_quiet (h s.a)]
    exact Law.ex_congr _ fun t => if_ctx_congr ((Plan.verdict_hidden _).trans (and_iff_right h)) (fun e => by rw [← e]) fun _ => rfl
  · rw [ite_eq_right h]
    have this (s t) : (P.realPlan s (d, t)).verdict ≠ .hidden := fun e => h ((Plan.verdict_hidden _).1 e).1
    simp only [this, ite_false, Law.ex_const]

/-- A run is hidden equally often for both bits. -/
theorem pr_hidden (pos : 0 < P.last) (a : Bool) : ((P.planLaw a).pr fun x => x.verdict = .hidden) = P.strategy.agrees * P.quiet := by
  rw [Law.pr_eq, P.ex_hidden pos a fun _ => 1]
  simp only [Law.ex_const, mul_one]

/-- In a hidden run the tale and the noise are independent. -/
theorem planLaw_hidden (pos : 0 < P.last) (often : 0 < P.strategy.agrees * P.quiet) (a : Bool) :
    ((P.planLaw a).cond fun x => x.verdict = .hidden) = (tales P.strategy P.last a).bind fun t => P.quietLaw.map (P.agreeingPlan t) := by
  refine Law.ext' fun φ => mul_left_cancel₀ often.ne' (Eq.trans ?_ (P.ex_hidden pos a φ))
  rw [← P.pr_hidden pos a, Law.pr_mul_ex_cond]

/-- Let an event on Bob's bit have probability at most `x` if Alice decodes correctly, and at most `y` in any case. -/
theorem pr_guess_le {a : Bool} {δ x y : ℝ} (rare : (P.noiseLaw.pr fun d => ¬P.Quiet d a) ≤ δ) (le : x ≤ y) (E : Option Bool → Prop)
    (right : ∀ s : Story P.last, s.a = a → (s.talk P.strategy s.plain).pr (E ·.2) ≤ x)
    (always : ∀ (s : Story P.last) v, s.a = a → (s.talk P.strategy v).pr (E ·.2) ≤ y) :
    (P.planLaw a).pr (E ·.guess) ≤ x + (y - x) * δ := by
  classical
  refine Law.ex_le_const (unif _) fun b => Law.ex_le_const (unif _) fun coins => ?_
  refine le_trans (Law.ex_mono P.noiseLaw (ψ := fun d => x + (y - x) * if ¬P.Quiet d a then 1 else 0) fun d => ?_) ?_
  · change (Story.talk ⟨a, b, coins⟩ P.strategy (P.decoded ⟨a, b, coins⟩ d)).pr (E ·.2) ≤ _
    by_cases h : P.Quiet d a
    · rw [decoded_of_quiet (s := ⟨a, b, coins⟩) h, ite_eq_right (not_not_intro h), mul_zero, add_zero]; exact right _ rfl
    · rw [ite_eq_left h, mul_one, add_sub_cancel]; exact always _ _ rfl
  · rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left rare (sub_nonneg.2 le))

end EkexMemory.Parameters
