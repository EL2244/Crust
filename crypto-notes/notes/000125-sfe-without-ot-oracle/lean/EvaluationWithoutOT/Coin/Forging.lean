import EvaluationWithoutOT.Coin.Quitting
import EvaluationWithoutOT.Coin.Protocol

/-!
# A cheater cannot run ahead

The honest party enters a phase by sending one particular tag. Until then the cheater would have to guess that tag in
order to present a longer word. The shorter words show him no more than `Alike` allows, even at the highest level
(equation 8.3). So the number of phases entered is nearly a stopping time.
-/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Classical Dealer Function
open Cryptography (QueryAlg HasQueries)

variable (d : Dealer) (j : Role)

/-- The session as the cheater has it if he never guesses the tag `m`. -/
def accessBefore (m : ℕ) (x : Session) (r : Bool × Request) : Option Reply :=
  if r.2.word.length ≤ m then d.service.access (!j) x r else none

/-- The cheater's gain beyond the bound, if `E v` says that he lets the honest party enter the phase `v`. -/
def surplus (c : Bool) (E : ℕ → Prop) (x : Session) : ℝ :=
  gainAfter j c (firstFailure (d.W + 1) E) x - unfairness d * if 0 < firstFailure (d.W + 1) E then 1 else 0

variable {d j} {m v q : ℕ} {x y : Session} {α : Type}

theorem surplus_congr (c : Bool) {E F : ℕ → Prop} (h : ∀ v ≤ d.W, E v ↔ F v) :
    surplus d j c E x = surplus d j c F x := by
  rw [surplus, surplus, firstFailure_congr (F := F) fun v lt => h v (Nat.le_of_lt_succ lt)]

theorem surplus_le_surplus_add_two (small : unfairness d ≤ 1) (c : Bool) (E F : ℕ → Prop) (x : Session) :
    surplus d j c E x ≤ surplus d j c F x + 2 := by
  have range (F) : -3 / 2 ≤ surplus d j c F x ∧ surplus d j c F x ≤ 1 / 2 := by
    unfold surplus gainAfter
    constructor <;> split_ifs <;>
      linarith [gain_range c (backup x j (firstFailure (d.W + 1) F - 1)), unfairness_nonneg d]
  linarith [(range F).1, (range E).2]

/-- **Equation (8.3).** Before the honest party enters a phase, even the highest level shows the cheater no more than
`Alike` allows. -/
theorem Alike.reply_eq (h : Alike d j v x y) :
    d.reply {!j} d.levels (entry d j v) x = d.reply {!j} d.levels (entry d j v) y := by
  have bound := entry_le d j v
  have horizon : d.horizon d.levels (entry d j v) ≤ v :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.succ_mul]; omega))
  have published : d.published d.levels (entry d j v) ≤ v - 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.succ_mul, Nat.sub_one_mul]; omega))
  have quiet {x} (h : ¬LeaksBy d v x) : ¬d.Leaked d.levels (entry d j v) x := fun ⟨l, hl, e, he, le⟩ =>
    h ⟨l, hl, e, he, le.trans horizon⟩
  refine reply_eq_iff.2 ⟨fun i _ => h.tags i, ?_, Revealed.ext (funext₂ fun i w => ?_) ?_ (funext₂ fun l e => ?_)⟩
  · rintro _ rfl w hw
    exact h.own w ((hw.trans (d.phase_mono (by omega))).trans horizon)
  · simp only [revealed, quiet h.quiet.1, quiet h.quiet.2, false_and, or_false]
    refine ite_congr rfl (fun lt => congrArg some ?_) fun _ => rfl
    obtain rfl | rfl := Bool.eq_or_eq_not i j
    exacts [h.past w (by omega), h.own w (by omega)]
  · have := h.time
    simp only [revealed]
    omega
  · refine ite_congr rfl (fun ⟨hl, he⟩ => ?_) fun _ => rfl
    have : ¬x (.leak l e) ≤ v := fun le => h.quiet.1 ⟨l, hl, e, he, le⟩
    have : ¬y (.leak l e) ≤ v := fun le => h.quiet.2 ⟨l, hl, e, he, le⟩
    omega

/-- A cheater who does not guess the tag `m` learns at most the reply after `m` tags. -/
theorem accessBefore_congr (honest : turn m = j) (h : d.reply {!j} d.levels m x = d.reply {!j} d.levels m y) :
    accessBefore d j m x = accessBefore d j m y :=
  funext fun r => ite_congr rfl (fun short => serve_congr h (by split_ifs <;> simp) (min_le_right ..) fun _ =>
    reach_le short (by split_ifs <;> simp [honest])) fun _ => rfl

/-- An algorithm that knows only the earlier tags is unlikely to guess the tag `m`. -/
theorem pr_forged (honest : turn m = j) (lt : m < d.length) (f : Session → (Bool × Request → Option Reply) → α)
    (few : ∀ x, HasQueries (f x) q) (blind : ∀ x y, tags x m = tags y m → f x = f y) :
    (d.service.sessionLaw.pr fun x => f x (d.service.access (!j) x) ≠ f x (accessBefore d j m x)) ≤
      q / (2 * d.keys ^ 2 + 1 : ℕ) := by
  rw [pr_redraw (a := .tag m) lt]
  refine Law.ex_le_const _ fun x => ?_
  obtain ⟨A, few, run⟩ := few x
  rw [cellLaw_tag]
  -- Refuse all the longer words. The guesses in them do not depend on the tag `m`, so they probably all miss it.
  refine (pr_uniformBelow_le (Nat.succ_pos _) ((A.asked (accessBefore d j m x)).map (·.2.word[m]?.getD 0)).toFinset
    fun b _ differ => by_contra fun missed => differ ?_).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.2 ((List.toFinset_card_le _).trans (by simpa using few.length_le _))) (Nat.cast_nonneg _))
  have earlier (i) (lt : i < m) : update x (.tag m) b (.tag i) = x (.tag i) := update_of_ne (by simpa using lt.ne) _ _
  have unseen := accessBefore_congr (d := d) honest (x := update x (.tag m) b) (y := x)
    (reply_eq_iff.2 ⟨earlier, by simp [backup], rfl⟩)
  rw [blind _ x (tags_eq_iff.2 earlier), unseen, ← run, ← run]
  refine QueryAlg.run_congr fun r hr => ?_
  by_cases short : r.2.word.length ≤ m
  · exact (ite_eq_left short).symm.trans (congrFun unseen r)
  · refine (ite_eq_right fun valid : d.Valid r.2.word _ => missed (List.mem_toFinset.2 (List.mem_map.2 ⟨r, hr, ?_⟩))).trans
      (ite_eq_right short).symm
    rw [valid.2]
    simp [tags, Nat.not_le.1 short]

/-- The cheater decides by `E v` whether the honest party enters the phase `v`. He has the earlier tags, and makes `q`
requests at any level. -/
structure IsCheating (d : Dealer) (j : Role) (q : ℕ) (E : ℕ → Session → (Bool × Request → Option Reply) → Prop) :
    Prop where
  few : ∀ v ≤ d.W, ∀ x, HasQueries (E v x) q
  blind : ∀ v x y, tags x (entry d j v) = tags y (entry d j v) → E v x = E v y

variable {E : ℕ → Session → (Bool × Request → Option Reply) → Prop}

/-- If he never guesses a tag, the number of phases entered is a stopping time. -/
theorem IsCheating.isStoppingTime (h : IsCheating d j q E) :
    IsStoppingTime d j fun x => firstFailure (d.W + 1) fun v => E v x (accessBefore d j (entry d j v) x) :=
  fun v _ x y alike => eq_of_forall_lt_iff fun w => by
    simp only [lt_min_iff, lt_firstFailure]
    refine and_congr_left fun _ => and_congr_right fun _ => forall₂_congr fun u _ => ?_
    simp only [h.blind u x y (tags_eq_iff.2 fun i _ => alike.tags i),
      accessBefore_congr (turn_entry d j u) (alike.mono (by omega)).reply_eq]

/-- **Fairness in one session.** The cheater exceeds the bound only by guessing one of `W + 1` tags. -/
theorem IsCheating.surplus_le (h : IsCheating d j q E) (small : unfairness d ≤ 1) (c : Bool) :
    (d.service.sessionLaw.ex fun x => surplus d j c (fun v => E v x (d.service.access (!j) x)) x) ≤
      2 * ((d.W + 1) * (q / (2 * d.keys ^ 2 + 1 : ℕ))) := by
  let patient (x : Session) (v : ℕ) := E v x (accessBefore d j (entry d j v) x)
  let Forges (x : Session) := ∃ v ∈ Finset.range (d.W + 1), E v x (d.service.access (!j) x) ≠ patient x v
  have fair : (d.service.sessionLaw.ex fun x => surplus d j c (patient x) x) ≤ 0 := by
    simpa only [surplus, Law.ex_sub, Law.ex_const_mul, ← Law.pr_eq, sub_nonpos] using h.isStoppingTime.fair c
  have rare : d.service.sessionLaw.pr Forges ≤ (Finset.range (d.W + 1)).card * (q / (2 * d.keys ^ 2 + 1 : ℕ)) :=
    Law.pr_exists_mem_le_card_mul _ _ fun v hv =>
      have le := Nat.le_of_lt_succ (Finset.mem_range.1 hv)
      pr_forged (turn_entry d j v) (entry_lt le) (E v) (h.few v le) (h.blind v)
  rw [Finset.card_range, Nat.cast_succ d.W] at rare
  refine (ex_le_ex_add_mul_pr _ Forges (fun x => surplus_le_surplus_add_two small c _ (patient x) x)
    fun x honest => surplus_congr c fun v le => ?_).trans (by linarith)
  exact Eq.to_iff (by_contra fun ne => honest ⟨v, Finset.mem_range.2 (Nat.lt_succ_of_le le), ne⟩)

end EvaluationWithoutOT.Coin
