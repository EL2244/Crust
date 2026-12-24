import WalkingOut.Oracle.Eve.Ideal.Stages

/-!
# Intersection queries are rare (Section 10.5, step 2)

Given the view, the speaker's queries are independent of the other party's notes. If the earlier stages were complete,
none of that party's items is heavy, and so the queries are unlikely to meet one.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Finset Forest
variable {W : Forest} {Cn M : Type} {T : Attack W Cn M} {s : View W Cn M} {S : Bool} {e j n : ℕ} {ε δ : ℝ}
  {ω : Bool → Cn × W.Config}

/-- Eve's thresholds and numbers of probes suit turns of `n` queries, with a failure probability of `δ` for each of the
two ways in which an epoch can go wrong. -/
structure Attack.Thorough (T : Attack W Cn M) (n : ℕ) (δ : ℝ) : Prop where
  pos : ∀ e, 0 < T.ε e
  δ_pos : 0 < δ
  rises : Monotone T.ε
  /-- A stage has enough probes to reach its threshold. -/
  enough : ∀ e < T.count, 2 * n * (e + 1) < T.ε (e + 1) * T.probes e * δ
  /-- That threshold is low enough for all the queries of the next epoch. -/
  small : ∀ e < T.count, (n + 2 * T.probes e) * (2 * T.ε e) ≤ δ

variable [Finite Cn] [Nonempty Cn]

/-- A fixed query meets the items of a light party with probability at most `2ε`: once for its label and once for its
cell. -/
theorem View.Light.pr_intersects_le (light : s.Light S ε) (q : W.Query) :
    ((s.given S).pr fun v => Intersects s.table (items v.2 (s.notes S v)) q) ≤ 2 * ε := by
  rw [two_mul]
  refine (Law.pr_le_add _ fun v => ?_).trans
    (add_le_add (le_of_not_ge (light (.inr (subject q)))) (le_of_not_ge (light (q.map id Prod.fst))))
  rintro (label | ⟨c, rfl, held, hidden⟩)
  · exact .inl (View.mem_unpublished.2 label)
  · exact .inr (View.mem_unpublished.2 ⟨held, not_not.2 hidden⟩)

namespace Attack

/-! ## The party that is not speaking is light -/

/-- The other party's steps make no item heavy. -/
theorem light_of_idle (idle : S ≠ T.speaker e) (light : (T.view ω e 0).Light S ε) (j : ℕ) :
    (T.view ω e j).Light S ε := by
  induction j with
  | zero => exact light
  | succ j ih =>
    have learns_nothing : (T.next (T.view ω e j) e j ω).given S = (T.view ω e j).given S := by
      simp [View.given, observe, idle]
    intro i heavy
    rw [view_step, View.Heavy, learns_nothing] at heavy
    exact ih i (heavy.trans (Law.pr_mono _ fun _ held => unpublished_idle idle held))

/-- If all the stages so far were complete, neither party has a heavy item. -/
theorem light_of_complete (thorough : T.Thorough n δ) (complete : ∀ i < e, T.Complete (T.view ω (i + 1) 0) i)
    (S : Bool) : (T.view ω e 0).Light S (T.ε e) := by
  induction e with
  | zero => simp [view_start, View.Light, View.Heavy, thorough.pos]
  | succ e ih =>
    obtain rfl | idle := eq_or_ne S (T.speaker e)
    · exact complete e e.lt_succ_self
    · rw [view_epoch]
      exact fun i heavy => light_of_idle idle (ih fun i earlier => complete i (by omega)) _ i
        ((thorough.rises e.le_succ).trans heavy)

/-! ## So its items are missed -/

variable (T) in
/-- Step `j` of epoch `e` makes an intersection query. -/
def IntersectsAt (s : View W Cn M) (e j : ℕ) (ω : Bool → Cn × W.Config) : Prop :=
  ∃ q ∈ T.queries s e j (ω (T.speaker e)),
    Intersects s.table (items (ω (!T.speaker e)).2 (s.notes (!T.speaker e) (ω (!T.speaker e)))) q.2

/-- **Step (2), second half.** While the other party is light, each query is an intersection query with probability at
most `2ε`. Draw that party's randomness last, when the queries are known. -/
theorem pr_light_and_intersects_le (few : T.AtMost n) (nonneg : 0 ≤ ε) (e j : ℕ) :
    ((unif _).pr fun ω => (T.view ω e j).Light (!T.speaker e) ε ∧ T.IntersectsAt (T.view ω e j) e j ω) ≤
      cost n j * (2 * ε) := by
  rw [T.pr_redraw e j (!T.speaker e) fun s ω => s.Light (!T.speaker e) ε ∧ T.IntersectsAt s e j ω]
  refine Law.ex_le_const _ fun ω => ?_
  generalize T.view ω e j = s
  by_cases light : s.Light (!T.speaker e) ε
  · simp only [light, true_and, IntersectsAt, Function.update_self, Function.update_of_ne (Bool.self_ne_not _)]
    refine (pr_exists_mem_list_le _ _ fun q _ => light.pr_intersects_le q.2).trans ?_
    gcongr
    exact length_trace (atMost_algorithm few _)
  · exact (Law.pr_eq_zero _ fun _ both => light both.1).trans_le (by positivity)

/-- **Step (2).** An intersection query needs an incomplete stage or bad luck, each of probability `δ` in each epoch. -/
theorem intersections_are_rare (few : T.AtMost n) (thorough : T.Thorough n δ) :
    ((unif _).pr fun ω => ∃ e < T.count, ∃ j ≤ T.probes e, T.IntersectsAt (T.view ω e j) e j ω) ≤ 2 * T.count * δ := by
  have incomplete : ((unif _).pr fun ω => ∃ e ∈ range T.count, ¬T.Complete (T.view ω (e + 1) 0) e) ≤ T.count * δ := by
    simpa only [card_range] using Law.pr_exists_mem_le_card_mul _ (range T.count) fun e epoch =>
      stages_are_complete few (thorough.pos _).le (thorough.enough e (mem_range.1 epoch))
  have unlucky : ((unif _).pr fun ω => ∃ e < T.count, ∃ j ≤ T.probes e,
      (T.view ω e j).Light (!T.speaker e) (T.ε e) ∧ T.IntersectsAt (T.view ω e j) e j ω) ≤ T.count * δ :=
    calc _ ≤ ∑ e ∈ range T.count, (n + 2 * T.probes e) * (2 * T.ε e) :=
          pr_some_step_le fun e _ j _ => pr_light_and_intersects_le few (thorough.pos e).le e j
      _ ≤ T.count * δ := by simpa using sum_le_sum fun e epoch => thorough.small e (mem_range.1 epoch)
  refine ((Law.pr_le_add _ fun ω => ?_).trans (add_le_add incomplete unlucky)).trans_eq (by ring)
  rintro ⟨e, epoch, j, step, intersects⟩
  refine or_iff_not_imp_left.2 fun complete => ⟨e, epoch, j, step, ?_, intersects⟩
  push Not at complete
  exact light_of_idle (Bool.not_ne_self _)
    (light_of_complete thorough (fun i earlier => complete i (mem_range.2 (earlier.trans epoch))) _) j

end Attack
end WalkingOut.Oracle.Ideal
