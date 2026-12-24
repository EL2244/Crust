import Garbling.Blind.Programming.Poised
import Garbling.Blind.Programming.Shrinking
import Garbling.Blind.Values

/-!
# The programming runs (P3)

These are the postponed turns. Each party runs its circuits on the evaluations of `W` and lists the outputs, while Eve
requests the same values and stores them. Both parties run their circuits at once and on the same table. In a prepared
state nothing that they are likely to draw is left unpublished, so they draw different entries and stay independent.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {α β : Type} {S : State σ} {W : Finset GarbledPair} {i k b : ℕ}

/-- Two procedures that seldom read a common entry are nearly independent, even on the same table. -/
theorem _root_.Garbling.Reads.close_pair {f : Table → α} {g : Table → β} {rf rg : Table → Finset Query}
    (hf : Reads f rf) (hg : Reads g rg) (σ : Setting) :
    Close (σ.table.ex fun H => σ.table.pr fun H' => ∃ q ∈ rf H, q ∈ rg H')
      (σ.table.map fun H => (f H, g H)) ((σ.table.map f).prod (σ.table.map g)) := by
  have same : (σ.table.map fun H => (f H, g H)) =
      (σ.table.prod σ.table).map fun H => (f H.1, g ((rf H.1).piecewise H.1 H.2)) :=
    Law.ext' fun φ => (hf.ex_resample fun a H => φ (a, g H)).symm
  rw [same, Law.map_prod_map]
  refine (close_map_map _ _ _).mono
    ((σ.table.prod σ.table).pr_mono (E' := fun H => ∃ q ∈ rf H.1, q ∈ rg H.2) fun H ne => ?_)
  by_contra apart
  exact ne (congrArg _ (hg _ _ fun q mem => ite_eq_right fun mem' => apart ⟨q, mem', mem⟩).1)

/-- The event (Intersection) for the runs of the view `w`: they draw or compute an entry that `w'` has listed. -/
def Board.RunsInto (B : Board σ) (W : Finset GarbledPair) (w w' : View σ) (H : Table) : Prop :=
  (∃ q ∈ B.draws w W H, q ∈ w'.list) ∨ ∃ e ∈ B.jobs w W, .eval e ∈ w'.list

namespace State

/-- The state after the runs, if each party draws from a table of its own. -/
def run (S : State σ) (W : Finset GarbledPair) : State σ :=
  S.update (S.board.program W) fun _ w => σ.table.map (S.board.runAll w W)

theorem views_run : (S.run W).views = S.views.bind fun v =>
    ((σ.table.map (S.board.runAll (v .alice) W)).prod (σ.table.map (S.board.runAll (v .bob) W))).map
      fun ab => Party.alice.pair ab.1 ab.2 := by
  rw [views, run, update, Law.pi_bind]
  exact Law.bind_congr _ fun v => Law.ext' (Party.ex_pi .alice _)

/-- The runs reserve nothing and publish nothing. -/
theorem Γ_run (ready : S.board.Programmable W) : (S.run W).Γ = S.Γ := by
  rw [Γ, views_run, Law.pr_bind, Γ, Law.pr_eq]
  refine Law.ex_congr _ fun v => ?_
  have same Ha Hb p : (Party.alice.pair (S.board.runAll (v .alice) W Ha) (S.board.runAll (v .bob) W Hb) p).reserved =
    (v p).reserved := by cases p <;> rfl
  simp only [Law.pr_map, Law.pr_prod, Law.ex_map, same, Law.ex_const]
  rw [Law.pr_eq, Law.ex_const]
  exact if_congr (exists_congr fun _ => and_congr_left' (not_congr ready.public_iff)) rfl rfl

theorem slackAfter_run_le : (S.run W).slackAfter ∅ ≤ S.slackAfter W :=
  Finset.sum_le_sum fun p _ => (S.law p).ex_mono fun _ => σ.table.ex_le_const fun H =>
    Nat.cast_le.2 (Board.slackAfter_empty.le.trans (Board.slack_runAll_le H))

namespace Poised

/-! ## Eve follows the runs -/

/-- Both parties make their runs on one table, and Eve requests the values of `W`. This keeps track of the real
execution unless (Guess) or (Intersection) occurs. -/
def runStep (h : S.Poised W i k) : Step S Unit (W.card * σ.Λ) where
  coins := .pure ()
  next _ v H := (S.run W, fun p => S.board.runAll (v p) W H)
  drawn _ v H := Finset.univ.biUnion fun p => S.board.draws (v p) W H
  reads _ v H H' same := by
    have each p := S.board.reads_runAll (v p) W H H' fun q mem => same q (Finset.mem_biUnion.2 ⟨p, by simp, mem⟩)
    simp only [each, and_self]
  eve _ _ stored := (requestValues S.board W stored).map (S.run W, ·)
  bad _ v H := σ.GuessIn W H ∨ ∃ p : Party, S.board.RunsInto W (v p) (v p.other) H
  unlucky _ _ _ := False
  sound _ _ v _ H _ ω tracks good _ := by
    have programmed := tracks.program h.proper.board h.ready h.settled (fun e mem guess => good (.inl ⟨e, mem, guess⟩))
      (fun p q mem listed => good (.inr ⟨p, .inl ⟨q, mem, listed⟩⟩))
      fun p z e mem owns listed => good (.inr ⟨p, .inr ⟨e, Board.mem_jobs.2 ⟨mem, z, owns⟩, listed⟩⟩)
    refine ⟨_, (tracks.yields_values h.ready).map rfl, fun H' same => programmed.refresh_listed same fun q mem => ?_⟩
    obtain ⟨p, -, drawn⟩ := Finset.mem_biUnion.1 mem
    exact ⟨p, Board.mem_runAll.2 (.inr (.inr drawn))⟩

variable (h : S.Poised W i k)
include h

theorem card_draws_le {p : Party} {w : View σ} (mem : w ∈ (S.law p).support) (H : Table) :
    ((S.board.draws w W H).card : ℝ) ≤ σ.n := Nat.cast_le.2 ((h.proper.views p w mem).card_draws_le (h.once p w mem) H)

variable (t : σ.Tuned)
include t

/-- The runs draw at most `n` entries and compute at most `n`, and the other party is unlikely to have listed any. -/
theorem pr_runsInto_le (p : Party) :
    (S.views.ex fun v => σ.table.pr (S.board.RunsInto W (v p) (v p.other))) ≤ σ.n * σ.ε₁ + σ.n * σ.ρ := by
  simp only [views, Party.ex_pi p, Party.pair_self, Party.pair_other]
  refine Law.ex_le_const_support _ fun w mem => (Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun H => ?_)
  refine ((S.law p.other).pr_or_le _ _).trans (add_le_add ?_ ?_)
  · exact (S.pr_listed_le (h.plain _) w W H).trans
      (mul_le_mul_of_nonneg_right (h.card_draws_le mem H) (t.inv_pos _).le)
  · have jobs := (h.proper.views p w mem).card_jobs_le (h.once p w mem)
    exact (Law.pr_exists_mem_le_card_mul _ _ fun e job => h.listed _ e (Board.mem_jobs.1 job).1).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 jobs) (t.inv_pos _).le)

variable (prepared : S.Prepared W)
include prepared

/-- Runs on one table are nearly as independent as runs on two, because Bob is unlikely to draw any of the `n` entries
that Alice draws. -/
theorem close_run : Close (σ.n * σ.ε₃)
    (S.views.bind fun v => σ.table.map fun H => (S.run W, fun p => S.board.runAll (v p) W H))
    ((S.run W).views.map fun v => (S.run W, v)) := by
  have close := Close.bind_ex S.views fun v => ((S.board.reads_runAll (v .alice) W).close_pair
    (S.board.reads_runAll (v .bob) W) σ).map fun ab => (S.run W, Party.alice.pair ab.1 ab.2)
  have pair (f : Party → View σ) : Party.alice.pair (f .alice) (f .bob) = f := funext fun p => by cases p <;> rfl
  simp only [Law.map_map, fun (v : Party → View σ) H => pair fun p => S.board.runAll (v p) W H] at close
  simp only [views_run, Law.bind_map, Law.map_map]
  refine close.mono ?_
  rw [views, Party.ex_pi .alice]
  refine Law.ex_le_const_support _ fun a mem => (Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun H => ?_)
  exact (((S.law .bob).prod σ.table).pr_exists_mem_le_card_mul (S.board.draws a W H)
    (E := fun q bH => q ∈ S.board.draws bH.1 W bH.2) fun q _ => prepared .bob q).trans
      (mul_le_mul_of_nonneg_right (h.card_draws_le mem H) (t.inv_pos _).le)

/-- Eve can follow the runs, at the price of one value for each evaluation of `W`. -/
theorem leads_run : Leads S (.pure (S.run W)) (W.card * σ.Λ) (σ.inv 7) := by
  have rare : (S.views.ex fun v => σ.table.pr (h.runStep.bad () v)) ≤
      W.card * (1 / (σ.x : ℝ) ^ 18) + 2 * (σ.n * σ.ε₁ + σ.n * σ.ρ) := by
    refine (S.views.ex_mono fun v => (Law.pr_or_le _ _ _).trans
      (add_le_add (σ.pr_guessIn_le W) (Law.pr_exists_le _ _))).trans ?_
    rw [Law.ex_add, Law.ex_const, Law.ex_sum]
    exact add_le_add le_rfl (sum_both_le (h.pr_runsInto_le t))
  refine (h.runStep.leads (μ := .pure (S.run W)) (h.close_run t prepared) rare le_rfl (by simp [runStep])).mono
    le_rfl ?_
  rw [t.guess_eq, Setting.ε₁, Setting.ε₃, Setting.ρ, t.n_mul_inv 376 375, t.n_mul_inv 794 793, t.n_mul_inv 343 342]
  linarith [t.card_mul_inv h.card 1800 1410, t.inv_small 1410 7, t.inv_small 375 7, t.inv_small 793 7,
    t.inv_small 342 7, t.inv_pos 7]

/-! ## The state after the runs -/

/-- **Lemma A.10(d).** A fixed query seldom comes to be held in the runs, and an evaluation of `W` never does. -/
theorem pr_newly_held (p : Party) (q : Query) :
    ((S.law p).ex fun w => σ.table.pr fun H =>
      (S.board.program W).Holds (S.board.runAll w W H) q ∧ ¬S.board.Holds w q) ≤
        if ∃ e ∈ W, q = .eval e then 0 else σ.ε₃ := by
  have how w H (new : (S.board.program W).Holds (S.board.runAll w W H) q ∧ ¬S.board.Holds w q) :=
    (new.1.of_runAll h.ready).resolve_left new.2
  by_cases plain : q.IsPlain
  · -- A hash or a garbling has to be drawn.
    rw [ite_eq_right fun ⟨e, _, eq⟩ => plain e eq]
    exact (Law.ex_mono _ fun w => Law.pr_mono _ fun H new =>
      (how w H new).resolve_right fun ⟨e, _, eq, _⟩ => plain e eq).trans (prepared p q)
  -- An evaluation has to match a garbling that has just been drawn.
  have how w H new := (how w H new).resolve_left (mt Board.isPlain_of_draws plain)
  obtain ⟨e, rfl⟩ : ∃ e, q = .eval e := by simpa [Query.IsPlain] using plain
  refine Law.ex_le_const _ fun w => ?_
  split_ifs with mem
  · refine (Law.pr_eq_zero _ fun H new => ?_).le
    obtain ⟨_, _, ⟨⟩, no, -⟩ := how w H new
    exact no (Finset.mem_union_right _ (by simpa using mem))
  · refine (Law.pr_mono _ fun H new => ?_).trans
      ((pr_valid_le σ.x_pos e).trans (t.guess_eq.le.trans (t.inv_le 1800 376)))
    obtain ⟨_, z, ⟨⟩, -, secret, valid⟩ := how w H new
    exact ⟨h.proper.board.large_of_valid secret valid, z, valid⟩

/-- After the runs, the state is ready for another decoupling step (Lemma A.10(b)). -/
theorem ready_run : (S.run W).Ready i k σ.ε₄ := by
  refine ⟨⟨h.proper.board.program h.ready, fun p w' mem => ?_⟩, h.settled, h.round, h.prog, fun p q free => ?_⟩
  · obtain ⟨w, hw, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨H, table, rfl⟩ := Law.mem_support_map.1 mem
    exact (h.proper.views p w hw).runAll h.proper.board (h.once p w hw) h.ready table
  -- The weight of an evaluation of `W` has not grown, and any other has grown from `ε₂` by at most `ε₃`.
  have grown := ((S.law p).prod σ.table).pr_le_add
    (E := fun wH => (S.board.program W).Holds (S.board.runAll wH.1 W wH.2) q)
    fun wH held => (_root_.em (S.board.Holds wH.1 q)).imp_right (And.intro held)
  have before : (((S.law p).prod σ.table).pr fun wH => S.board.Holds wH.1 q) = S.weight p q :=
    congrArg (Law.pr · (S.board.Holds · q)) ((S.law p).prod_map_fst σ.table)
  refine grown.trans ((add_le_add before.le (h.pr_newly_held t prepared p q)).trans ?_)
  split_ifs with mem
  · simpa using h.light p q free
  · have : S.weight p q ≤ σ.inv 388 := by
      cases q with
      | eval e => exact h.rest p e (fun he => mem ⟨e, he, rfl⟩) free
      | _ => exact (h.plain p _ (by simp)).trans (t.inv_le 794 388)
    rw [Setting.ε₃, Setting.ε₄]
    linarith [t.inv_small 388 363, t.inv_small 376 363, t.inv_pos 363]

/-- Lemma A.22 for the runs. -/
theorem Φ_run_le : (S.run W).Φ σ.d σ.ε₄ ≤ S.Φ σ.d σ.ε₄ + σ.drift / 2 := by
  refine (ex_Φ_update_le (S := S) (η' := σ.ε₃) (.pure ()) (fun _ => S.board.program W)
    (fun _ _ w => σ.table.map (S.board.runAll w W)) (by positivity) (fun _ => h.proper.board.program h.ready)
    (fun a _ b _ => h.proper.board.ex_hit_runAll_le h.ready a b) fun _ p q => ?_).trans
    (add_le_add le_rfl (t.le_half_drift ?_))
  · refine le_trans (Law.ex_mono _ fun w => σ.table.pr_mono fun H new => ?_) ((h.pr_newly_held t prepared p q).trans ?_)
    · exact ⟨new.1.1, fun held => new.2 ⟨held, new.1.2.1, fun p => h.light p q new.1.2.1⟩⟩
    · split_ifs; exacts [(t.inv_pos _).le, le_rfl]
  · rw [t.guess_eq, Setting.ε₃, t.n_mul_inv 376 375]
    linarith [t.card_mul_inv h.card 1800 1410, t.inv_small 1410 374, t.inv_small 375 374, t.inv_pos 374]

/-- **(P3).** If Eve wins from the start of a decoupling step, then she wins from a poised and prepared state. -/
theorem wins_run {base a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (done : ∀ S' : State σ, S'.Ready i k σ.ε₄ → Wins S' b (base + S'.loss a c ∅)) :
    Wins S (W.card * σ.Λ + b) (base + (σ.inv 7 + a * (σ.drift / 2)) + S.loss a c W) := by
  refine ((h.leads_run t prepared).wins (done _ (h.ready_run t prepared))).mono le_rfl ?_
  have potential := mul_le_mul_of_nonneg_left (h.Φ_run_le t prepared) ha
  have slack := mul_le_mul_of_nonneg_left (slackAfter_run_le (S := S) (W := W)) hc
  simp only [loss, Γ_run h.ready]
  linarith

end Poised
end State

end Garbling.Blind
