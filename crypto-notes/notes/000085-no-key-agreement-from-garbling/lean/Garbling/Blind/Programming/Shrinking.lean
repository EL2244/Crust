import Garbling.Blind.Runs
import Garbling.Blind.Ties
import Garbling.Blind.Programming.Updates

/-!
# The continuation only shrinks (Corollary A.18, for a programming step)

Publishing fresh answers and making the programming runs only fix entries of the table that the continuation would have
drawn for itself. So the continuation after the step is part of the one before it, on the same table.

The paper deduces this from its comparison with the real execution. We compare the two continuations directly, so that
the result holds for each possible pair of views, and not only on average.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {α : Type} {B : Board σ} {v : Party → View σ} {W : Finset GarbledPair} {a b w : View σ}
  {T : Party → Table} {H G : Table} {q : Query} {e : GarbledPair}

/-- The entries that a procedure has read, together with fresh ones, form a random table. -/
theorem _root_.Garbling.Reads.ex_piecewise {f : Table → α} {read : Table → Finset Query} (h : Reads f read)
    (σ : Setting) (φ : Table → ℝ) :
    (σ.table.ex fun H => σ.table.ex fun H' => φ ((read H).piecewise H H')) = σ.table.ex φ :=
  h.ex_resample fun _ => φ

/-- The event (Guess) occurs for one of the garbled pairs of `W`. -/
def Setting.GuessIn (σ : Setting) (W : Finset GarbledPair) (H : Table) : Prop := ∃ e ∈ W, σ.IsGuess H e

theorem Setting.pr_guessIn_le (σ : Setting) (W : Finset GarbledPair) :
    σ.table.pr (σ.GuessIn W) ≤ W.card * (1 / (σ.x : ℝ) ^ 18) :=
  σ.table.pr_exists_mem_le_card_mul W fun e _ => pr_valid_le σ.x_pos e

namespace Board

/-! ## The programming runs -/

/-- The table `G` consists of what the runs of each party `p` draw from `T p`, and elsewhere of `H`. -/
def Merges (B : Board σ) (v : Party → View σ) (W : Finset GarbledPair) (T : Party → Table) (H G : Table) : Prop :=
  ∀ q, (∃ p, q ∈ B.draws (v p) W (T p) ∧ G q = T p q) ∨ (∀ p, q ∉ B.draws (v p) W (T p)) ∧ G q = H q

/-- The runs keep the plain entries of a list. -/
theorem Programmable.runAll_keeps (ready : B.Programmable W) {r : Answer} (plain : B.Plain q)
    (listed : w.list.lookup q = some r) : (B.runAll w W H).list.lookup q = some r :=
  lookup_runAll.2 (.inr ⟨fun e job eq => (ready e (mem_jobs.1 job).1).1 (plain e eq.symm), .inl listed⟩)

theorem Compatible.of_runAll (new : (B.program W).Compatible fun p => B.runAll (v p) W (T p))
    (ready : B.Programmable W) : B.Compatible v where
  alive := new.alive
  agree p p' q r r' plain h h' := new.agree p p' q r r' (fun e eq => Finset.mem_union_left _ (plain e eq))
    (ready.runAll_keeps plain h) (ready.runAll_keeps plain h')
  unique p p' z z' r r' e h h' := new.unique p p' z z' r r' e
    (ready.runAll_keeps (plain_of_isPlain (by simp)) h) (ready.runAll_keeps (plain_of_isPlain (by simp)) h')

/-- Unless it is guessed, an evaluation of `W` can run only a private circuit of one of the parties. -/
theorem Proper.select_eq_owned (proper : B.Proper) (ready : B.Programmable W) (old : B.Compatible v)
    (unguessed : ¬σ.GuessIn W G) (mem : e ∈ W) :
    (B.world ((lists v).overlay G)).select e = first fun z => ∃ p, B.Owns (v p) z e := by
  have none := (proper.not_public (ready e mem).1).1 (ready e mem).2.1
  have valid z : e.ValidFor (B.pub.overlay ((lists v).overlay G)) z ↔ ∃ p, B.Owns (v p) z e := by
    refine (proper.validFor_iff none).trans ⟨fun ⟨secret, valid⟩ => ?_, fun ⟨p, secret, r, hr, m⟩ =>
      ⟨secret, by rwa [GarbledPair.ValidFor, old.lists_overlay (plain_of_isPlain (by simp)) hr]⟩⟩
    by_cases listed : .garble z ∈ (lists v)
    · obtain ⟨p, hp⟩ := of_lookup_lists (Entries.lookup_eq_overlay listed G)
      exact ⟨p, secret, _, hp, valid⟩
    · rw [GarbledPair.ValidFor, Entries.overlay_of_notMem listed] at valid
      exact (unguessed ⟨e, mem, proper.large_of_valid secret valid, z, valid⟩).elim
  rw [world_select, ite_eq_right (ready e mem).1, none, Option.none_or, first_congr valid]

namespace Merges
variable (merged : B.Merges v W T H G) (ready : B.Programmable W)
include merged ready

/-- The new lists over `H` are the old lists over `G`, except for the outputs of the runs. -/
theorem lists_eq (new : (B.program W).Compatible fun p => B.runAll (v p) W (T p))
    (ownerless : ∀ p, ∀ e ∈ B.jobs (v p) W, .eval e ≠ q) :
    (lists fun p => B.runAll (v p) W (T p)).overlay H q = (lists v).overlay G q := by
  rcases merged q with ⟨p, mem, eq⟩ | ⟨out, eq⟩
  · have plain := isPlain_of_draws mem
    by_cases listed : q ∈ (lists v)
    · obtain ⟨p', hp'⟩ := of_lookup_lists (Entries.lookup_eq_overlay listed G)
      exact new.lists_overlay (p := p') (plain_of_isPlain plain) (ready.runAll_keeps (plain_of_isPlain plain) hp')
    · rw [Entries.overlay_of_notMem listed, eq]
      exact new.lists_overlay (p := p) (plain_of_isPlain plain) ((lookup_runAll_of_isPlain plain).2 (.inr ⟨mem, rfl⟩))
  · have unchanged p : (B.runAll (v p) W (T p)).list.lookup q = (v p).list.lookup q :=
      Option.ext fun r => lookup_runAll.trans (by have := ownerless p; have := out p; grind)
    simp only [Entries.overlay, lists, Entries.lookup_union, unchanged, eq]

/-- The answer that a newly programmed evaluation has in the lists is the one that the continuation would have computed
for it. -/
theorem programmed_eq (proper : B.Proper) (new : (B.program W).Compatible fun p => B.runAll (v p) W (T p))
    (unguessed : ¬σ.GuessIn W G) (mem : e ∈ W) :
    B.pub.overlay ((lists fun p => B.runAll (v p) W (T p)).overlay H) (.eval e) =
      (B.world ((lists v).overlay G)).answer σ.F (.eval e) := by
  have old := new.of_runAll ready
  have unpublished := ready.unpublished mem
  rw [Entries.overlay_of_notMem unpublished, World.answer, proper.select_eq_owned ready old unguessed mem]
  cases found : first fun z => ∃ p, B.Owns (v p) z e with
  | none =>
    -- Nobody has a circuit for the evaluation, so both answers are its table entry.
    refine (merged.lists_eq ready new fun p e' job eq => ?_).trans (Entries.overlay_of_notMem unpublished).symm
    obtain ⟨z, owns⟩ := (mem_jobs.1 job).2
    exact first_eq_none.1 found z ⟨p, Query.eval.inj eq ▸ owns⟩
  | some z =>
    -- The owner runs the same circuit as the continuation, and has listed every answer that it used.
    obtain ⟨p, owns⟩ := of_first_eq_some found
    have job := mem_jobs.2 ⟨mem, z, owns⟩
    have own : (B.ownWorld (v p) (T p)).select e = some z := first_eq_some (P := (B.Owns (v p) · e)) owns
      fun z' ⟨_, r', hr', m'⟩ => let ⟨_, r, hr, m⟩ := owns; old.unique p p z' z r' r e hr' hr m' m
    rw [new.lists_overlay (p := p) (by simp [mem]) (lookup_runAll.2 (.inl ⟨⟨e, job, rfl⟩, rfl⟩)), World.answer, own]
    refine congrArg Answer.word (QueryAlg.run_congr fun q asked => Entries.overlay_congr fun secret => ?_).symm
    have plain := σ.free.isPlain asked
    refine (merged.lists_eq ready new fun _ e _ => (plain e).symm).symm.trans
      (new.lists_overlay (p := p) (plain_of_isPlain plain) ((lookup_runAll_of_isPlain plain).2 ?_))
    by_cases listed : q ∈ (v p).list
    · exact .inl (Entries.lookup_eq_overlay listed _)
    · exact .inr ⟨mem_draws.2 ⟨⟨e, job, World.mem_hidden.2 ⟨e, z, rfl, own, asked⟩⟩, secret, listed⟩,
        (Entries.overlay_of_notMem listed).symm⟩

/-- So the continuation gets the same answers as before, and has fewer circuits to run. -/
theorem future_runAll (proper : B.Proper) (unguessed : ¬σ.GuessIn W G) :
    (B.program W).future (fun p => B.runAll (v p) W (T p)) H ⊆ B.future v G := by
  refine future_subset fun new => ⟨new.of_runAll ready, fun q mem => ?_⟩
  have world := world_program (B := B) (W := W)
    (fun q out => merged.lists_eq (q := q) ready new fun _ e job => out e (mem_jobs.1 job).1)
    fun e mem => merged.programmed_eq ready proper new unguessed mem
  obtain ⟨q', asked, mem⟩ := World.mem_touched.1 mem
  rw [QueryAlg.asked_congr (O := (B.world ((lists v).overlay G)).answer σ.F) fun q _ => (world q).1] at asked
  exact World.mem_touched.2 ⟨q', asked, Finset.insert_subset_insert _ (world q').2 mem⟩

end Merges

/-- **Corollary A.18 for (P3).** After independent programming runs, the continuation is hardly more likely to meet `X`
than it was. -/
theorem Proper.ex_hit_runAll_le (proper : B.Proper) (ready : B.Programmable W) (a b : View σ) (X : Query → Prop) :
    (σ.table.ex fun Ha => σ.table.ex fun Hb => (B.program W).hit (B.runAll a W Ha) (B.runAll b W Hb) X) ≤
      B.hit a b X + W.card * (1 / (σ.x : ℝ) ^ 18) := by
  refine le_trans ?_ ((Law.pr_or_le _ _ _).trans (add_le_add le_rfl (σ.pr_guessIn_le W)))
  -- Run the old continuation on the table made of Alice's draws, then Bob's, and then fresh entries.
  refine le_trans (Law.ex_mono _ fun Ha => ?_) ((B.reads_runAll a W).ex_piecewise σ _).le
  refine le_trans (Law.ex_mono _ fun Hb => ?_) ((B.reads_runAll b W).ex_piecewise σ _).le
  refine Law.pr_mono _ fun H ⟨q, mem, hq⟩ => or_iff_not_imp_right.2 fun unguessed => ⟨q, ?_, hq⟩
  refine Merges.future_runAll (T := Party.alice.pair Ha Hb) (H := H) (fun q => ?_) ready proper unguessed ?_
  · by_cases ha : q ∈ B.draws a W Ha
    · exact .inl ⟨.alice, ha, ite_eq_left ha⟩
    by_cases hb : q ∈ B.draws b W Hb
    · exact .inl ⟨.bob, hb, (ite_eq_right ha).trans (ite_eq_left hb)⟩
    · exact .inr ⟨fun p => by cases p <;> assumption, (ite_eq_right ha).trans (ite_eq_right hb)⟩
  · have pair : Party.alice.pair (B.runAll a W Ha) (B.runAll b W Hb) =
        fun p => B.runAll (Party.alice.pair a b p) W (Party.alice.pair Ha Hb p) := funext fun p => by cases p <;> rfl
    rwa [pair] at mem

/-! ## Publishing fresh answers -/

/-- Publishing entries of `G` that neither party has listed does not change the continuation, unless it breaks a tie
between two circuits. -/
theorem Proper.future_publish_fresh (proper : B.Proper) {D : Finset Query} (unlisted : ∀ q ∈ D, q ∉ (lists v))
    (untied : B.Compatible v → B.Untied ((lists v).overlay (D.piecewise G H))) :
    (B.publish (.of G D)).future v H ⊆ B.future v (D.piecewise G H) := by
  refine future_subset fun new => ?_
  have old : B.Compatible v := ⟨new.alive, new.agree, new.unique⟩
  have world : (B.publish (.of G D)).world ((lists v).overlay H) =
      (B.publish (.of G D)).world ((lists v).overlay (D.piecewise G H)) :=
    congrArg (worldKnowing _ · _) (funext fun q => Entries.overlay_congr fun out => Entries.overlay_congr fun _ =>
      (ite_eq_right fun mem => out (by simp [mem])).symm)
  refine ⟨old, world ▸ (World.touched_congr (A := B.rest v)
    (proper.agreesAt_of_misses (fun q r hr _ ne => (ne ?_).elim) (untied old))).subset⟩
  obtain ⟨mem, rfl⟩ := Entries.lookup_of_eq_some.1 hr
  rw [Entries.overlay_of_notMem (unlisted q mem)]; exact (ite_eq_left mem).symm

/-- **Corollary A.18 for (P2).** Fresh answers are published, and the views that have listed one of the queries are
aborted. The continuation is then hardly more likely to meet `X` than it was. -/
theorem Proper.ex_hit_publish_le (proper : B.Proper) (ha : B.Allows a) (hb : B.Allows b) {f : Table → α}
    {read : Table → Finset Query} (reads : Reads f read) (X : Query → Prop) :
    (σ.table.ex fun H => (B.publish (.of H (read H))).hit (a.abortIf fun w => ∃ q ∈ read H, q ∈ w.list)
      (b.abortIf fun w => ∃ q ∈ read H, q ∈ w.list) X) ≤
        B.hit a b X + (σ.table.pr (¬CollisionFree σ.x ·) + 2 * σ.n * (1 / (σ.x : ℝ) ^ 18)) := by
  set v := Party.alice.pair a b
  have tie : (σ.table.pr fun H => B.Compatible v ∧ ¬B.Untied ((lists v).overlay H)) ≤
      σ.table.pr (¬CollisionFree σ.x ·) + 2 * σ.n * (1 / (σ.x : ℝ) ^ 18) := by
    by_cases h : B.Compatible v
    · exact (Law.pr_mono _ fun _ => And.right).trans (h.pr_tie_le proper fun p => by cases p <;> assumption)
    · exact (Law.pr_eq_zero _ fun _ c => h c.1).le.trans (add_nonneg (Law.pr_nonneg _ _) (by positivity))
  refine le_trans ?_ ((Law.pr_or_le _ _ _).trans (add_le_add le_rfl tie))
  refine le_trans (Law.ex_mono _ fun G => ?_) (reads.ex_piecewise σ _).le
  by_cases spoilt : (∃ q ∈ read G, q ∈ a.list) ∨ ∃ q ∈ read G, q ∈ b.list
  · refine (hit_dead ?_).le.trans (Law.pr_nonneg _ _)
    rcases spoilt with h | h <;> simp only [View.abortIf, ite_eq_left h, View.abort, false_and, and_false, not_false_iff]
  rw [View.abortIf, View.abortIf, ite_eq_right (not_or.1 spoilt).1, ite_eq_right (not_or.1 spoilt).2]
  have unlisted q (mem : q ∈ read G) : q ∉ (lists v) := fun listed =>
    spoilt ((Finmap.mem_union.1 listed).imp (⟨q, mem, ·⟩) (⟨q, mem, ·⟩))
  exact Law.pr_mono _ fun H ⟨q, mem, hq⟩ => or_iff_not_imp_right.2 fun untied =>
    ⟨q, proper.future_publish_fresh unlisted (fun old => by_contra fun tie => untied ⟨old, tie⟩) mem, hq⟩

end Board

end Garbling.Blind
