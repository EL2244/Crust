import Garbling.Blind.Programming.Poised
import Garbling.Blind.Programming.Shrinking
import Garbling.Blind.Values
import Shared.Cryptography.Ideal.Simulation

/-!
# Publishing fresh answers

After a decoupling step nobody is likely to hold any given hash or garbling. So Eve may ask a good many of her own
choice and publish the answers. They are fresh and say nothing about the views, which stay independent. The few views
that have listed one of the queries are aborted. `Preparing` says which queries she chooses.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {α : Type} {S : State σ} {B : Board σ} {W : Finset GarbledPair} {w : View σ} {P : Entries}
  {D : Finset Query} {H : Table} {i k : ℕ} {p : Party} {q : Query}

/-- Make the queries of an algorithm as requests. -/
def requesting (A : QueryAlg Query Answer α) : QueryAlg Request Answer α := A.subst fun q => .query (.ask q)

theorem yields_requesting {ω : Reality σ} (A : QueryAlg Query Answer α)
    (plain : ∀ q ∈ A.asked ω.H, q.IsPlain ∧ q.length ≤ σ.n) :
    Yields (requesting A) ω (A.asked ω.H).length (A.run ω.H) := by
  induction A with
  | ret a => exact yields_ret a
  | ask q k ih =>
    exact ((yields_query (r := .ask q) (plain q (by simp))).bind (f := fun r => requesting (k r))
      (ih (ω.H q) fun q' mem => plain q' (by simp [mem]))).mono (Nat.add_comm _ _).le

namespace Board

theorem owns_publish_eq (apart : ¬∃ q ∈ P, q ∈ w.list) : (B.publish P).Owns w = B.Owns w :=
  funext fun _ => funext fun _ =>
    propext (owns_publish.trans (and_iff_left_of_imp fun owns mem => apart ⟨_, mem, owns.mem⟩))

/-- To the runs of a view that has listed none of them, published entries are just part of the table. -/
theorem draws_publish (apart : ¬∃ q ∈ P, q ∈ w.list) (mem : q ∈ (B.publish P).draws w W H) :
    q ∉ P ∧ q ∈ B.draws w W (P.overlay H) := by
  have table : P.overlay (w.list.overlay H) = w.list.overlay (P.overlay H) := funext fun q => by
    by_cases mem : q ∈ P
    · have out : q ∉ w.list := fun listed => apart ⟨q, mem, listed⟩
      exact (Entries.overlay_congr (absurd mem)).trans (Entries.overlay_of_notMem out).symm
    · rw [Entries.overlay_of_notMem mem]
      exact Entries.overlay_congr fun _ => (Entries.overlay_of_notMem mem).symm
  have world : (B.publish P).ownWorld w H = B.ownWorld w (P.overlay H) := by
    simp only [ownWorld, owns_publish_eq apart, publish_pub, Entries.overlay_union, table]
  simp only [mem_draws, mem_jobs, world, owns_publish_eq apart, publish_pub, Finmap.mem_union, not_or] at mem ⊢
  exact ⟨mem.2.1.2, mem.1, mem.2.1.1, mem.2.2⟩

/-- Fresh answers do not make an evaluation of `W` public, unless it was a guess. -/
theorem Programmable.publish_fresh (ready : B.Programmable W) (proper : B.Proper) (plain : ∀ q ∈ D, q.IsPlain)
    (unguessed : ¬σ.GuessIn W H) : (B.publish (.of H D)).Programmable W := by
  refine fun e mem => ⟨(ready e mem).1, fun pub => ?_, (ready e mem).2.2⟩
  have after : (B.publish (.of H D)).Proper :=
    proper.publish fun q mem => plain_of_isPlain (plain q (Entries.mem_of.1 mem))
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 fun none => (after.not_public (ready e mem).1).2 none pub
  obtain ⟨r, hr, m⟩ := after.circuit_some e z hz
  rcases Finmap.mem_lookup_union'.1 hr with old | ⟨secret, new⟩
  · exact proper.circuit_none e z r ((proper.not_public (ready e mem).1).1 (ready e mem).2.1) old m
  · obtain ⟨-, rfl⟩ := Entries.lookup_of_eq_some.1 new
    exact unguessed ⟨e, mem, proper.large_of_valid secret m, z, m⟩

end Board

namespace State

/-- The state after `P` is published and the views that have listed one of its queries are aborted. -/
def posted (S : State σ) (P : Entries) : State σ :=
  ⟨S.board.publish P, fun p => (S.law p).map (View.abortIf fun w => ∃ q ∈ P, q ∈ w.list)⟩

/-! ## Eve can publish fresh answers -/

/-- The parties are unlikely to have listed one of a few light queries. -/
theorem pr_lists_le {ε : ℝ} (light : ∀ p, ∀ q ∈ D, S.weight p q ≤ ε) (secret : ∀ q ∈ D, ¬S.board.Public q) :
    (S.views.pr fun v => ∃ p, ∃ q ∈ D, q ∈ (v p).list) ≤ 2 * (D.card * ε) := by
  refine (S.views.pr_exists_le _).trans (sum_both_le fun p => Law.pr_exists_mem_le_card_mul _ _ fun q mem => ?_)
  rw [views, Law.pr_pi_apply S.law p (q ∈ ·.list)]
  exact le_trans (Law.pr_mono _ fun _ listed => ⟨secret q mem, .inl listed⟩) (light p q mem)

/-- Eve may publish the answers to up to `N` hashes and garblings, chosen adaptively by `A`, if each has weight at most
`ε`. -/
theorem Proper.leads_posted (proper : S.Proper) (A : QueryAlg Query Answer Entries) {N : ℕ} {ε : ℝ}
    (run : ∀ H, A.run H = .of H (A.asked H).toFinset) (few : ∀ H, (A.asked H).length ≤ N)
    (plain : ∀ H, ∀ q ∈ A.asked H, q.IsPlain ∧ q.length ≤ σ.n ∧ q ∉ S.board.pub)
    (light : ∀ p q, q.IsPlain → S.weight p q ≤ ε) :
    Leads S (σ.table.map fun H => S.posted (A.run H)) N (2 * (N * ε)) := by
  have secret H q (mem : q ∈ (A.asked H).toFinset) : ¬S.board.Public q :=
    have h := plain H q (List.mem_toFinset.1 mem); mt (Board.plain_of_isPlain h.1).public_iff.1 h.2.2
  let s : Step S Unit N :=
    { coins := .pure ()
      next := fun _ v H => (S.posted (A.run H), fun p => (v p).abortIf fun w => ∃ q ∈ A.run H, q ∈ w.list)
      drawn := fun _ _ H => (A.asked H).toFinset
      reads := fun _ _ H H' same => by simp only [(reads_run A H H' same).1, (reads_run A H H' same).2, and_self]
      eve := fun _ _ stored => (requesting A).map fun P => (S.posted P, stored)
      bad := fun _ v H => ∃ p, ∃ q ∈ (A.asked H).toFinset, q ∈ (v p).list
      unlucky := fun _ _ _ => False
      sound := fun _ _ v _ H _ ω tracks good _ => by
        -- Nobody has listed the queries, so Eve gets from the real table the answers that the step draws.
        have fresh q mem := tracks.fresh q (secret H q mem) fun p listed => good ⟨p, q, mem, listed⟩
        have real q (mem : q ∈ A.asked H) : ω.H q = H q :=
          ((fresh q (List.mem_toFinset.2 mem)).trans (Reality.truth_of_isPlain (plain H q mem).1)).symm
        refine ⟨ω.stored, ((yields_requesting A fun q mem => (plain _ q mem).imp_right And.left).mono (few _)).map
          (by rw [QueryAlg.run_congr real]), fun H' same => ?_⟩
        have kept p : (v p).abortIf (fun w => ∃ q ∈ A.run H, q ∈ w.list) = v p :=
          ite_eq_right fun spoilt => good ⟨p, by simpa only [run, Entries.mem_of] using spoilt⟩
        simp only [kept]; rw [run]
        exact tracks.publish_true proper.board (fun q mem => ⟨(secret H q mem <| .inl ·), fresh q mem⟩) same }
  refine (s.leads (δ₁ := 0) (δ₂ := 2 * (N * ε)) (.of_eq (Law.ext' fun φ => ?_) le_rfl) ?_ le_rfl (by simp [s])).mono
    le_rfl (by simp)
  · simp only [s, Law.ex_bind, Law.ex_pure, Law.ex_map, State.views, posted, Law.pi_map]
    exact Law.ex_comm _ _ _
  · have nonneg : 0 ≤ ε := (S.weight_nonneg .alice _).trans (light _ (.hash []) (by simp))
    refine (Law.ex_comm S.views σ.table _).le.trans (Law.ex_le_const _ fun H => ?_)
    refine (pr_lists_le (fun p q mem => light p q (plain H q (List.mem_toFinset.1 mem)).1) (secret H)).trans ?_
    grw [List.toFinset_card_le, few H]

/-! ## Publishing does no harm -/

theorem weight_posted_le : (S.posted P).weight p q ≤ S.weight p q :=
  (S.law p).pr_mono fun _ held => (Board.holds_abortIf.1 held).2.of_publish

theorem Γ_posted_le : (S.posted P).Γ ≤ S.Γ := by
  simp only [Γ, views, posted, Law.pi_map, Law.pr_map, View.mem_reserved_abortIf]
  exact Law.pr_mono _ fun _ ⟨q, secret, all⟩ => ⟨q, (secret <| ·.publish P), fun p => (all p).2⟩

theorem slackAfter_posted_le : (S.posted P).slackAfter W ≤ S.slackAfter W :=
  Finset.sum_le_sum fun p _ => (S.law p).ex_mono fun w => Nat.cast_le.2 <| by
    unfold View.abortIf; split_ifs with spoilt
    · simp [Board.slackAfter_abort]
    · simp only [posted, Board.slackAfter, Board.mem_jobs, Board.owns_publish_eq spoilt, Board.publish_prog, le_rfl]

/-- The chance of drawing a query is at most what it was, given the published entries. -/
theorem drawChance_posted_le : (S.posted P).drawChance W p q ≤
    σ.table.ex fun H => S.views.pr fun v => q ∉ P ∧ q ∈ S.board.draws (v p) W (P.overlay H) := by
  refine (Law.ex_comm _ _ _).le.trans (Law.ex_mono _ fun H => ?_)
  refine le_trans ((S.law p).pr_mono fun w mem => ?_)
    (Law.pr_pi_apply S.law p fun w => q ∉ P ∧ q ∈ S.board.draws w W (P.overlay H)).ge
  unfold View.abortIf at mem; split_ifs at mem with spoilt
  · simp [(Board.runAll_eq_self fun _ _ _ => Board.not_owns_abort).2] at mem
  · exact Board.draws_publish spoilt mem

/-- The state stays poised. -/
theorem Poised.posted (h : S.Poised W i k) (plain : ∀ q ∈ D, q.IsPlain) (unguessed : ¬σ.GuessIn W H) :
    (S.posted (.of H D)).Poised W i k where
  proper := ⟨h.proper.board.publish fun q mem => Board.plain_of_isPlain (plain q (Entries.mem_of.1 mem)), fun p _ mem =>
    let ⟨w, hw, eq⟩ := Law.mem_support_map.1 mem; eq ▸ ((h.proper.views p w hw).publish _).abortIf _⟩
  round := h.round
  prog := h.prog
  card := h.card
  ready := h.ready.publish_fresh h.proper.board plain unguessed
  settled := h.settled.publish (.of H D)
  once p _ mem twice := by
    obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 mem
    unfold View.abortIf at twice; split_ifs at twice
    exacts [by simp [Board.RunsTwice] at twice, h.once p w hw twice.of_publish]
  plain p q hq := weight_posted_le.trans (h.plain p q hq)
  rest p e out free := weight_posted_le.trans (h.rest p e out free)
  light p q free := weight_posted_le.trans (h.light p q free)
  listed p e mem := by
    refine le_trans ((S.law p).pr_mono fun w listed => ?_) (h.listed p e mem)
    unfold View.abortIf at listed; split_ifs at listed
    exacts [by simp [View.abort] at listed, listed]

/-- Lemma A.22 for the publication of fresh answers. -/
theorem Poised.ex_Φ_posted_le (h : S.Poised W i k) (t : σ.Tuned) {f : Table → α} {read : Table → Finset Query}
    (reads : Reads f read) (plain : ∀ H, ∀ q ∈ read H, q.IsPlain) :
    (σ.table.ex fun H => (S.posted (.of H (read H))).Φ σ.d σ.ε₄) ≤ S.Φ σ.d σ.ε₄ + σ.drift / 2 := by
  simp only [State.posted, Entries.mem_of]
  refine (ex_Φ_update_le (S := S) (η := σ.table.pr (¬CollisionFree σ.x ·) + 2 * σ.n * (1 / (σ.x : ℝ) ^ 18)) (η' := 0)
    σ.table (fun H => S.board.publish (.of H (read H)))
    (fun H _ w => .pure (w.abortIf fun w => ∃ q ∈ read H, q ∈ w.list))
    (add_nonneg (Law.pr_nonneg _ _) (by positivity))
    (fun H => h.proper.board.publish fun q mem => Board.plain_of_isPlain (plain H q (Entries.mem_of.1 mem)))
    (fun a ha b hb => h.proper.board.ex_hit_publish_le (h.proper.views _ a ha) (h.proper.views _ b hb) reads)
    fun H p q => Law.ex_le_const _ fun w => ?_).trans (add_le_add le_rfl (t.le_half_drift ?_))
  · rw [Law.pr_pure, ite_eq_right]
    exact fun new => new.2 ⟨(Board.holds_abortIf.1 new.1.1).2.of_publish, new.1.2.1, fun p => h.light p q new.1.2.1⟩
  · rw [t.guess_eq, mul_assoc, t.n_mul_inv 1800 1799]
    linarith [t.collision, t.inv_small 900 374, t.inv_small 1799 374, t.inv_pos 374]

end State

end Garbling.Blind
