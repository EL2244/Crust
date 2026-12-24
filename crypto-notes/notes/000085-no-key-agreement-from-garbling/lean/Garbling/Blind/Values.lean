import Garbling.Blind.Runs
import Garbling.Blind.Truth
import Garbling.Blind.Leads

/-!
# Programming does not change any answer

When an evaluation is programmed, Eve requests its *value* (Definition A.15) and stores it. She cannot tell whether it
is valid. If it is not, the value is its table entry. If it is, the value is the output of its owner's programming run.
Either way it is the answer that the evaluation had before, so the configuration goes on tracking the real execution
(Lemma A.16(c)).
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {B : Board σ} {v : Party → View σ} {H H' : Table} {ω : Reality σ} {W : Finset GarbledPair}
  {q : Query} {r : Answer} {e : GarbledPair} {z : LabeledCircuit} {p : Party}

/-- The stored values, after those of `W` have been added. -/
def Reality.store (ω : Reality σ) (B : Board σ) (W : Finset GarbledPair) (e : GarbledPair) : Answer :=
  if e ∈ W then (Request.value e B.pub).answer σ.F ω.H else ω.stored e

/-- The true table after `W` has been programmed. -/
def Reality.truthAfter (ω : Reality σ) (B : Board σ) (W : Finset GarbledPair) : Table :=
  Reality.truth { ω with stored := ω.store B W } (B.prog ∪ W)

theorem Reality.truthAfter_of_mem (mem : e ∈ W) : ω.truthAfter B W (.eval e) = ω.store B W e :=
  ite_eq_left (Finset.mem_union_right _ mem)

/-! ## Eve's requests -/

/-- Eve requests the values of `W`, and adds them to those that she has stored. -/
def requestValues (B : Board σ) (W : Finset GarbledPair) (stored : GarbledPair → Answer) :
    QueryAlg Request Answer (GarbledPair → Answer) :=
  (requestAll W (.value · B.pub)).map fun f e => if e ∈ W then f e else stored e

/-- Eve answers a programmed evaluation from her store, and asks the oracle for a hash or a garbling. -/
def fetch (stored : GarbledPair → Answer) : Query → QueryAlg Request Answer Answer
  | .eval e => .ret (stored e)
  | q => .query (.ask q)

theorem yields_fetch (stored : GarbledPair → Answer) (plain : B.Plain q) (short : q.length ≤ σ.n) :
    Yields (fetch stored q) ω 1 (Reality.truth { ω with stored } B.prog q) := by
  cases q with
  | eval e => rw [Reality.truth, ite_eq_left (plain e rfl)]; exact yields_ret _
  | _ => exact yields_query (r := .ask _) ⟨by simp, short⟩

theorem reveal_eq_circuit {F : Format} {e' : GarbledPair} : (Request.reveal e e').answer F H = .circuit z ↔
    (first fun z => e ≠ e' ∧ e.ValidFor H z ∧ e'.ValidFor H z) = some z := by
  simp only [Request.answer, eveOracle]
  cases first fun z => e ≠ e' ∧ e.ValidFor H z ∧ e'.ValidFor H z <;> simp

/-- A party whose hashes and garblings are light has probably listed none of the entries that a view draws. -/
theorem State.pr_listed_le (S : State σ) {ε : ℝ} (light : ∀ q, q.IsPlain → S.weight p q ≤ ε) (w : View σ)
    (W : Finset GarbledPair) (H : Table) :
    ((S.law p).pr fun b => ∃ q ∈ S.board.draws w W H, q ∈ b.list) ≤ (S.board.draws w W H).card * ε :=
  Law.pr_exists_mem_le_card_mul _ _ fun q drawn =>
    have plain := Board.isPlain_of_draws drawn
    le_trans (Law.pr_mono _ fun _ listed =>
      ⟨mt (Board.plain_of_isPlain plain).public_iff.1 (Board.mem_draws.1 drawn).2.1, .inl listed⟩) (light q plain)

/-! ## The values are right -/

namespace Tracks

theorem yields_values (h : Tracks B v H ω) (ready : B.Programmable W) :
    Yields (requestValues B W ω.stored) ω (W.card * σ.Λ) (ω.store B W) :=
  (yields_requestAll (r := (.value · B.pub)) (fun e mem => ⟨(ready e mem).2.2, h.harmless⟩) fun _ => rfl).map
    (funext fun e => by simp only [Reality.store]; split_ifs <;> rfl)

theorem owns_of_valid (h : Tracks B v H ω) (owns : B.Owns (v p) z e) {e' : GarbledPair} (valid : e'.ValidFor ω.H z) :
    B.Owns (v p) z e' :=
  let ⟨secret, r, hr, _⟩ := owns; ⟨secret, r, hr, (h.listed p _ r hr).1 ▸ valid⟩

/-- The value of a valid evaluation is the output of its owner's run. -/
theorem value_of_owns (h : Tracks B v H ω) (proper : B.Proper) (mem : e ∈ W) (owns : B.Owns (v p) z e)
    (apart : ∀ q ∈ B.draws (v p) W H, q ∉ (v p.other).list) :
    ω.store B W e = (B.ownWorld (v p) H).answer σ.F (.eval e) := by
  have real : first (e.ValidFor ω.H) = some z := first_eq_some (h.valid_of_owns owns) fun _ => h.eq_of_owns proper owns
  have own : (B.ownWorld (v p) H).select e = some z :=
    first_eq_some (P := (B.Owns (v p) · e)) owns fun _ o => h.eq_of_owns proper owns (h.valid_of_owns o)
  simp only [Reality.store, ite_eq_left mem, Request.answer, World.answer, real, own, Option.elim]
  refine congrArg _ (QueryAlg.run_congr fun q asked => Entries.overlay_congr fun secret => ?_)
  have plain := σ.free.isPlain asked
  rw [h.list_overlay (mt (Board.plain_of_isPlain plain).public_iff.1 secret), Reality.truth_of_isPlain plain]
  exact fun other => by_contra fun unlisted => apart q (Board.mem_draws.2
    ⟨⟨e, Board.mem_jobs.2 ⟨mem, z, owns⟩, World.mem_hidden.2 ⟨e, z, rfl, own, asked⟩⟩, secret, unlisted⟩) other

section
variable (h : Tracks B v H ω) (proper : B.Proper) (ready : B.Programmable W) (unguessed : ∀ e ∈ W, ¬σ.IsGuess H e)
include h proper ready unguessed

/-- The value of an invalid evaluation is its table entry. So the truth changes only where a party makes a run. -/
theorem truthAfter_eq (ownerless : ∀ p, ∀ e ∈ B.jobs (v p) W, .eval e ≠ q) : ω.truthAfter B W q = ω.truth B.prog q := by
  cases q with
  | eval e =>
    by_cases mem : e ∈ W
    · have invalid : first (e.ValidFor ω.H) = none := first_eq_none.2 fun z valid =>
        let ⟨p, owns⟩ := h.exists_owner proper (ready e mem).1 (ready e mem).2.1 (unguessed e mem) valid
        ownerless p e (Board.mem_jobs.2 ⟨mem, z, owns⟩) rfl
      rw [Reality.truthAfter_of_mem mem]
      simp [Reality.store, Reality.truth, Request.answer, mem, invalid, (ready e mem).1]
    · simp [Reality.truthAfter, Reality.truth, Reality.store, mem]
  | _ => rfl

/-- Valid or not, the value is the answer that the evaluation had in the world of the board. -/
theorem store_eq_answer (mem : e ∈ W) : ω.store B W e = (B.world (ω.truth B.prog)).answer σ.F (.eval e) := by
  obtain ⟨new, secret, -⟩ := ready e mem
  have none := (proper.not_public new).1 secret
  have circuit : first (e.ValidFor (B.pub.overlay (ω.truth B.prog))) = first (e.ValidFor ω.H) := first_congr fun z =>
    (proper.validFor_iff none).trans (and_iff_right_of_imp fun valid =>
      let ⟨_, owns⟩ := h.exists_owner (z := z) proper new secret (unguessed e mem) valid; owns.1)
  have entry : ω.truth B.prog (.eval e) = ω.H (.eval e) := ite_eq_right new
  simp only [World.answer, Board.world_select, mem, ite_true, new, ite_false, none, Option.none_or, circuit,
    Board.world_table, Entries.overlay_of_notMem (ready.unpublished mem), Reality.store, Request.answer, entry,
    Board.world_run_congr (T' := ω.truth B.prog) (T := ω.H) fun _ => Reality.truth_of_isPlain]

/-- After the runs, all three kinds of entry in a list are true: the outputs, the old entries and the draws. -/
theorem listed_runAll (apart : ∀ q ∈ B.draws (v p) W H, q ∉ (v p.other).list)
    (alone : ∀ z, ∀ e ∈ W, B.Owns (v p.other) z e → .eval e ∉ (v p).list)
    (hr : (B.runAll (v p) W H).list.lookup q = some r) :
    ω.truthAfter B W q = r ∧ B.pub.overlay (ω.truthAfter B W) q = r := by
  have same := h.truthAfter_eq (q := q) proper ready unguessed
  rcases Board.lookup_runAll.1 hr with ⟨⟨e, job, rfl⟩, rfl⟩ | ⟨nojob, old | ⟨drawn, rfl⟩⟩
  · obtain ⟨mem, z, owns⟩ := Board.mem_jobs.1 job
    rw [Entries.overlay_of_notMem (ready.unpublished mem), and_self, Reality.truthAfter_of_mem mem]
    exact h.value_of_owns proper mem owns apart
  · have := same fun p' e job eq => by
      rcases p.eq_or_other p' with rfl | rfl
      · exact nojob e job eq
      · obtain ⟨mem, z, owns⟩ := Board.mem_jobs.1 job
        exact alone z e mem owns (eq ▸ Finmap.mem_of_lookup_eq_some old)
    rw [Entries.overlay_congr fun _ => this, this]
    exact h.listed p q r old
  · obtain ⟨-, secret, unlisted⟩ := Board.mem_draws.1 drawn
    have plain := Board.isPlain_of_draws drawn
    have real :=
      h.list_overlay (p := p) (mt (Board.plain_of_isPlain plain).public_iff.1 secret) (absurd · (apart q drawn))
    rw [Entries.overlay_of_notMem secret, and_self, same fun _ e _ => (plain e).symm, ← real,
      Entries.overlay_of_notMem unlisted]

end

/-- **Programming keeps track of the real execution,** unless an evaluation is guessed, or one party draws or owns what
the other has listed. -/
theorem program (h : Tracks B v H ω) (proper : B.Proper) (ready : B.Programmable W) (settled : (B.program W).Settled)
    (unguessed : ∀ e ∈ W, ¬σ.IsGuess H e) (apart : ∀ p, ∀ q ∈ B.draws (v p) W H, q ∉ (v p.other).list)
    (alone : ∀ p z, ∀ e ∈ W, B.Owns (v p) z e → .eval e ∉ (v p.other).list) :
    Tracks (B.program W) (fun p => B.runAll (v p) W H) H { ω with stored := ω.store B W } where
  alive := h.alive
  outcome := h.outcome
  agrees q asked := by
    refine (Board.world_program (T' := ω.truthAfter B W) (fun q out => ?_) (fun e mem => ?_) q).1.trans
      (h.agrees q asked)
    · exact h.truthAfter_eq proper ready unguessed fun _ e job => out e (Board.mem_jobs.1 job).1
    · rw [Entries.overlay_of_notMem (ready.unpublished mem), Reality.truthAfter_of_mem mem]
      exact h.store_eq_answer proper ready unguessed mem
  listed p _ _ := h.listed_runAll proper ready unguessed (apart p) (by simpa using alone p.other)
  fresh q secret unlisted := by
    refine Eq.trans ?_ (h.truthAfter_eq (q := q) proper ready unguessed fun p e job eq => ?_).symm
    · exact h.fresh q (mt ready.public_iff.2 secret) fun p mem => unlisted p (Board.mem_runAll.2 (.inr (.inl mem)))
    · exact unlisted p (Board.mem_runAll.2 (.inl ⟨e, job, eq⟩))
  published := h.published
  reserves p q deferred held := by
    -- Circuits do not evaluate, so no run makes a deferred query. This is the point of Remark A.27.
    rcases held.of_runAll ready with old | drawn | ⟨e, z, eq, no, -⟩
    · exact h.reserves p q deferred old
    · exact absurd deferred (proper.not_deferred (Board.isPlain_of_draws drawn))
    · exact ((settled q deferred).elim (fun plain => no (plain e eq)) held.1).elim
  foreseen q asked deferred secret := h.foreseen q asked deferred (mt ready.public_iff.2 secret)
  harmless := h.harmless
  collisionFree := h.collisionFree

/-- Listed entries may be drawn again. -/
theorem refresh_listed (h : Tracks B v H ω) {D : Finset Query} (same : ∀ q ∉ D, H' q = H q)
    (listed : ∀ q ∈ D, ∃ p, q ∈ (v p).list) : Tracks B v H' ω :=
  h.refresh same fun q mem => by
    obtain ⟨p, hp⟩ := listed q mem
    obtain ⟨r, hr⟩ := Finmap.mem_iff.1 hp
    exact ⟨.inr ⟨p, hp⟩, (h.listed p q r hr).2.trans (h.listed p q r hr).1.symm⟩

end Tracks

end Garbling.Blind
