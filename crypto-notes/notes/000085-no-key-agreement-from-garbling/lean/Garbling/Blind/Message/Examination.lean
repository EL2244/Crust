import Garbling.Blind.Message.Announcement
import Garbling.Blind.Values

/-!
# Examining a query (M2)

A party publishes its answer to a query, after programming the query if it is an evaluation. If this would take a second
run of one of its circuits, it publishes the circuit instead. This is the rule of one output or the whole circuit, as in
the attack on the rejecting oracle.

Eve follows an examination in two stages. She finds out with `Reveal` whether a circuit is to be published, and then
obtains the answer that is published.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {B : Board σ} {w : View σ} {H : Table} {q : Query} {e : GarbledPair}

namespace Board

/-- The evaluation that has to be programmed before `q` can be published, if there is one. -/
def pending (B : Board σ) : Query → Finset GarbledPair
  | .eval e => if e ∈ B.prog then ∅ else {e}
  | _ => ∅

/-- The board after `q` has been programmed, if necessary, and published with the answer `r`. -/
def post (B : Board σ) (q : Query) (r : Answer) : Board σ := (B.program (B.pending q)).publish (.of (fun _ => r) {q})

/-- The party programs the query if necessary, and publishes its answer. -/
def answering (B : Board σ) (q : Query) : Act σ := fun w H =>
  (B.post q ((B.runAll w (B.pending q) H).list.overlay H q), B.runAll w (B.pending q) H)

/-- The query `q'` that is published when `q` is examined. It is the garbling of a circuit that would run for a second
time, if there is one, and otherwise `q` itself. -/
def target (B : Board σ) (q : Query) (w : View σ) : Query :=
  (first fun z => ∃ e ∈ B.pending q, ∃ e' ∈ B.prog, B.Owns w z e ∧ B.Owns w z e').elim q .garble

/-- The examination of `q`, as an announcement. -/
def examine (B : Board σ) (q : Query) : Act σ := fun w => B.answering (B.target q w) w

/-! ## An examination follows the rules -/

theorem mem_pending : e ∈ B.pending q ↔ q = .eval e ∧ e ∉ B.prog := by
  cases q <;> simp only [pending] <;> grind

theorem card_pending_le : (B.pending q).card ≤ 1 :=
  Finset.card_le_one.2 fun _ h _ h' => Query.eval.inj ((mem_pending.1 h).1.symm.trans (mem_pending.1 h').1)

theorem Plain.pending_eq (h : B.Plain q) : B.pending q = ∅ := by
  ext e; simpa [mem_pending] using h e

theorem plain_pending : (B.program (B.pending q)).Plain q := fun e eq => by simp [mem_pending, eq, _root_.em]

theorem programmable_pending (secret : ¬B.Public q) (short : q.length ≤ σ.n) : B.Programmable (B.pending q) := by
  intro e mem
  obtain ⟨rfl, prog⟩ := mem_pending.1 mem
  exact ⟨prog, secret, short⟩

theorem target_cases (B : Board σ) (q : Query) (w : View σ) :
    B.target q w = q ∧ ¬B.RunsTwice w (B.pending q) ∨ ∃ z e, B.target q w = .garble z ∧ B.Owns w z e := by
  unfold target
  cases found : first fun z => ∃ e ∈ B.pending q, ∃ e' ∈ B.prog, B.Owns w z e ∧ B.Owns w z e' with
  | some z => obtain ⟨e, -, -, -, owns, -⟩ := of_first_eq_some found; exact .inr ⟨z, e, rfl, owns⟩
  | none =>
    refine .inl ⟨rfl, fun ⟨z, e, he, e', he', ne, owns⟩ => first_eq_none.1 found z ⟨e, he, e', ?_, owns⟩⟩
    exact (Finset.mem_union.1 he').resolve_left fun he' => ne (Finset.card_le_one.1 card_pending_le e he e' he')

/-- The query `q'` can be published without a second run of any circuit. -/
theorem target_spec (allowed : B.Allows w) (secret : ¬B.Public q) (short : q.length ≤ σ.n) :
    ¬B.Public (B.target q w) ∧ (B.target q w).length ≤ σ.n ∧ ¬B.RunsTwice w (B.pending (B.target q w)) := by
  rcases B.target_cases q w with ⟨eq, once⟩ | ⟨z, e, eq, owns⟩ <;> rw [eq]
  · exact ⟨secret, short, once⟩
  · exact ⟨owns.holds_garble.1, allowed.length_le owns.mem, by simp [RunsTwice, pending]⟩

theorem pending_target_subset : B.pending (B.target q w) ⊆ B.pending q := by
  rcases B.target_cases q w with ⟨eq, -⟩ | ⟨z, e, eq, -⟩ <;> rw [eq]
  exact Finset.empty_subset _

theorem Plain.target_eq (h : B.Plain q) : B.target q w = q := by
  rw [target, first_eq_none.2 (by simp [h.pending_eq])]; rfl

theorem Proper.lawful_examine (h : B.Proper) (settled : B.Settled) (secret : ¬B.Public q) (short : q.length ≤ σ.n) :
    (B.examine q).Lawful B := by
  intro w allowed H table
  obtain ⟨secret, short, once⟩ := target_spec allowed secret short
  have ready := programmable_pending secret short
  refine ⟨⟨(h.program ready).publish (by simpa using plain_pending), (settled.program ready).publish _, rfl,
    fun _ pub => (ready.public_iff.2 pub).publish _,
    fun _ allowed => allowed.mono (fun _ mem => Finmap.mem_union.2 (.inl mem)) Finset.subset_union_left subset_rfl,
    fun _ _ held => held.of_publish.of_program ready⟩, (allowed.runAll h once ready table).publish _, rfl⟩

theorem reads_answering (B : Board σ) (q : Query) (w : View σ) :
    Reads (B.answering q w) fun H => insert q (B.draws w (B.pending q) H) := fun H H' same => by
  obtain ⟨view, draws⟩ := B.reads_runAll w (B.pending q) H H' fun q mem => same q (Finset.mem_insert_of_mem mem)
  simp only [answering, view, draws, Entries.overlay_congr fun _ => same q (Finset.mem_insert_self _ _), and_self]

/-! ## An examination makes progress -/

/-- The number of entries of the view's list that have been published. -/
def exposed (B : Board σ) (w : View σ) : ℕ := (w.list.keys ∩ B.pub.keys).card

/-- If the party holds the examined query, then one more entry of its list is published. This bounds the number of
examinations (Lemma A.12). -/
theorem exposed_examine (allowed : B.Allows w) :
    B.exposed w + (if B.Holds w q ∧ q ∉ B.deferred then 1 else 0) ≤
      (B.examine q w H).1.exposed (B.examine q w H).2 := by
  have more : w.list.keys ∩ B.pub.keys ⊆ (B.examine q w H).2.list.keys ∩ (B.examine q w H).1.pub.keys :=
    Finset.inter_subset_inter (fun _ mem => mem_runAll.2 (.inr (.inl mem))) fun _ mem => Finmap.mem_union.2 (.inl mem)
  split_ifs with held
  swap; exact Finset.card_le_card more
  have new : B.target q w ∈ (B.runAll w (B.pending (B.target q w)) H).list ∧ B.target q w ∉ B.pub := by
    rcases B.target_cases q w with ⟨eq, -⟩ | ⟨z, e, eq, owns⟩ <;> rw [eq, mem_runAll]
    · refine ⟨?_, (held.1.1 <| .inl ·)⟩
      rcases held.1.2 with listed | ⟨e, z, rfl, prog, owns⟩ | res
      · exact .inr (.inl listed)
      · exact .inl ⟨e, mem_jobs.2 ⟨mem_pending.2 ⟨rfl, prog⟩, z, owns⟩, rfl⟩
      · exact absurd (allowed.reserved_subset res) held.2
    · exact ⟨.inr (.inl owns.mem), owns.1⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset more).2 ⟨B.target q w,
    Finset.mem_inter.2 ⟨new.1, Finmap.mem_union.2 (.inr (by simp))⟩, by simp [new.2]⟩)

/-! ## Eve can follow -/

/-- Eve finds `q'` by trying `Reveal` with every programmed evaluation. -/
def findTarget (B : Board σ) (q : Query) : QueryAlg Request Answer Query :=
  (requestAll (B.pending q ×ˢ B.prog) fun x => .reveal x.1 x.2).map fun f =>
    (first fun z => ∃ x, f x = .circuit z).elim q .garble

/-- Eve requests the value of the query if it is new, and takes its answer from her store or from the oracle. -/
def findAnswer (B : Board σ) (q : Query) (stored : GarbledPair → Answer) :
    QueryAlg Request Answer (Board σ × (GarbledPair → Answer)) :=
  (requestValues B (B.pending q) stored).bind fun stored => (fetch stored q).map fun r => (B.post q r, stored)

end Board

variable {v : Party → View σ} {ω : Reality σ} {p : Party}

/-- `Reveal` returns a circuit exactly when the examining party would have to run it twice. So Eve finds the right
`q'`. -/
theorem Tracks.yields_target (h : Tracks B v H ω) (proper : B.Proper) (secret : ¬B.Public q) (short : q.length ≤ σ.n)
    (alone : ¬B.Holds (v p.other) q) (unguessed : ∀ e ∈ B.pending q, ¬σ.IsGuess H e) :
    Yields (B.findTarget q) ω B.prog.card (B.target q (v p)) := by
  refine ((yields_requestAll (r := fun x : GarbledPair × GarbledPair => .reveal x.1 x.2) (c := 1) (fun x mem => ?_)
    fun _ => rfl).map (congrArg (Option.elim · q .garble) (first_congr fun z => ⟨?_, ?_⟩))).mono ?_
  · obtain ⟨pending, prog⟩ := Finset.mem_product.1 mem
    exact ⟨(Board.mem_pending.1 pending).1 ▸ short, proper.prog_short _ prog⟩
  · -- A revealed circuit has an owner, and this is not the other party.
    rintro ⟨⟨e, e'⟩, eq⟩
    dsimp only at eq
    split_ifs at eq with mem
    obtain ⟨pending, prog⟩ := Finset.mem_product.1 mem
    obtain ⟨-, valid, valid'⟩ := of_first_eq_some (reveal_eq_circuit.1 eq)
    obtain ⟨rfl, new⟩ := Board.mem_pending.1 pending
    obtain ⟨p', owns⟩ := h.exists_owner proper new secret (unguessed _ pending) valid
    obtain rfl := (p.eq_or_other p').resolve_right fun eq => alone (eq ▸ owns.holds_eval secret new)
    exact ⟨e, pending, e', prog, owns, h.owns_of_valid owns valid'⟩
  · -- A circuit that would run twice has two valid inputs, which reveal it.
    rintro ⟨e, pending, e', prog, owns, owns'⟩
    refine ⟨(e, e'), (ite_eq_left (Finset.mem_product.2 ⟨pending, prog⟩)).trans (reveal_eq_circuit.2 (first_eq_some
      ⟨fun eq : e = e' => (Board.mem_pending.1 pending).2 (eq ▸ prog), h.valid_of_owns owns, h.valid_of_owns owns'⟩
      fun _ valid => h.eq_of_owns proper owns valid.2.1))⟩
  · simpa using Nat.mul_le_mul_right B.prog.card Board.card_pending_le

/-- Eve obtains the answer that the party publishes, and the new configuration tracks the real execution. -/
theorem Tracks.answering (h : Tracks B v H ω) (proper : B.Proper) (settled : B.Settled) (secret : ¬B.Public q)
    (short : q.length ≤ σ.n) (alone : B.Holds (v p.other) q → q.IsPlain ∧ q ∈ (v p).list)
    (unguessed : ∀ e ∈ B.pending q, ¬σ.IsGuess H e)
    (apart : ∀ q' ∈ B.draws (v p) (B.pending q) H, q' ∉ (v p.other).list) :
    ∃ stored, Yields (B.findAnswer q ω.stored) ω (σ.Λ + 1) ((B.answering q (v p) H).1, stored) ∧
      ∀ H', (∀ q' ∉ insert q (B.draws (v p) (B.pending q) H), H' q' = H q') →
        Tracks (B.answering q (v p) H).1 (p.pair (B.answering q (v p) H).2 (v p.other)) H' { ω with stored } := by
  have ready := Board.programmable_pending secret short
  -- The other party has no circuit for the query, so only `p` makes a programming run.
  have unheld e (mem : e ∈ B.pending q) : ¬B.Holds (v p.other) (.eval e) := by
    obtain ⟨rfl, -⟩ := Board.mem_pending.1 mem
    simpa using alone
  have jobless e (mem : e ∈ B.pending q) z : ¬B.Owns (v p.other) z e :=
    fun owns => unheld e mem (owns.holds_eval (ready e mem).2.1 (ready e mem).1)
  have idle := Board.runAll_eq_self (H := H) jobless
  have views : (fun p' => B.runAll (v p') (B.pending q) H) = p.pair (B.runAll (v p) (B.pending q) H) (v p.other) :=
    funext fun p' => by rcases p.eq_or_other p' with rfl | rfl <;> simp [idle.1]
  have run := views ▸ h.program proper ready (settled.program ready) unguessed
    (fun p' => by rcases p.eq_or_other p' with rfl | rfl; exacts [apart, by simp [idle.2]])
    fun p' z e mem owns listed => by
      rcases p.eq_or_other p' with rfl | rfl
      exacts [unheld e mem ⟨(ready e mem).2.1, .inl listed⟩, jobless e mem z owns]
  -- After the run its answer is the true one, which is what Eve fetches.
  have real := run.list_overlay (p := p) (q := q) (mt ready.public_iff.1 secret) (by
    simp only [Party.pair_self, Party.pair_other]
    exact fun listed => Board.mem_runAll.2 (.inr (.inl (alone ⟨secret, .inl listed⟩).2)))
  rw [Party.pair_self] at real
  refine ⟨ω.store B (B.pending q), Yields.bind ((h.yields_values ready).mono ?_)
    ((yields_fetch (ω.store B (B.pending q)) (Board.plain_pending (B := B)) short).map ?_), fun H' same => ?_⟩
  · simpa using Nat.mul_le_mul_right σ.Λ Board.card_pending_le
  · simp only [Board.answering, real]
  · refine (run.refresh_listed (H' := (B.draws (v p) (B.pending q) H).piecewise H' H) (fun _ out => ite_eq_right out)
      fun q' mem => ⟨p, by simp [Board.mem_runAll, mem]⟩).publish_true (proper.program ready) ?_ fun q' ne => ?_
    · simpa only [Finset.mem_singleton, forall_eq] using ⟨(secret <| .inl ·), real⟩
    · unfold Finset.piecewise; split_ifs with mem
      exacts [rfl, same q' (by simpa [mem] using ne)]

/-- **An examination.** Suppose that the other party never claims the query, and has weights at most `ε`. Eve can lose
track only if the query has to be programmed, through a guess or because the run draws an entry of the other party. -/
theorem leads_examine {S : State σ} {ε : ℝ} (proper : S.Proper) (settled : S.board.Settled)
    (secret : ¬S.board.Public q) (short : q.length ≤ σ.n) (alone : ∀ b ∈ (S.law p.other).support, ¬S.board.Claims b q)
    (light : S.Light p.other ε) (nonneg : 0 ≤ ε) :
    Leads S (S.announce p (S.board.examine q)) (S.board.prog.card + (σ.Λ + 1))
      ((S.board.pending q).card * (1 / (σ.x : ℝ) ^ 18 + σ.n * ε)) := by
  refine leads_announce (fun w => S.board.reads_answering _ w)
    (fun _ stored => (S.board.findTarget q).bind (S.board.findAnswer · stored))
    (fun w b H => ∃ e ∈ S.board.pending q, σ.IsGuess H e ∨
      ∃ q' ∈ S.board.draws w (S.board.pending (S.board.target q w)) H, q' ∈ b.list)
    (fun v hv H ω h good => ?_) fun w hw => ?_
  · have unheld := mt h.claims (alone _ (Law.mem_support_pi.1 hv p.other))
    have unguessed e (mem : e ∈ S.board.pending q) guess := good ⟨e, mem, .inl guess⟩
    obtain ⟨secret', short', -⟩ := Board.target_spec (proper.allows hv p) secret short
    obtain ⟨stored, yields, later⟩ := h.answering (p := p) proper.board settled secret' short'
      (by rcases S.board.target_cases q (v p) with ⟨eq, -⟩ | ⟨z, e, eq, owns⟩ <;> simp [eq, unheld]
          exact fun _ => owns.mem)
      (fun e mem => unguessed e (Board.pending_target_subset mem)) fun q' drawn listed => by
        obtain ⟨⟨e, job, -⟩, -⟩ := Board.mem_draws.1 drawn
        exact good ⟨e, Board.pending_target_subset (Board.mem_jobs.1 job).1, .inr ⟨q', drawn, listed⟩⟩
    exact ⟨stored, (h.yields_target proper.board secret short unheld unguessed).bind yields, later⟩
  · -- The run draws at most `n` entries, independently of the other view.
    obtain ⟨-, -, once⟩ := Board.target_spec (proper.views p w hw) secret short
    refine le_trans (Law.ex_mono _ (ψ := fun b => (S.board.pending q).card * (1 / (σ.x : ℝ) ^ 18 +
      σ.table.pr fun H => ∃ q' ∈ S.board.draws w (S.board.pending (S.board.target q w)) H, q' ∈ b.list))
      fun b => ?_) ?_
    · exact Law.pr_exists_mem_le_card_mul _ _ fun e _ =>
        (Law.pr_or_le _ _ _).trans (add_le_add (pr_valid_le σ.x_pos e) le_rfl)
    rw [Law.ex_const_mul, Law.ex_add, Law.ex_const]
    gcongr
    refine (Law.ex_comm _ _ _).le.trans (Law.ex_le_const_support _ fun H table => ?_)
    refine (S.pr_listed_le (fun q plain => light q (proper.board.not_deferred plain)) w _ H).trans ?_
    gcongr
    exact (proper.views p w hw).card_draws_le once H

end Garbling.Blind
