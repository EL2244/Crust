import Garbling.Blind.Message.Announcement
import Garbling.Blind.Session
import Garbling.Blind.Truth

/-!
# The sender's turn (M1)

The sender computes its message, answering its own queries. This gives the real message unless it guesses a garbled
circuit, which is the event (Guess), or touches a query that the receiver holds, which is (Intersection). The receiver's
view is independent of the at most `n` queries of the turn, so the second event is unlikely if the receiver's weights
are small (Lemma A.14). Eve follows the turn by reading the next message of the transcript.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {α : Type} {B : Board σ} {w : View σ} {v : Party → View σ} {p : Party} {H : Table} {q : Query}

namespace Board

/-- The sender's message and new memory, with the queries that it touches. -/
def speaking (B : Board σ) (w : View σ) (H : Table) : (σ.C.Msg × σ.C.Mem) × Finset Query :=
  B.session (w.list.overlay H) (σ.C.speak w.mem B.msgs) w.list.keys

/-- The entries that the sender draws. -/
def spoken (B : Board σ) (w : View σ) (H : Table) : Finset Query := (B.speaking w H).2 \ (B.pub.keys ∪ w.list.keys)

/-- The board with one more message. -/
def say (B : Board σ) (m : σ.C.Msg) : Board σ := { B with msgs := B.msgs ++ [m] }

/-- The view after the turn. -/
def speaker (B : Board σ) (w : View σ) (H : Table) : View σ :=
  { w with mem := (B.speaking w H).1.2, list := w.list ∪ .of H ((B.spoken w H).filter (¬B.Public ·)) }

/-- The turn as an announcement. An aborted view sends a fixed message. -/
def turn (B : Board σ) : Act σ := fun w H =>
  if w.alive then (B.say (B.speaking w H).1.1, B.speaker w H) else (B.say default, w)

theorem mem_spoken : q ∈ B.spoken w H ↔ q ∈ (B.speaking w H).2 ∧ q ∉ B.pub ∧ q ∉ w.list := by
  simp [spoken]

theorem lookup_speaker {r : Answer} : (B.speaker w H).list.lookup q = some r ↔
    w.list.lookup q = some r ∨ q ∈ B.spoken w H ∧ ¬B.Public q ∧ H q = r := by
  simp only [speaker, Finmap.mem_lookup_union', Option.mem_def, Entries.lookup_of_eq_some, Finset.mem_filter,
    mem_spoken]
  tauto

theorem mem_speaker : q ∈ (B.speaker w H).list ↔ q ∈ w.list ∨ q ∈ B.spoken w H ∧ ¬B.Public q := by
  simp [speaker]

theorem reads_turn (B : Board σ) (w : View σ) : Reads (B.turn w) (B.spoken w) := by
  intro H H' same
  obtain ⟨speaking, spoken⟩ : B.speaking w H' = B.speaking w H ∧ B.spoken w H' = B.spoken w H :=
    B.reads_session _ _ H H' same
  have : Entries.of H' ((B.spoken w H).filter (¬B.Public ·)) = .of H ((B.spoken w H).filter (¬B.Public ·)) :=
    Entries.of_congr fun q mem => same q (Finset.mem_filter.1 mem).1
  simp only [turn, speaker, speaking, spoken, this, and_self]

/-! ## The turn follows the rules -/

/-- The budget pays for all that a session touches, and for one run of each circuit that it garbles. -/
theorem Proper.session_spends (h : B.Proper) {left : α → ℕ} {A : QueryAlg Query Answer α} {b : ℕ}
    (spends : Spends left A b) (T : Table) (D : Finset Query) : (∀ q ∈ (B.session T A D).2, q.length ≤ b) ∧
      ∑ q ∈ (B.session T A D).2, (if q.IsPlain then 3 else 1) * q.length + 3 * left (B.session T A D).1 ≤ 3 * b := by
  induction A generalizing b D with
  | ret a => exact ⟨by simp, by simpa using Nat.mul_le_mul_left 3 spends⟩
  | ask q k ih =>
    obtain ⟨short, later⟩ := ih _ (spends.2 (B.attempt T D q).1) (D ∪ (B.attempt T D q).2)
    have typed := h.typed (B.pub.overlay T) (· ∈ D)
    have paid := spends.1
    have now : ∑ q' ∈ (B.attempt T D q).2, (if q'.IsPlain then 3 else 1) * q'.length ≤ 3 * q.length := by
      cases q with
      | eval e =>
        have := typed.sum_hidden_le σ.F (.eval e)
        simp only [attempt, World.touches]
        rw [Finset.sum_insert fun mem => Query.not_isPlain_eval e (World.isPlain_of_hidden mem),
          Finset.sum_congr rfl fun q mem => by rw [ite_eq_left (World.isPlain_of_hidden mem)], ← Finset.mul_sum,
          ite_eq_right (Query.not_isPlain_eval e)]
        omega
      | _ => simp [attempt, World.touches, World.hidden]
    rw [session_ask]
    refine ⟨fun q' mem => (Finset.mem_union.1 mem).elim (fun mem => (typed.length_le mem).trans paid)
      fun mem => (short q' mem).trans (Nat.sub_le _ _), (Nat.add_le_add_right (sum_union_le _ _ _) _).trans ?_⟩
    dsimp only; omega

/-- What the turn adds to the list is taken from the budget, so the view does not grow in size. -/
theorem Allows.speaker (h : B.Allows w) (proper : B.Proper) (alive : w.alive) (table : H ∈ σ.table.support) :
    B.Allows (B.speaker w H) := by
  obtain ⟨short, paid⟩ := proper.session_spends (σ.C.spends w.mem B.msgs) (w.list.overlay H) w.list.keys
  refine ⟨fun dead => absurd alive dead, fun q r hr => ?_, fun z mem => ?_, le_trans ?_ h.size_le, h.reserved_subset⟩
  · rcases lookup_speaker.1 hr with old | ⟨new, -, rfl⟩
    · exact h.short q r old
    · have le := (short q (mem_spoken.1 new).1).trans (σ.C.budget_le _)
      exact ⟨le, (short_of_mem_support table q).imp_right fun ⟨v, eq, len⟩ => ⟨v, eq, len.trans le⟩⟩
  · exact (mem_speaker.1 mem).elim (h.large z) fun new => proper.large (mem_spoken.1 new.1).2.1
  · have keys : (B.speaker w H).list.keys = w.list.keys ∪ (B.spoken w H).filter (¬B.Public ·) := by simp [Board.speaker]
    rw [size, keys]
    refine (Nat.add_le_add_right (sum_union_le _ _ _) _).trans ?_
    rw [add_assoc]
    refine Nat.add_le_add (Finset.sum_le_sum fun q _ => ?_) (le_trans (Nat.add_le_add_right ?_ _) paid)
    · have : B.Unspent (B.speaker w H) q → B.Unspent w q := fun ⟨z, eq, secret, no⟩ =>
        ⟨z, eq, secret, fun e prog ⟨out, r, hr, m⟩ => no e prog ⟨out, r, lookup_speaker.2 (.inl hr), m⟩⟩
      split_ifs <;> first | omega | tauto
    · refine (Finset.sum_le_sum fun q _ => ?_).trans
        (Finset.sum_le_sum_of_subset fun q mem => (mem_spoken.1 (Finset.mem_filter.1 mem).1).1)
      have : B.Unspent (B.speaker w H) q → q.IsPlain := fun ⟨z, eq, _⟩ => by simp [eq]
      split_ifs <;> first | omega | tauto

theorem Allows.say (h : B.Allows w) (m : σ.C.Msg) : (B.say m).Allows w :=
  h.mono (fun _ => id) (fun _ => id) fun _ => id

theorem Proper.lawful_turn (h : B.Proper) (settled : B.Settled) : B.turn.Lawful B := by
  have board m : (B.say m).Extends B :=
    ⟨{ h with }, settled, rfl, fun _ => id, fun _ allowed => allowed.say m, fun _ _ => id⟩
  intro w allowed H table
  unfold turn; split_ifs with alive
  exacts [⟨board _, (allowed.speaker h alive table).say _, rfl⟩, ⟨board _, allowed.say _, rfl⟩]

theorem length_turn : (B.turn w H).1.msgs.length = B.msgs.length + 1 := by
  unfold turn; split_ifs <;> simp [say]

/-! ## Guessing is unlikely -/

/-- The event (Guess) for a turn: the session differs from the run in the world, or evaluates a circuit that it has not
drawn. -/
def Guesses (B : Board σ) (w : View σ) (H : Table) : Prop :=
  B.speaking w H ≠ ((σ.C.speak w.mem B.msgs).run ((B.world (w.list.overlay H)).answer σ.F),
    (B.world (w.list.overlay H)).touched σ.F (σ.C.speak w.mem B.msgs)) ∨
  ∃ e, .eval e ∈ (B.speaking w H).2 ∧ e.shape.Large σ.x ∧ ∃ z, .garble z ∉ B.spoken w H ∧ e.ValidFor H z

theorem Proper.card_speaking_le (h : B.Proper) : (B.speaking w H).2.card ≤ σ.n :=
  le_trans (Nat.le_mul_of_pos_left _ two_pos) (h.card_session_le (σ.C.speak_cost _ _))

theorem Proper.pr_guesses_le (h : B.Proper) (w : View σ) :
    σ.table.pr (B.Guesses w) ≤ 2 * (σ.n / (σ.x : ℝ) ^ 18) := by
  let pair : Query → Finset GarbledPair | .eval e => {e} | _ => ∅
  have reads : Reads (fun H => (B.speaking w H).2.biUnion pair) (B.spoken w) := fun H H' same =>
    (B.reads_session _ _ H H' same).imp_left (congrArg fun s : _ × Finset Query => s.2.biUnion pair)
  have few H : ((B.speaking w H).2.biUnion pair).card ≤ σ.n :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun q _ => by cases q <;> simp [pair]).trans
      (by simpa using h.card_speaking_le)
  rw [two_mul]
  exact (Law.pr_le_add _ fun H => Or.imp_right fun ⟨e, mem, rest⟩ =>
    ⟨e, Finset.mem_biUnion.2 ⟨_, mem, by simp [pair]⟩, rest⟩).trans
    (add_le_add (h.pr_session_ne w.list (σ.C.speak_cost w.mem B.msgs)) (reads.pr_guess_le σ.x_pos few))

/-! ## The turn is the real one -/

theorem rest_eq_bind (more : B.msgs.length < σ.n) (sends : sender B.msgs.length = p) :
    B.rest v = (σ.C.speak (v p).mem B.msgs).bind fun out =>
      σ.C.rest (σ.n - (B.msgs.length + 1)) (B.msgs ++ [out.1]) (Function.update (fun p => (v p).mem) p out.2) := by
  rw [rest, show σ.n - B.msgs.length = σ.n - (B.msgs.length + 1) + 1 by omega, Conversation.rest, sends]

/-- If the sender's message and memory are those that the oracle `O` leads to, then the rounds that remain have the same
outcome as before, and make no new query. -/
theorem rest_say {O : Table} {m : σ.C.Msg} (more : B.msgs.length < σ.n) (sends : sender B.msgs.length = p)
    (speaks : (σ.C.speak (v p).mem B.msgs).run O = (m, w.mem)) :
    ((B.say m).rest (p.pair w (v p.other))).run O = (B.rest v).run O ∧
      ∀ q ∈ ((B.say m).rest (p.pair w (v p.other))).asked O, q ∈ (B.rest v).asked O := by
  have later : (B.say m).rest (p.pair w (v p.other)) =
      σ.C.rest (σ.n - (B.msgs.length + 1)) (B.msgs ++ [m]) (Function.update (fun p => (v p).mem) p w.mem) := by
    simp only [rest, say, List.length_append, List.length_singleton]
    congr 1; funext p'
    rcases p.eq_or_other p' with rfl | rfl <;> simp
  rw [later, rest_eq_bind more sends, QueryAlg.run_bind, QueryAlg.asked_bind, speaks]
  exact ⟨rfl, fun _ => List.mem_append_right _⟩

end Board

namespace Tracks

-- Throughout, the configuration tracks the real execution, and neither (Guess) nor (Intersection) occurs in the turn.
variable {ω : Reality σ} (h : Tracks B v H ω) (apart : ∀ q ∈ (B.speaking (v p) H).2, ¬B.Holds (v p.other) q)
include h apart

/-- What the sender adds to its list is true. -/
theorem listed_speaker {r : Answer} (hr : (B.speaker (v p) H).list.lookup q = some r) :
    ω.truth B.prog q = r ∧ B.pub.overlay (ω.truth B.prog) q = r := by
  rcases Board.lookup_speaker.1 hr with old | ⟨new, secret, rfl⟩
  · exact h.listed _ q r old
  obtain ⟨mem, unpublished, unlisted⟩ := Board.mem_spoken.1 new
  have := h.list_overlay secret fun other => (apart q mem ⟨secret, .inl other⟩).elim
  rw [Entries.overlay_of_notMem unlisted] at this
  exact ⟨this.symm, (Entries.overlay_of_notMem unpublished).trans this.symm⟩

variable (unguessed : ¬B.Guesses (v p) H) (proper : B.Proper)
include unguessed proper

/-- The sender's own world agrees with the common one on all that the turn touches. -/
theorem agreesAt_speaking (mem : q ∈ (B.speaking (v p) H).2) :
    (B.world ((v p).list.overlay H)).AgreesAt (B.world (ω.truth B.prog)) q := by
  refine proper.agreesAt
    (fun secret => (h.list_overlay secret fun other => (apart q mem ⟨secret, .inl other⟩).elim).symm) ?_
  rintro e rfl prog secret z unpublished
  have hidden : ¬B.Public (.garble z) := by simpa [Board.Public]
  by_cases own : .garble z ∈ (v p.other).list → .garble z ∈ (v p).list
  · simp only [GarbledPair.ValidFor, h.list_overlay hidden own]
  -- The circuit is the receiver's. To be valid for its true garbling is (Intersection), and for a fresh one (Guess).
  obtain ⟨other, unlisted⟩ := Classical.not_imp.1 own
  obtain ⟨r, hr⟩ := Finmap.mem_iff.1 other
  refine iff_of_false (fun valid => ?_) fun valid => ?_
  · exact apart _ mem (Board.Owns.holds_eval ⟨unpublished, r, hr, (h.listed _ _ r hr).1 ▸ valid⟩ secret prog)
  · refine unguessed (.inr ⟨e, mem, proper.large_of_valid unpublished valid, z,
      fun drawn => apart _ (Board.mem_spoken.1 drawn).1 ⟨hidden, .inl other⟩, ?_⟩)
    rwa [GarbledPair.ValidFor, Entries.overlay_of_notMem unlisted] at valid

variable (more : B.msgs.length < σ.n) (sends : sender B.msgs.length = p)
include more sends

/-- **Lemma A.17(a).** The sender computes the real message and memory, and makes only real evaluations. -/
theorem speaks_truly : (σ.C.speak (v p).mem B.msgs).run (oracle σ.F ω.H) = (B.speaking (v p) H).1 ∧
    ∀ q ∈ (B.speaking (v p) H).2, ¬q.IsPlain → q ∈ (B.rest v).asked (oracle σ.F ω.H) := by
  have early {q} (asked : q ∈ (σ.C.speak (v p).mem B.msgs).asked (oracle σ.F ω.H)) :
      q ∈ (B.rest v).asked (oracle σ.F ω.H) := by simp [Board.rest_eq_bind more sends, asked]
  -- The session is the run in the sender's world, which is the run in the common world, which is the real run.
  have session := not_not.1 (not_or.1 unguessed).1
  have own := World.asked_congr (A := σ.C.speak (v p).mem B.msgs) fun q mem =>
    h.agreesAt_speaking apart unguessed proper (q := q) (by rw [session]; exact mem)
  have real q (asked : q ∈ (σ.C.speak (v p).mem B.msgs).asked (oracle σ.F ω.H)) := h.agrees q (early asked)
  refine ⟨by rw [← QueryAlg.run_congr real, QueryAlg.run_congr own, session], fun q touched direct => early ?_⟩
  obtain ⟨q', asked, mem⟩ := World.mem_touched.1 (by rw [session] at touched; exact touched)
  obtain rfl := (Finset.mem_insert.1 mem).resolve_right fun hidden => direct (World.isPlain_of_hidden hidden)
  rwa [← QueryAlg.asked_congr own, QueryAlg.asked_congr real] at asked

/-- A deferred query that the sender makes was reserved by one of the parties, and not by the receiver. So the abort in
(M1) is never needed. -/
theorem reserves_speaker (settled : B.Settled) (deferred : q ∈ B.deferred) (held : B.Holds (B.speaker (v p) H) q) :
    q ∈ (v p).reserved := by
  rcases held.2 with listed | ⟨e, z, eq, prog, -⟩ | res
  · rcases Board.mem_speaker.1 listed with old | ⟨new, -⟩
    · exact h.reserves _ q deferred ⟨held.1, .inl old⟩
    have touched := (Board.mem_spoken.1 new).1
    have real := (h.speaks_truly apart unguessed proper more sends).2 q touched (proper.deferred_eval q deferred).1
    obtain ⟨p', res⟩ := h.foreseen q real deferred held.1
    rcases p.eq_or_other p' with rfl | rfl
    exacts [res, (apart q touched ⟨held.1, .inr (.inr res)⟩).elim]
  · exact ((settled q deferred).elim (fun plain => prog (plain e eq)) held.1).elim
  · exact res

/-- The message is the next one of the real transcript, and the new configuration tracks the real execution. -/
theorem turn (settled : B.Settled) : ω.outcome.1.getD B.msgs.length default = (B.speaking (v p) H).1.1 ∧
    Tracks (B.say (B.speaking (v p) H).1.1) (p.pair (B.speaker (v p) H) (v p.other)) H ω := by
  obtain ⟨same, still⟩ := Board.rest_say (m := (B.speaking (v p) H).1.1) (w := B.speaker (v p) H) more sends
    (h.speaks_truly apart unguessed proper more sends).1
  have outcome := same.trans h.outcome
  obtain ⟨later, transcript⟩ : B.msgs ++ [(B.speaking (v p) H).1.1] <+: ω.outcome.1 := by
    rw [← outcome]; exact σ.C.prefix_rest _ _ _ _
  have reserved p' : (p.pair (B.speaker (v p) H) (v p.other) p').reserved = (v p').reserved := by
    rcases p.eq_or_other p' with rfl | rfl <;> simp [Board.speaker]
  exact ⟨by simp [← transcript], {
    alive p' := by rcases p.eq_or_other p' with rfl | rfl <;> simp [Board.speaker, h.alive]
    outcome := outcome
    agrees q asked := h.agrees q (still q asked)
    listed p' q r hr := by
      rcases p.eq_or_other p' with rfl | rfl <;> simp only [Party.pair_self, Party.pair_other] at hr
      exacts [h.listed_speaker apart hr, h.listed _ q r hr]
    fresh q secret unlisted := h.fresh q secret fun p' mem => unlisted p' <| by
      rcases p.eq_or_other p' with rfl | rfl <;> simp [Board.mem_speaker, mem]
    published := h.published
    reserves p' q deferred held := by
      rw [reserved]
      rcases p.eq_or_other p' with rfl | rfl <;> simp only [Party.pair_self, Party.pair_other] at held
      exacts [h.reserves_speaker apart unguessed proper more sends settled deferred held, h.reserves _ q deferred held]
    foreseen q asked := by simp only [reserved]; exact h.foreseen q (still q asked)
    harmless := h.harmless
    collisionFree := h.collisionFree }⟩

end Tracks

/-- **The turn.** If the receiver claims no query with probability above `ε`, then Eve follows the turn by reading the
next message, and loses track with probability about `n ε`. -/
theorem leads_turn {S : State σ} {ε : ℝ} (proper : S.Proper) (settled : S.board.Settled)
    (more : S.board.msgs.length < σ.n) (sends : sender S.board.msgs.length = p)
    (light : ∀ q, (S.law p.other).pr (S.board.Claims · q) ≤ ε) :
    Leads S (S.announce p S.board.turn) 0 (2 * (σ.n / (σ.x : ℝ) ^ 18) + σ.n * ε) := by
  refine leads_announce S.board.reads_turn
    (fun tr stored => .ret (S.board.say (tr.getD S.board.msgs.length default), stored))
    (fun w b H => S.board.Guesses w H ∨ ∃ q ∈ (S.board.speaking w H).2, S.board.Claims b q)
    (fun v _ H ω h good => ?_) fun w _ => ?_
  · obtain ⟨msg, later⟩ := h.turn (p := p) (fun q mem held => good (.inr ⟨q, mem, h.claims held⟩)) (good <| .inl ·)
      proper.board more sends settled
    simp only [Board.turn, ite_eq_left (h.alive p), msg]
    refine ⟨ω.stored, yields_ret _, fun H' same => later.refresh same fun q mem =>
      ⟨or_iff_not_imp_left.2 fun secret => ⟨p, ?_⟩, Entries.overlay_of_notMem (Board.mem_spoken.1 mem).2.1⟩⟩
    rw [Party.pair_self]; exact Board.mem_speaker.2 (.inr ⟨mem, secret⟩)
  · -- The turn does not depend on the receiver, who claims each of its `n` queries with probability at most `ε`.
    refine (Law.ex_mono _ fun b => Law.pr_or_le _ _ _).trans ?_
    rw [Law.ex_add, Law.ex_const]
    refine add_le_add (proper.board.pr_guesses_le w) ((Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun H => ?_))
    refine ((S.law p.other).pr_exists_mem_le_card_mul _ fun q _ => light q).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast proper.board.card_speaking_le)
      ((Law.pr_nonneg _ _).trans (light (.hash [])))

end Garbling.Blind
