import OTCombiners.Attack.Announcements
/-!
# The augmented execution agrees with the real one (Lemmas 6.8 and 6.9)

There is no probability here. In a successful run, each party's own answers are the answers of the oracle. The only case
of interest is a query to `Out` about a reply that the other party has made.
-/
noncomputable section
namespace OTCombiners
open Cryptography

attribute [-simp] List.ofFn_succ

section Keeps
variable {X V α β : Type} {I J : Set X → Prop} {ω : X → V} {S : Set X} {A : QueryAlg X V α}

theorem Keeps.mono (h : Keeps I ω S A) (imp : ∀ S, I S → J S) : Keeps J ω S A := by
  induction A generalizing S with
  | ret _ => trivial
  | ask x k ih => exact ⟨imp _ h.1, ih _ h.2⟩

/-- If the queries of `A` are those of `B` followed by those of `C`, then the property is kept during both parts. -/
theorem Keeps.split {γ : Type} {B : QueryAlg X V β} {C : QueryAlg X V γ} (h : Keeps I ω S A)
    (asked : A.asked ω = B.asked ω ++ C.asked ω) : Keeps I ω S B ∧ Keeps I ω (S ∪ items (B.trace ω)) C := by
  induction A generalizing S B C with
  | ret _ => cases B <;> cases C <;> simp_all [Keeps]
  | ask x k ih =>
    cases B with
    | ret b =>
      cases C with
      | ret _ => exact ⟨trivial, trivial⟩
      | ask x' k' =>
        obtain ⟨rfl, rest⟩ := List.cons.inj asked
        simpa [Keeps, h.1] using ih _ (B := .ret b) h.2 rest
    | ask x' k' =>
      obtain ⟨rfl, rest⟩ := List.cons.inj asked
      simpa [Keeps, h.1, Set.insert_union] using ih _ h.2 rest

end Keeps

variable {ι K α : Type} {len : ι → ℕ} {s : Shape} {owner : ι → Party} {w : World len × (K → Bool)}
  {ω : Item len K → Bitstring} {P own : Entries len K} {memory : Party → Entries len K}
  {i : ι} {τ : Option (Word (len i))} {x : Input (len i)} {y : Word (len i)}

theorem shows_iff (h : Agrees (realValues w) P) : Shows P i τ x y ↔ .cell i τ x ∈ items P ∧ w.1 i τ x = y :=
  (mem_iff_of_agrees h).trans (and_congr_right' List.ofFn_injective.eq_iff)

theorem Keeps.same {S : Set (Item len K)} {A : QueryAlg (Item len K) Bitstring α} (h : Keeps (Typical w ω) ω S A) :
    ∀ q ∈ A.asked ω, realValues w q = ω q := by
  induction A generalizing S with
  | ret _ => simp
  | ask q k ih => exact List.forall_mem_cons.2 ⟨(h.1.same q (.inl rfl)).symm, ih _ h.2⟩

/-! ## What the announcements say about the oracle -/

/-- A state of a successful run with the oracle `w`. -/
structure Sound (w : World len × (K → Bool)) (P : Entries len K) (memory : Party → Entries len K) : Prop where
  published : Agrees (realValues w) P
  touched : ∀ p, Agrees (realValues w) (memory p)
  good : Good P memory
  produced : ∀ i τ x, .word i τ (w.1 i τ x) ∈ seen P memory → .cell i τ x ∈ seen P memory

namespace Sound
variable (h : Sound w P memory)
include h

theorem opened_iff : Opened owner P memory i τ x y ↔ w.1 i τ x = y ∧
    (.cell i τ x ∈ items P ∨ .word i τ y ∈ items P ∧ .cell i τ x ∈ items (memory (owner i).other)) := by
  rw [Opened, shows_iff h.published, shows_iff (h.touched _)]
  tauto

/-- **Lemma 6.8.** A valid public word that stays unopened is the work of its owner. -/
theorem opened_or_owner (valid : w.1 i τ x = y) (public_word : .word i τ y ∈ items P) :
    Opened owner P memory i τ x y ∨ .cell i τ x ∈ items (memory (owner i)) := by
  rw [h.opened_iff]
  obtain public_cell | ⟨p, touched⟩ := h.produced i τ x (.inl (valid ▸ public_word))
  · exact .inl ⟨valid, .inl public_cell⟩
  obtain rfl | rfl := (owner i).eq_or_eq_other p
  exacts [.inr touched, .inl ⟨valid, .inr ⟨public_word, touched⟩⟩]

/-- The announced outputs are the answers of `Out`, for opened requests and public replies. -/
theorem output_iff {b : Bool} : (announce owner P memory).output i x y b ↔
    Opened owner P memory i none x (w.1 i none x) ∧ .word i (some (w.1 i none x)) y ∈ items P ∧
      ∃ z, w.1 i (some (w.1 i none x)) z = y ∧ select x z = b := by
  constructor
  · rintro ⟨u, z, request, public_word, reply, chosen⟩
    obtain rfl := (h.opened_iff.1 request).1
    exact ⟨request, public_word, z,
      reply.elim (fun r => (h.opened_iff.1 r).1) fun r => ((shows_iff (h.touched _)).1 r).2, chosen⟩
  · rintro ⟨request, public_word, z, valid, chosen⟩
    exact ⟨_, z, request, public_word,
      (h.opened_or_owner valid public_word).imp_right fun mem => (shows_iff (h.touched _)).2 ⟨mem, valid⟩, chosen⟩

/-- The announcements are not too late. Suppose that the other party has made a reply to the request `x` of the party
`p`, and that whatever both have touched is public. Then the reply is opened, or its output is announced. -/
theorem reply_announced {p : Party} {z : Input (len i)} (valid : w.1 i (some (w.1 i none x)) z = y)
    (made : .cell i (some (w.1 i none x)) z ∈ items (memory p.other))
    (cell : .cell i none x ∈ items (memory p.other) → .cell i none x ∈ items P)
    (request : .word i none (w.1 i none x) ∈ items P) (reply : .word i (some (w.1 i none x)) y ∈ items P) :
    Opened owner P memory i (some (w.1 i none x)) z y ∨ (announce owner P memory).output i x y (select x z) := by
  obtain mine | theirs := p.eq_or_eq_other (owner i)
  · exact .inl (h.opened_iff.2 ⟨valid, .inr ⟨reply, mine ▸ made⟩⟩)
  · refine .inr (h.output_iff.2 ⟨?_, reply, z, valid, rfl⟩)
    exact (h.opened_or_owner rfl request).elim id fun mem => h.opened_iff.2 ⟨rfl, .inl (cell (theirs ▸ mem))⟩

/-! ## One move

The party `p` moves. At present it has read the entries `own`, and `S` is the set of items that have been seen. -/

variable {p : Party} (replies : TouchesReplies (memory p.other)) {S : Set (Item len K)}
include replies

/-- **Lemma 6.9**, for one query. -/
theorem run_ownAnswer (q : (Σ i, Query (len i)) ⊕ K) (agrees : Agrees (realValues w) own)
    (all : S ⊆ items P ∪ items (memory p.other) ∪ items own)
    (typical : Keeps (Typical w ω) ω S (ownAnswer (announce owner P memory) own q))
    (good : ∀ x ∈ (ownAnswer (announce owner P memory) own q).asked ω, x ∈ items (memory p.other) → x ∈ items P) :
    (ownAnswer (announce owner P memory) own q).run ω = withHash (fun _ => False) w q := by
  rcases q with ⟨i, ⟨_ | u, x⟩ | ⟨x, y⟩ | _⟩ | v
  · exact typical.1.same _ (.inl rfl)
  · exact typical.2.1.same _ (.inl rfl)
  · have request : fit (ω (.cell i none x)) = w.1 i none x := by rw [typical.1.same _ (.inl rfl)]; exact fit_ofFn _
    simp only [ownAnswer, read, QueryAlg.ask_bind, QueryAlg.ret_bind, Keeps, QueryAlg.asked_ask, QueryAlg.run_ask,
      List.forall_mem_cons, request] at typical good ⊢
    dsimp only [QueryAlg.run, withHash, Sum.elim, oracle, IdealOT.answer]
    refine congrArg theBit (funext fun b => propext ⟨?_, ?_⟩)
    · rintro (⟨z, known | opened, chosen⟩ | announced)
      exacts [⟨z, ((shows_iff agrees).1 known).2, chosen⟩, ⟨z, (h.opened_iff.1 opened).1, chosen⟩,
        (h.output_iff.1 announced).2.2]
    · -- The reply is valid, so its cell is public or has been read by one of the parties.
      rintro ⟨z, valid, rfl⟩
      have read : .cell i (some (w.1 i none x)) z ∈ S := by
        simpa using typical.2.2.1.produced i (some (w.1 i none x)) z (.inl (by rw [valid]))
      obtain (public_cell | theirs) | mine := all read
      · exact .inl ⟨z, .inr (h.opened_iff.2 ⟨valid, .inl public_cell⟩), rfl⟩
      · have touched := replies i _ z y ((shows_iff (h.touched _)).2 ⟨theirs, valid⟩)
        exact (h.reply_announced valid theirs good.1 (good.2.1 touched.1) (good.2.2.1 touched.2)).imp_left
          fun opened => ⟨z, .inr opened, rfl⟩
      · exact .inl ⟨z, .inl ((shows_iff agrees).2 ⟨mine, valid⟩), rfl⟩
  · simp [ownAnswer, withHash, oracle, IdealOT.answer]
  · exact typical.1.same _ (.inl rfl)

/-- **Lemma 6.9**, for a whole move. -/
theorem run_simulate (A : QueryAlg ((Σ i, Query (len i)) ⊕ K) Bitstring α) (agrees : Agrees (realValues w) own)
    (all : S ⊆ items P ∪ items (memory p.other) ∪ items own)
    (typical : Keeps (Typical w ω) ω S (simulate (announce owner P memory) A own))
    (good : ∀ x ∈ (simulate (announce owner P memory) A own).asked ω, x ∈ items (memory p.other) → x ∈ items P) :
    (simulate (announce owner P memory) A own).run ω = A.run (withHash (fun _ => False) w) := by
  induction A generalizing own S with
  | ret r => rfl
  | ask q k ih =>
    set B := ownAnswer (announce owner P memory) own q with hB
    have asked : (simulate (announce owner P memory) (.ask q k) own).asked ω =
        B.asked ω ++ (simulate (announce owner P memory) (k (B.run ω)) (own ++ B.trace ω)).asked ω := by
      rw [simulate, QueryAlg.asked_bind, QueryAlg.asked_withTrace, QueryAlg.run_withTrace]
    obtain ⟨now, later⟩ := typical.split asked
    rw [asked, List.forall_mem_append] at good
    rw [simulate, QueryAlg.run_bind, QueryAlg.run_withTrace, QueryAlg.run_ask,
      ← h.run_ownAnswer replies q agrees all now good.1]
    refine ih _ (agrees_append.2 ⟨agrees, QueryAlg.agrees_trace_iff.2 now.same⟩) ?_ later good.2
    rw [items_append, ← Set.union_assoc]
    exact Set.union_subset_union_left _ all

end Sound

/-! ## The whole execution -/

namespace Setup
variable [Finite ι] [Finite K] (S : Setup len K s)

/-- The run with the inputs `e` and the ideal values `ω` is successful at time `T`, and typical for the oracle `w`. -/
abbrev Successful (T : ℕ) (w : World len × (K → Bool)) (e : Inputs (s.tape S.κ)) (ω : Item len K → Bitstring) : Prop :=
  S.conversation.Successful (Typical w) T (e, ω)

variable {S} {T j : ℕ} {e : Inputs (s.tape S.κ)}

theorem successful_of_allOrdinary {f : Functions len × (K → Bool)}
    (h : S.conversation.Successful AllOrdinary T (e, idealValues f)) (spare : World len) :
    S.Successful T (couple f spare) e (idealValues f) where
  good := h.good
  typical j hj := (h.typical j hj).typical spare
  moves j hj move := ⟨(h.moves j hj move).good, (h.moves j hj move).typical.mono fun _ h => h.typical spare⟩
  output := ⟨h.output.good, h.output.typical.mono fun _ h => h.typical spare⟩
  finished := h.finished

variable (h : S.Successful T w e ω)
include h

theorem sound (hj : j ≤ T) :
    Sound w (S.conversation.state j (e, ω)).history.published (S.conversation.state j (e, ω)).memory where
  published q mem := ((h.typical j hj).same _ (.inl ⟨_, mem⟩)).symm.trans (S.conversation.agrees_published j _ q mem)
  touched p q mem := ((h.typical j hj).same _ (.inr ⟨p, _, mem⟩)).symm.trans (S.conversation.agrees_memory j _ p q mem)
  good := h.good j hj
  produced := (h.typical j hj).produced

/-- A safe move gives the result that the party's program gives with the real oracle. -/
theorem run_nextMove (hj : j ≤ T) {st} (state : S.conversation.state j (e, ω) = st)
    (safe : S.conversation.SafeMove (Typical w) st (e, ω)) : (S.conversation.nextMove st e).run ω =
      (S.program (e.view S.κ (S.conversation.mover st.history) st.history.messages)).run
        (withHash (fun _ => False) w) := by
  have sound := sound h hj
  have replies := S.touchesReplies_state j (e, ω) (S.conversation.mover st.history).other
  have announced := S.conversation.announced_eq j (e, ω)
  rw [state] at sound replies announced
  have good : ∀ x ∈ (S.conversation.nextMove st e).asked ω,
      x ∈ items (st.memory (S.conversation.mover st.history).other) → x ∈ items st.history.published := by
    refine fun x mine theirs => safe.good x fun p => ?_
    obtain rfl | rfl := (S.conversation.mover st.history).eq_or_eq_other p
    · rw [Conversation.afterMove, ite_eq_left rfl]
      exact ⟨ω x, List.mem_append_right _ (QueryAlg.mem_trace.2 ⟨mine, rfl⟩)⟩
    · rwa [Conversation.afterMove, ite_eq_right (Party.other_ne _)]
  have typical := safe.typical
  simp only [Conversation.nextMove, move_eq, announced] at typical good ⊢
  refine sound.run_simulate replies _ (sound.touched _) ?_ typical good
  rintro x (mem | ⟨p, mem⟩)
  · exact .inl (.inl mem)
  obtain rfl | rfl := (S.conversation.mover st.history).eq_or_eq_other p
  exacts [.inr mem, .inl (.inr mem)]

/-- The messages of the two executions are the same. -/
theorem messages_eq (hj : j ≤ T) : (S.conversation.state j (e, ω)).history.messages =
    (S.protocol w).transcript S.κ e (S.conversation.state j (e, ω)).history.messages.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    specialize ih (by omega)
    rw [Conversation.state_succ]
    cases step : S.conversation.step j (e, ω) with
    | move =>
      have early := (Conversation.of_step_move step).2
      simp only [Conversation.advance, History.messages, List.length_append, List.length_singleton, OT.transcript]
      rw [run_nextMove h (by omega) rfl (h.moves j hj step), Conversation.mover, ite_eq_left early, ← ih,
        S.run_program (by simpa only [← ih] using (S.protocol w).allows_transcript e _ early.le),
        ite_eq_left (by rwa [Inputs.view_messages])]
    | _ => exact ih

/-- Bob's output is the same in the two executions. -/
theorem output_eq : (S.conversation.nextMove (S.conversation.state T (e, ω)) e).run ω =
    [(S.protocol w).output ((S.protocol w).view S.κ .bob e)] := by
  rw [run_nextMove h le_rfl rfl h.output, Conversation.mover, ite_eq_right h.finished.not_lt, messages_eq h le_rfl,
    h.finished]
  exact (S.run_program ((S.protocol w).allows_view .bob e) w).trans (ite_eq_right (by simp [OT.view]))

end Setup
end OTCombiners
