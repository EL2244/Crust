import OTCombiners.Attack.Faithful
/-!
# Each party can compute the history (Lemma 6.10)

The announcements are not too early: they tell a party nothing that it could not have found with its own oracles. So the
party can go through the augmented execution from the beginning, keeping the history and its own memory.
-/
noncomputable section
namespace OTCombiners
open Cryptography

attribute [-simp] List.ofFn_succ

variable {ι K : Type} {len : ι → ℕ} {s : Shape}

/-! ## The other party's announcements -/

theorem IdealOT.answer_inv_eq_bits {n : ℕ} {π : IdealOT n} {mayInvert : Prop} (may : mayInvert) {τ x y} :
    π.answer mayInvert (.inv τ y) = Input.bits x ↔ π τ x = y := by
  have bits (x' : Input n) : x'.bits = Input.bits x ↔ x' = x := by
    simp [Input.bits, Prod.ext_iff, and_assoc, List.ofFn_injective.eq_iff]
  rw [answer]
  split_ifs with h
  · rw [bits, ← (π τ).injective.eq_iff, h.2.choose_spec, eq_comm]
  · exact ⟨nofun, fun e => (h ⟨may, x, e⟩).elim⟩

theorem IdealOT.answer_out_eq_bit {n : ℕ} {π : IdealOT n} {mayInvert : Prop} {x y b} :
    π.answer mayInvert (.out x y) = [b] ↔ ∃ z, π (some (π none x)) z = y ∧ select x z = b := by
  by_cases valid : ∃ z, π (some (π none x)) z = y
  · obtain ⟨z, rfl⟩ := valid
    simp only [answer, (π _).injective.eq_iff, exists_eq_left]
    cases select x z <;> simp [theBit]
  · simp only [answer, not_exists.1 valid]
    simp [theBit]

/-- For each word of the list ask `Inv`, and for each cell and word ask `Out`. -/
def questions (l : Entries len K) : List ((Σ i, Query (len i)) ⊕ K) :=
  (l ×ˢ l).filterMap fun
    | ((.word i τ y, _), _) => some (.inl ⟨i, .inv τ y⟩)
    | ((.cell i _ x, _), (.word _ _ y, _)) => some (.inl ⟨i, .out x (fit (List.ofFn y))⟩)
    | _ => none

theorem length_questions_le (l : Entries len K) : (questions l).length ≤ l.length ^ 2 :=
  (List.length_filterMap_le _ _).trans (by rw [List.length_product, sq])

/-- Two states look the same to the party `p`, even after it has asked its oracles the `questions`. -/
structure LookAlike (owner : ι → Party) (p : Party) (P : Entries len K) (w w' : World len × (K → Bool))
    (memory memory' : Party → Entries len K) : Prop where
  sound : Sound w P memory
  sound' : Sound w' P memory'
  own : memory p = memory' p
  answers : ∀ q ∈ questions (P ++ memory p), withHash (owner · = p) w q = withHash (owner · = p) w' q

namespace LookAlike
variable {owner : ι → Party} {p : Party} {P : Entries len K} {w w' : World len × (K → Bool)}
  {memory memory' : Party → Entries len K} (h : LookAlike owner p P w w' memory memory')
  {i : ι} {τ : Option (Word (len i))} {x : Input (len i)} {y : Word (len i)}
include h

theorem symm : LookAlike owner p P w' w memory' memory :=
  ⟨h.sound', h.sound, h.own.symm, fun q mem => (h.answers q (h.own ▸ mem)).symm⟩

/-- The owner inverts the public words. -/
theorem invert (mine : owner i = p) (public_word : .word i τ y ∈ items P) (valid : w.1 i τ x = y) : w'.1 i τ x = y := by
  obtain ⟨v, mem⟩ := public_word
  have mem := List.mem_append_left (memory p) mem
  have same := h.answers (.inl ⟨i, .inv τ y⟩) (List.mem_filterMap.2 ⟨_, List.mem_product.2 ⟨mem, mem⟩, rfl⟩)
  exact (IdealOT.answer_inv_eq_bits mine).1 (same.symm.trans ((IdealOT.answer_inv_eq_bits mine).2 valid))

/-- If a valid word is public and its cell is not, then exactly one party has produced it. So the owner knows whether
the other party opens it. -/
theorem opened (opened : Opened owner P memory i τ x y) : Opened owner P memory' i τ x y := by
  obtain mine | theirs := p.eq_or_eq_other (owner i)
  · obtain public_cell | ⟨public_word, made⟩ := opened
    · exact .inl public_cell
    obtain ⟨touched, valid⟩ := (shows_iff (h.sound.touched _)).1 made
    refine (h.sound'.opened_or_owner (h.invert mine public_word valid) public_word).elim id fun both => ?_
    refine .inl ((shows_iff h.sound.published).2 ⟨h.sound.good _ fun q => ?_, valid⟩)
    obtain rfl | rfl := (owner i).eq_or_eq_other q
    exacts [by rwa [mine, h.own, ← mine], touched]
  · rwa [Opened, theirs, Party.other_other, ← h.own, ← p.other_other, ← theirs]

/-- The owner finds an output by inverting the reply. The other party knows the opened request, and asks `Out`. -/
theorem output {b : Bool} (announced : (announce owner P memory).output i x y b) :
    (announce owner P memory').output i x y b := by
  obtain ⟨request, public_word, z, valid, chosen⟩ := h.sound.output_iff.1 announced
  have same := (h.sound'.opened_iff.1 (h.opened request)).1
  refine h.sound'.output_iff.2 ⟨same ▸ h.opened request, same ▸ public_word, ?_⟩
  obtain mine | theirs := p.eq_or_eq_other (owner i)
  · exact ⟨z, same ▸ h.invert mine public_word valid, chosen⟩
  have known : Shows (P ++ memory p) i none x (w.1 i none x) :=
    List.mem_append.2 (request.imp_right fun made => by simpa [theirs, Shows] using made.2)
  obtain ⟨v, mem⟩ := public_word
  have answer : (w.1 i).answer (owner i = p) (.out x y) = (w'.1 i).answer (owner i = p) (.out x y) :=
    h.answers (.inl ⟨i, .out x y⟩)
      (List.mem_filterMap.2 ⟨_, List.mem_product.2 ⟨known, List.mem_append_left _ mem⟩, by simp⟩)
  exact IdealOT.answer_out_eq_bit.1 (answer.symm.trans (IdealOT.answer_out_eq_bit.2 ⟨z, valid, chosen⟩))

/-- A party's own memory and its answers to the `questions` determine the whole announcement. -/
theorem announce_eq : announce owner P memory = announce owner P memory' := by
  ext
  exacts [⟨h.opened, h.symm.opened⟩, ⟨h.output, h.symm.output⟩]

end LookAlike

/-! ## Going through the execution -/

theorem OT.transcript_prefix (P : OT s) {κ : ℕ} (e : Inputs (s.tape κ)) {i n : ℕ} (h : i ≤ n) :
    P.transcript κ e i <+: P.transcript κ e n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append ..)

theorem computes_realValues (mayInvert : ι → Prop) : ∀ q : Item len K, Computes (withHash mayInvert) (realValues · q) 1
  | .cell i τ x => .query (O := withHash mayInvert) (.inl ⟨i, .msg τ x⟩)
  | .word .. => .const []
  | .hash v => .query (O := withHash mayInvert) (.inr v)

namespace Setup
variable [Finite ι] [Finite K] (S : Setup len K s) (T : ℕ) (p : Party) (v : View)

/-- From the history `σ` and its memory `own` at time `j`, the party `p` finds the next event and its next memory. It
reads cells from the oracle and takes the messages from its view `v`. Finding the heavy items takes no queries. -/
def replayStep (j : ℕ) (σ : History (Item len K) Bitstring Bitstring (Announcement len)) (own : Entries len K)
    (w : World len × (K → Bool)) : Event (Item len K) Bitstring Bitstring × Entries len K :=
  match S.conversation.rule (S.conversation.state j) σ with
  | .publish x => (.publish x (realValues w x), own)
  | .move => (.message (v.messages.getD σ.messages.length []),
      if p = S.conversation.mover σ then
        own ++ (simulate σ.announced (S.program { v with messages := σ.messages }) own).trace (realValues w)
      else own)
  | .wait => (.wait, own)

theorem computes_replayStep (mayInvert : ι → Prop) (j σ own) :
    Computes (withHash mayInvert) (S.replayStep p v j σ own) (3 * S.t) := by
  suffices Computes realValues (S.replayStep p v j σ own) (3 * S.t) by
    simpa using this.comp (computes_realValues mayInvert)
  unfold replayStep
  cases S.conversation.rule (S.conversation.state j) σ with
  | publish x => exact ((Computes.query x).map fun a => (Event.publish x a, own)).mono S.admissible.pos
  | move =>
    refine ⟨_, (atMost_simulate (S.atMost_program { v with messages := σ.messages }) σ.announced own).withTrace.map
      fun r => (.message (v.messages.getD σ.messages.length []),
        if p = S.conversation.mover σ then own ++ r.2 else own),
      fun w => by rw [QueryAlg.run_map, QueryAlg.run_withTrace]⟩
  | wait => exact .const _

/-- A successful run in which the party `p` has the view `v` at the end of the real execution. -/
structure Explanation where
  world : World len × (K → Bool)
  inputs : Inputs (s.tape S.κ)
  values : Item len K → Bitstring
  successful : S.Successful T world inputs values
  view : (S.protocol world).view S.κ p inputs = v

namespace Explanation
variable {S T p v} (r : S.Explanation T p v) {j : ℕ}

abbrev history (j : ℕ) := (S.conversation.state j (r.inputs, r.values)).history
abbrev own (j : ℕ) := (S.conversation.state j (r.inputs, r.values)).memory p

theorem messages_prefix (hj : j ≤ T) : (r.history j).messages <+: v.messages := by
  rw [← congrArg View.messages r.view, OT.view, Inputs.view_messages, messages_eq r.successful hj]
  exact OT.transcript_prefix _ _ (S.conversation.length_messages_le j _)

/-- In a successful run, the party finds the right event and the right memory. -/
theorem replayStep_eq (hj : j < T) :
    r.history (j + 1) =
      .next (r.history j) (S.replayStep p v j (r.history j) (r.own j) r.world).1 (r.history (j + 1)).announced ∧
    r.own (j + 1) = (S.replayStep p v j (r.history j) (r.own j) r.world).2 := by
  have published := (sound r.successful hj).published
  have messages := r.messages_prefix hj
  have safe := r.successful.moves j hj
  simp only [history, own, replayStep, Conversation.state_succ, Conversation.step] at published messages safe ⊢
  generalize S.conversation.rule _ _ = step at *
  cases step with
  | publish x => exact ⟨by simp only [(agrees_cons.1 published).1]; rfl, rfl⟩
  | move =>
    constructor
    · obtain ⟨later, messages⟩ := messages
      simp [← messages, Conversation.advance, History.messages, History.announced]
    refine ite_congr rfl (fun turn => congrArg _ ?_) fun _ => rfl
    have view (l) : r.inputs.view S.κ p l = { v with messages := l } := by
      have := congrArg (fun v : View => { v with messages := l }) r.view
      cases p <;> exact this
    rw [← QueryAlg.trace_congr (safe rfl).typical.same, Conversation.nextMove, move_eq, ← turn, view]
  | wait => exact ⟨rfl, rfl⟩

end Explanation

/-- **Lemma 6.10.** In a successful run, each party computes the history and its own memory from its view of the real
execution. It inverts only the candidates that it owns. -/
theorem computes_history {j : ℕ} (hj : j ≤ T) :
    Computes (fun r : S.Explanation T p v => withHash (S.owner · = p) r.world) (fun r => (r.history j, r.own j))
      (j * (3 * S.t + (T + 3 * S.t * (3 * S.t)) ^ 2)) := by
  induction j with
  | zero => exact .const (History.start (announce S.owner ([] : Entries len K) fun _ => []), [])
  | succ j ih =>
    have : Nonempty (History (Item len K) Bitstring Bitstring (Announcement len)) := ⟨.start ⟨⊥, ⊥⟩⟩
    -- First find the event and the memory, and then ask the questions that determine the announcement.
    have known := (ih (by omega)).bind fun k =>
      ((S.computes_replayStep p v (S.owner · = p) j k.1 k.2).reindex Explanation.world).map (Prod.mk k.1)
    have published (r : S.Explanation T p v) :
        ((r.history j).next (S.replayStep p v j (r.history j) (r.own j) r.world).1
          (r.history j).announced).published = (r.history (j + 1)).published := by
      rw [(r.replayStep_eq hj).1]
      cases (S.replayStep p v j (r.history j) (r.own j) r.world).1 <;> rfl
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine known.extend (fun k => questions ((k.1.next k.2.1 k.1.announced).published ++ k.2.2))
      (fun r => ?_) fun r r' same answers => ?_
    · refine (length_questions_le _).trans (Nat.pow_le_pow_left ?_ 2)
      rw [List.length_append, published, ← (r.replayStep_eq hj).2]
      exact Nat.add_le_add ((S.conversation.length_published_le _ _).trans hj) (S.admissible.length_memory_le ..)
    · obtain ⟨history, step⟩ := Prod.mk.inj same
      dsimp only at history step answers
      have own : r.own (j + 1) = r'.own (j + 1) := by rw [(r.replayStep_eq hj).2, (r'.replayStep_eq hj).2, step]
      have P : (r.history (j + 1)).published = (r'.history (j + 1)).published := by
        rw [← published, ← published, step, history]
      rw [published, ← (r.replayStep_eq hj).2] at answers
      have announced : (r.history (j + 1)).announced = (r'.history (j + 1)).announced := by
        rw [Conversation.announced_eq, Conversation.announced_eq, ← P]
        exact LookAlike.announce_eq ⟨sound r.successful hj, P ▸ sound r'.successful hj, own, answers⟩
      rw [(r.replayStep_eq hj).1, (r'.replayStep_eq hj).1, step, history, announced, own]

end Setup
end OTCombiners
