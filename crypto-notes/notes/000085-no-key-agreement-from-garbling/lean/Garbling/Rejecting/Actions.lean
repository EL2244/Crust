import Garbling.Rejecting.Answering

/-!
# The three actions, and why there is little to do

In each action one party computes something and announces the result: a table entry (R1), the result of an examination
(R2), or a message (R3). The count of Lemma 6.1 takes the form of a *credit* of at most `2n` that a party spends and
never regains.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

/-- What stays fixed during the attack. The table is random on the queries of length at most `L`. -/
structure Setting where
  n : ℕ
  C : Conversation n
  F : Format
  L : ℕ
  n_pos : 0 < n

/-- The view of a party: its memory, and its private list. -/
structure View (σ : Setting) where
  mem : σ.C.Mem
  known : Known

/-- An announcement. -/
inductive News (σ : Setting)
  | entry (q : Query) (r : Answer)
  | message (msg : σ.C.Msg)
  | nothing

/-- What has been announced. -/
structure Board (σ : Setting) where
  pub : Pub
  msgs : List σ.C.Msg

inductive Action
  /-- (R1) A hash or a garbling is published. -/
  | learn (p : Party) (q : Query)
  /-- (R2) Eve asks a party about a garbled pair. -/
  | examine (p : Party) (e : GarbledPair)
  /-- (R3) The next round of the protocol. -/
  | turn
  | stop

/-- An output has been published for the garbled pair `e`, whose garbled circuit is `G`. -/
def Pub.Answered (pub : Pub) (τ : Shape) (G : Answer) (e : GarbledPair) : Prop :=
  e.shape = τ ∧ .word e.circuit = G ∧ ∃ v, pub (.eval e) = some (.bits v)

/-- An unpublished entry of a list is worth its length, and a garbling whose turn is still to come is worth twice
that. -/
def Pub.worth (pub : Pub) (x : Query × Answer) : ℕ :=
  if pub x.1 = none then if ∃ z e, x.1 = .garble z ∧ pub.Answered z.shape x.2 e then x.1.length else price x.1 else 0

namespace Board
variable {σ : Setting} (B : Board σ)

/-- The board after an announcement. An answer that has been published is never replaced. -/
def post : News σ → Board σ
  | .entry q r => { B with pub := fun q' => (B.pub q').or (if q' = q then some r else none) }
  | .message msg => { B with msgs := B.msgs ++ [msg] }
  | .nothing => B

/-- The party who takes the action. -/
def actor : Action → Party
  | .learn p _ | .examine p _ => p
  | .turn => sender B.msgs.length
  | .stop => .alice

/-- How the acting party computes its announcement and its new memory. Asked about a garbled pair, it says "invalid", or
publishes the circuit if this is the second valid input, or else takes the postponed turn. -/
def task (w : View σ) : Action → QueryAlg Query Answer (News σ × σ.C.Mem)
  | .learn _ q => .ask q fun r => .ret (.entry q r, w.mem)
  | .examine _ e =>
    match first (B.pub.Private w.known e) with
    | none => .ret (.entry (.eval e) .error, w.mem)
    | some z =>
      if ∃ e', B.pub.Answered e.shape (.word e.circuit) e' then .ret (.entry (.garble z) (.word e.circuit), w.mem)
      else (B.pub.carryOut σ.F (σ.F.start z e) w.known).map fun y => (.entry (.eval e) (.word y), w.mem)
  | .turn => (B.pub.carryOut σ.F (σ.C.speak w.mem B.msgs) w.known).map fun out => (.message out.1, out.2)
  | .stop => .ret (.nothing, w.mem)

/-- What the acting party announces. -/
def reply (act : Action) (w : View σ) (H : Table) : News σ := ((B.task w act).run H).1

/-- The acting party's view after the action. -/
def perform (act : Action) (w : View σ) (H : Table) : View σ :=
  ⟨((B.task w act).run H).2, (B.task w act).trace H ++ w.known⟩

/-- The action is a round, or concerns a query that the acting party does hold. -/
def Hits (w : View σ) : Action → Prop
  | .learn _ q => B.pub.HoldsPlain w.known q
  | .examine _ e => B.pub.HoldsEval w.known e
  | .turn => True
  | .stop => False

/-- The action makes sense on this board. -/
def Permits : Action → Prop
  | .learn _ q => q.IsPlain
  | .examine _ e => B.pub (.eval e) = none ∧ ∀ z, ¬B.pub.Public e z
  | .turn => B.msgs.length < σ.n
  | .stop => σ.n ≤ B.msgs.length

/-- What the party's list is still worth, with twice its remaining budget. -/
def credit (w : View σ) : ℕ := (w.known.map B.pub.worth).sum + 2 * σ.C.budget w.mem

variable {B} {q : Query} {r : Answer} {w : View σ} {H : Table} {news : News σ}

theorem post_of_some (h : B.pub q = some r) : (B.post news).pub q = some r := by cases news <;> simp [post, h]

theorem none_of_post (h : (B.post news).pub q = none) : B.pub q = none := by
  cases e : B.pub q with
  | none => rfl
  | some r => rw [post_of_some e] at h; cases h

theorem post_entry_ne_none : (B.post (.entry q r)).pub q ≠ none := by simp [post]

theorem of_post_eq_some (h : (B.post news).pub q = some r) : B.pub q = some r ∨ news = .entry q r := by
  cases news with
  | entry q' r' => cases e : B.pub q <;> simp_all [post]
  | _ => exact .inl h

/-! ## Credit -/

theorem worth_le_price (pub : Pub) (x : Query × Answer) : pub.worth x ≤ price x.1 := by
  have := length_le_price x.1
  unfold Pub.worth; split_ifs <;> omega

theorem length_le_worth {pub : Pub} (h : pub q = none) : q.length ≤ pub.worth (q, r) := by
  have := length_le_price q
  simp only [Pub.worth, ite_eq_left h]; split_ifs <;> omega

theorem worth_post_le (x : Query × Answer) : (B.post news).pub.worth x ≤ B.pub.worth x := by
  by_cases h : (B.post news).pub x.1 = none
  · by_cases spent : ∃ z e, x.1 = .garble z ∧ B.pub.Answered z.shape x.2 e
    · have ⟨z, e, hz, shape, G, v, hv⟩ := spent
      rw [Pub.worth, ite_eq_left h, ite_eq_left ⟨z, e, hz, shape, G, v, post_of_some hv⟩]
      exact length_le_worth (none_of_post h)
    · rw [Pub.worth.eq_1 B.pub, ite_eq_left (none_of_post h), ite_eq_right spent]
      exact worth_le_price _ _
  · rw [Pub.worth, ite_eq_right h]; exact Nat.zero_le _

theorem sum_worth_post_le (K : Known) : (K.map (B.post news).pub.worth).sum ≤ (K.map B.pub.worth).sum :=
  List.sum_le_sum fun x _ => worth_post_le x

/-- The list loses at least what one of its entries loses. -/
theorem sum_worth_post_add_le {K : Known} {x : Query × Answer} {d : ℕ} (mem : x ∈ K)
    (h : (B.post news).pub.worth x + d ≤ B.pub.worth x) :
    (K.map (B.post news).pub.worth).sum + d ≤ (K.map B.pub.worth).sum := by
  rw [← List.sum_map_erase _ mem, ← List.sum_map_erase B.pub.worth mem, add_right_comm]
  exact add_le_add h (sum_worth_post_le _)

theorem sum_worth_publish {K : Known} {r' : Answer} (mem : (q, r') ∈ K) (h : B.pub q = none) :
    (K.map (B.post (.entry q r)).pub.worth).sum + 1 ≤ (K.map B.pub.worth).sum := by
  refine sum_worth_post_add_le mem ?_
  have := length_le_worth (r := r') h
  have := q.four_le_length
  rw [Pub.worth, ite_eq_right post_entry_ne_none]; omega

theorem sum_worth_trace_le {α : Type} (pub : Pub) (A : QueryAlg Query Answer α) :
    ((A.trace H).map pub.worth).sum ≤ ((A.asked H).map price).sum := by
  rw [QueryAlg.trace, List.map_map]
  exact List.sum_le_sum fun q _ => worth_le_price pub (q, H q)

theorem credit_post_le : (B.post news).credit w ≤ B.credit w := Nat.add_le_add_right (sum_worth_post_le _) _

theorem length_le_credit (mem : (q, r) ∈ w.known) (unpublished : B.pub q = none) : q.length ≤ B.credit w :=
  (length_le_worth unpublished).trans (le_add_right (List.le_sum_of_mem (List.mem_map_of_mem mem)))

/-- No action takes more than `n` queries. -/
theorem atMost_task (credit : B.credit w ≤ 2 * σ.n) (act : Action) : (B.task w act).AtMost σ.n := by
  cases act with
  | learn p q => exact QueryAlg.AtMost.mono (m := 1) (by simp [task]) σ.n_pos
  | examine p e =>
    simp only [task]
    split
    · simp
    · next z hz =>
      obtain ⟨unpublished, r, mem, -⟩ := of_first_eq_some hz
      have : 4 * z.shape.u ≤ 2 * σ.n := (length_le_credit mem unpublished).trans credit
      split_ifs
      · simp
      · exact (atMost_carryOut ((σ.F.start_cost z e).mono (by omega))).map _
  | turn => exact (atMost_carryOut (σ.C.speak_cost _ _)).map _
  | stop => simp [task]

/-- The price of a postponed turn is less than the length of the garbling that paid for it. -/
theorem price_run (pub : Pub) (K : Known) (z : LabeledCircuit) (e : GarbledPair) (H : Table) :
    (((pub.carryOut σ.F (σ.F.start z e) K).asked H).map price).sum < (Query.garble z).length := by
  have spends := spends_bind (left := fun _ => 0) (f := .ret) (b := 0) (σ.F.start_cost z e) fun _ => Nat.le_refl 0
  rw [QueryAlg.bind_ret] at spends
  have := price_carryOut (pub := pub) (F := σ.F) (K := K) spends H
  have := z.shape.four_le_u
  simp only [Query.length]; omega

/-- **Lemma 6.1.** No action raises the credit of the acting party, and an operation on a query that it holds lowers
it. -/
theorem credit_perform {act : Action} (permitted : B.Permits act) :
    (B.post (B.reply act w H)).credit (B.perform act w H) + (if B.Hits w act ∧ act ≠ .turn then 1 else 0) ≤
      B.credit w := by
  have one : (if B.Hits w act ∧ act ≠ .turn then 1 else 0) ≤ 1 := by split_ifs <;> omega
  cases act with
  | learn p q =>
    have same : (B.post (B.reply (.learn p q) w H)).credit (B.perform (.learn p q) w H) =
        (B.post (.entry q (H q))).credit w := by
      simp [credit, reply, perform, task, Pub.worth, post_entry_ne_none]
    rw [same]
    split_ifs with h
    · obtain ⟨⟨-, unpublished, r, mem⟩, -⟩ := h
      have := sum_worth_publish (r := H q) mem unpublished
      unfold credit; omega
    · exact credit_post_le
  | examine p e =>
    cases hz : first (B.pub.Private w.known e) with
    | none =>
      rw [ite_eq_right fun ⟨⟨_, _, z, h⟩, _⟩ => first_eq_none.1 hz z h]
      simpa [reply, perform, task, hz] using credit_post_le
    | some z =>
      obtain ⟨unpublished, r, mem, matched⟩ := of_first_eq_some hz
      refine (Nat.add_le_add_left one _).trans ?_
      by_cases second : ∃ e', B.pub.Answered e.shape (.word e.circuit) e'
      · have := sum_worth_publish (r := .word e.circuit) mem unpublished
        simp only [reply, perform, task, hz, ite_eq_left second, credit, QueryAlg.run_ret, QueryAlg.trace_ret,
          List.nil_append]
        omega
      · -- The postponed turn: the garbling loses half of its worth, which pays for the run.
        have spent (y : Word z.shape.outputs) : (B.post (.entry (.eval e) (.word y))).pub.worth (.garble z, r) +
            (Query.garble z).length ≤ B.pub.worth (.garble z, r) := by
          have after : (B.post (.entry (.eval e) (.word y))).pub.Answered z.shape r e :=
            ⟨matched.shape_eq, matched.answer_eq.symm, List.ofFn y, by simp [post, permitted.1, Answer.word]⟩
          have before : ¬∃ z' e', Query.garble z = .garble z' ∧ B.pub.Answered z'.shape r e' := by
            rintro ⟨_, e', ⟨rfl⟩, shape, G, out⟩
            exact second ⟨e', shape.trans matched.shape_eq.symm, G.trans matched.answer_eq, out⟩
          rw [Pub.worth.eq_1 B.pub, ite_eq_left unpublished, ite_eq_right before, Pub.worth]
          split_ifs with _ h
          · simp only [price]; omega
          · exact absurd ⟨z, e, rfl, after⟩ h
          · simp only [price]; omega
        have lost := sum_worth_post_add_le mem (spent ((B.pub.carryOut σ.F (σ.F.start z e) w.known).run H))
        have gained := sum_worth_trace_le (H := H)
          (B.post (.entry (.eval e) (.word ((B.pub.carryOut σ.F (σ.F.start z e) w.known).run H)))).pub
          (B.pub.carryOut σ.F (σ.F.start z e) w.known)
        have cheap := price_run (σ := σ) B.pub w.known z e H
        simp only [reply, perform, task, hz, ite_eq_right second, credit, QueryAlg.run_map, QueryAlg.trace_map,
          List.map_append, List.sum_append]
        omega
  | turn =>
    refine (Nat.add_le_add_right credit_post_le _).trans ?_
    have gained := sum_worth_trace_le (H := H) B.pub (B.pub.carryOut σ.F (σ.C.speak w.mem B.msgs) w.known)
    have paid := price_carryOut (pub := B.pub) (F := σ.F) (K := w.known) (σ.C.spends w.mem B.msgs) H
    rw [ite_eq_right fun h => h.2 rfl]
    simp only [perform, task, credit, QueryAlg.run_map, QueryAlg.trace_map, List.map_append, List.sum_append]
    omega
  | stop => simp [reply, perform, task, post, Hits]

end Board
end Garbling.Rejecting
