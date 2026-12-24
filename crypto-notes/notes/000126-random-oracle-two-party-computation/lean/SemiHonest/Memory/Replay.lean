import SemiHonest.Memory.Statements
import SemiHonest.Background.LookAlike
import SemiHonest.Background.Views

/-!
# Memory does not help

Whenever a party without memory has to act, it first rebuilds the record that it would have kept, by replaying its earlier rounds.
The last replay, for the output, asks exactly the queries of the party with memory, and the earlier ones ask nothing else. So the
party pays for no more queries than before, and sees nothing new.
-/

noncomputable section
namespace SemiHonest
namespace Memory
open Cryptography

variable {Z V M X Y O OA OB : Type}

namespace Party
variable (p : Party Z V M X O) (turn : ℕ) (x : X) (r : p.Tape) (t : List M) (H : Z → V)

/-- Rebuild the record from the messages. -/
def replay : QueryAlg Z V (Record Z V M) :=
  t.foldlM (init := ⟨[], []⟩) fun u m =>
    if u.messages.length % 2 = turn then (p.say x r u).withTrace.map fun a => ⟨u.messages ++ [a.1], u.answers ++ a.2⟩
    else .ret ⟨u.messages ++ [m], u.answers⟩

/-- The party without memory that behaves as `p` does. -/
@[reducible] def forgetful : SemiHonest.Party Z V M X O where
  Tape := p.Tape
  tape := p.tape
  say x r t := (p.replay turn x r t).bind (p.say x r)
  output x r t := (p.replay turn x r t).bind (p.output x r)

theorem replay_spec : (p.replay turn x r t).run H = p.record turn x r t H ∧
    (p.replay turn x r t).trace H = (p.record turn x r t H).answers ∧ (p.record turn x r t H).messages.length = t.length := by
  induction t using List.reverseRec with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton t m ih =>
    rw [replay, List.foldlM_append, ← replay, record, List.foldl_concat, ← record]
    simp only [QueryAlg.bind_eq, QueryAlg.run_bind, QueryAlg.trace_bind, List.foldlM_cons, ih]
    split_ifs <;> simp [QueryAlg.trace, ih]

theorem trace_output : ((p.forgetful turn).output x r t).trace H = p.answers turn x r t H := by simp [answers, replay_spec]

/-- The last replay asks every earlier query again. -/
theorem asked_subset : (p.forgetful turn).asked turn x r t H ⊆ ((p.forgetful turn).output x r t).asked H := by
  refine List.append_subset.2 ⟨fun z hz => ?_, List.Subset.refl _⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_ite_nil_right] at hz
  obtain ⟨i, lt, mine, hz⟩ := hz
  have early : z ∈ (p.replay turn x r (t.take (i + 1))).asked H := by
    rw [List.take_succ_eq_append_getElem lt, replay, List.foldlM_append, ← replay]
    simpa [replay_spec, lt.le, mine] using hz
  have late : z ∈ (p.replay turn x r t).asked H := by
    rw [← t.take_append_drop (i + 1), replay, List.foldlM_append, ← replay]
    simp [early]
  simp [late]

theorem card_asked_le : Nat.card {z // z ∈ (p.forgetful turn).asked turn x r t H} ≤ (p.answers turn x r t H).length := by
  classical
  rw [← trace_output, QueryAlg.length_trace, Nat.subtype_card _ fun _ => List.mem_toFinset]
  exact (Finset.card_le_card (Multiset.toFinset_subset.2 (p.asked_subset turn x r t H))).trans (List.toFinset_card_le _)

/-! Either view is worked out from the other by running the party again, on any oracle that gives the listed answers. -/

variable [Nonempty V]

def translate : p.View → (p.forgetful turn).View
  | (x, r, t, answers) => (p.forgetful turn).view turn x r t (Classical.epsilon (Agrees · answers))

def restore : (p.forgetful turn).View → p.View
  | ⟨x, r, t, answers⟩ => (x, r, t, p.answers turn x r t (Classical.epsilon (Agrees · answers)))

theorem translate_view : p.translate turn (x, r, t, p.answers turn x r t H) = (p.forgetful turn).view turn x r t H := by
  rw [← trace_output]
  exact (p.forgetful turn).view_congr turn x r t H fun z hz => QueryAlg.agrees_trace_iff.1
    (Classical.epsilon_spec (p := (Agrees · _)) ⟨H, QueryAlg.agrees_trace _ H⟩) z (p.asked_subset turn x r t H hz)

theorem restore_view : p.restore turn ((p.forgetful turn).view turn x r t H) = (x, r, t, p.answers turn x r t H) := by
  have agrees := Classical.epsilon_spec (p := (Agrees · ((p.forgetful turn).view turn x r t H).answers))
    ⟨H, List.forall_mem_map.2 fun _ _ => rfl⟩
  refine congrArg (x, r, t, ·) ?_
  rw [← trace_output, ← trace_output]
  exact QueryAlg.trace_congr fun z hz => List.forall_mem_map.1 agrees z (List.mem_append_right _ hz)

end Party

namespace Protocol
variable (P : Protocol X Y OA OB)

@[reducible] def forgetful : SemiHonest.Protocol X Y OA OB := { P with alice := P.alice.forgetful 0, bob := P.bob.forgetful 1 }

theorem history_forgetful (H x r y s) (n : ℕ) : P.forgetful.history H x r y s n = P.history H x r y s n := by
  induction n <;> simp [SemiHonest.Protocol.history, history, Party.replay_spec, *]

theorem execute_translate (x : X) (y : Y) : P.forgetful.execute x y =
    (P.execute x y).map fun e => { e with viewA := P.alice.translate 0 e.viewA, viewB := P.bob.translate 1 e.viewB } := by
  simp [SemiHonest.Protocol.execute, execute, history_forgetful, Party.translate_view, Party.replay_spec]

theorem execute_restore (x : X) (y : Y) : P.execute x y =
    (P.forgetful.execute x y).map fun e => { e with viewA := P.alice.restore 0 e.viewA, viewB := P.bob.restore 1 e.viewB } := by
  simp [SemiHonest.Protocol.execute, execute, history_forgetful, Party.restore_view, Party.replay_spec]

theorem queriesAtMost_forgetful (k : ℕ) (h : P.QueriesAtMost k) : P.forgetful.QueriesAtMost k := fun H t length =>
  ⟨fun x r => (P.alice.card_asked_le 0 x r t H).trans ((h H t length).1 x r),
    fun y s => (P.bob.card_asked_le 1 y s t H).trans ((h H t length).2 y s)⟩

/-- A simulator can convert the view that it has made. -/
theorem secure_iff_forgetful (F : Task X Y OA OB) (T : ℕ) (δ : ℝ) : P.Secure F T δ ↔ P.forgetful.Secure F T δ := by
  constructor <;> rintro ⟨simA, simB, h⟩
  · refine ⟨fun x o => (simA x o).map (Prod.map id (P.alice.translate 0)),
      fun y o => (simB y o).map (Prod.map id (P.bob.translate 1)), fun x y => ?_⟩
    rw [execute_translate]
    exact ⟨(h x y).1.map (Prod.map (P.alice.translate 0) id), (h x y).2.map (Prod.map (P.bob.translate 1) id)⟩
  · refine ⟨fun x o => (simA x o).map (Prod.map id (P.alice.restore 0)),
      fun y o => (simB y o).map (Prod.map id (P.bob.restore 1)), fun x y => ?_⟩
    rw [execute_restore]
    exact ⟨(h x y).1.map (Prod.map (P.alice.restore 0) id), (h x y).2.map (Prod.map (P.bob.restore 1) id)⟩

end Protocol

/-- Protocols with memory that have polynomial cost and negligible error meet the hypothesis of `NeverIfDeterministic` and
`NeverIfShort`. -/
theorem possibleWithOracle {X Y OA OB : ℕ → Type} {F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)}
    (P : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) {k : ℕ → ℕ} (messages : Shared.PolyBounded fun κ => (P κ).messages)
    (width : Shared.PolyBounded fun κ => (P κ).width) (hk : Shared.PolyBounded k) (few : ∀ κ, (P κ).QueriesAtMost (k κ))
    (secure : ∀ T, Shared.PolyBounded T → ∃ δ, Negligible δ ∧ ∀ κ, (P κ).Secure (F κ) (T κ) (δ κ)) : PossibleWithOracle F :=
  ⟨fun κ => (P κ).forgetful, ⟨messages, width, k, hk, fun κ => (P κ).queriesAtMost_forgetful _ (few κ)⟩,
    fun T hT => (secure T hT).imp fun _ h => ⟨h.1, fun κ => ((P κ).secure_iff_forgetful ..).1 (h.2 κ)⟩⟩

end Memory

theorem memory_does_not_help : MemoryDoesNotHelp := fun _ _ _ _ P =>
  ⟨P.alice.forgetful 0, P.bob.forgetful 1, P.queriesAtMost_forgetful, P.secure_iff_forgetful,
    ⟨_, _, P.execute_translate⟩, _, _, P.execute_restore⟩

end SemiHonest
