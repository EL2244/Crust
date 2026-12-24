import OneWayActions.Votes.Sparse
import OneWayActions.Votes.Finite

/-!
# Given a history, the rest of the table is almost fresh

A history fixes some entries. About the others it says only that they differ from each other and from the strings that have
been seen, which was almost certain anyway.
-/

noncomputable section
namespace OneWayActions.Hashing.History
open Cryptography Classical

variable {H : Hashing} {h : H.History} {V : Finset H.Query} {F₀ F : Table H.Query} {q Q B : ℕ}

/-- The state of affairs before a trial of size `q`. The history `h` comes from the proper table `F₀`, contains the small
tables `H.small Q`, and has at most `B` strings. -/
structure Ready (h : H.History) (F₀ : Table H.Query) (q Q B : ℕ) : Prop where
  proper : F₀.Proper
  agrees : Agrees (oracle F₀) h
  small : ∀ z ∈ H.small Q, H.length z ≤ q → F₀ (.encode z) ∈ h.strings
  card_le : h.strings.card ≤ B

/-- The first history consists of the small tables. -/
theorem ready_small (proper : F.Proper) : Ready ((H.smallQueries Q q).map fun i => (i, oracle F i)) F q Q Q := by
  have eq : strings ((H.smallQueries Q q).map fun i => (i, oracle F i)) =
      ((H.small Q).filter (H.length · ≤ q)).image fun z => F (.encode z) := by
    ext y
    simp only [strings, smallQueries, Finset.mem_biUnion, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    simp [Query.strings, eq_comm]
  refine ⟨proper, by simp [Agrees], fun z small short => ?_, ?_⟩ <;> rw [eq]
  · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨small, short⟩)
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (H.card_small_le Q))

theorem Ready.mono (ready : h.Ready F₀ q Q B) {B' : ℕ} (le : B ≤ B') : h.Ready F₀ q Q B' :=
  { ready with card_le := ready.card_le.trans le }

theorem Ready.of_same (ready : h.Ready F₀ q Q B) (proper : F.Proper) (same : h.Same F₀ F) : h.Ready F q Q B :=
  ⟨proper, same.agrees ready.agrees,
    fun z small short => (Set.ext_iff.1 same.known_eq (.encode z)).2 (ready.small z small short), ready.card_le⟩

/-- After a run, the longer history is ready for another trial. -/
theorem Ready.append {α : Type} (ready : h.Ready F q Q B) {M : H.Alg α} {n : ℕ}
    (light : ((M.asked (oracle F)).map Query.weight).sum ≤ n) : (h ++ M.trace (oracle F)).Ready F q Q (B + n) where
  proper := ready.proper
  agrees := agrees_append.2 ⟨ready.agrees, M.agrees_trace _⟩
  small z small short := by simp [ready.small z small short]
  card_le := h.strings_append _ ▸ (Finset.card_union_le _ _).trans
    (Nat.add_le_add ready.card_le ((card_strings_trace_le M F).trans light))

/-- The entries of `V` that the history leaves open. -/
def unknown (h : H.History) (V : Finset H.Query) (F₀ : Table H.Query) : Finset H.Query := V.filter (· ∉ h.known F₀)

theorem mem_unknown {i : H.Query} : i ∈ h.unknown V F₀ ↔ i ∈ V ∧ i ∉ h.known F₀ := Finset.mem_filter

/-- The tables that are possible given a history are proper and have that history. -/
theorem of_mem_given (proper : F₀.Proper) (agrees : Agrees (oracle F₀) h) (mem : F ∈ (h.given V F₀).support) :
    F.Proper ∧ h.Same F₀ F ∧ Agrees (oracle F) h := by
  have pos : 0 < (redraw V F₀).pr fun F => F.Proper ∧ h.Same F₀ F := proper.valid.pr_pos ⟨proper, .refl h F₀⟩
  obtain ⟨-, proper', same⟩ := (Law.mem_support_cond pos).1 mem
  exact ⟨proper', same, same.agrees agrees⟩

/-- Only the unknown entries have to be drawn. -/
theorem given_eq (proper : F₀.Proper) :
    h.given V F₀ = (redraw (h.unknown V F₀) F₀).cond fun F => F.Proper ∧ h.Same F₀ F := by
  rw [unknown, ← redraw_cond proper.valid, Law.cond_cond, given]
  · exact congrArg _ (funext fun F => propext ⟨fun good => ⟨fun i known => good.2 i (.inl known), good⟩, And.right⟩)
  · exact proper.valid.pr_pos ⟨fun _ _ => rfl, proper, .refl h F₀⟩

theorem Ready.small_notMem (ready : h.Ready F₀ q Q B) (arena : IsArena V q) :
    ∀ z ∈ H.small Q, .encode z ∉ h.unknown V F₀ := fun z small mem =>
  (mem_unknown.1 mem).2 (ready.small z small (arena.size_le _ (mem_unknown.1 mem).1))

/-- If the unknown entries are drawn afresh, the table is almost certainly proper and has the same history. -/
theorem Ready.pr_not_same_le (ready : h.Ready F₀ q Q B) (arena : IsArena V q) :
    ((redraw (h.unknown V F₀) F₀).pr fun F => ¬(F.Proper ∧ h.Same F₀ F)) ≤ (B + 1) * (1 / (16 * (Q + 1) ^ 2)) := by
  have cause (F) (mem : F ∈ (redraw (h.unknown V F₀) F₀).support) (bad : ¬(F.Proper ∧ h.Same F₀ F)) :
      (∃ i ∈ h.unknown V F₀, IsEncoding i ∧ F i ∈ h.strings) ∨ ¬F.Proper := by
    refine or_iff_not_imp_left.2 fun avoids proper => bad ⟨proper, fun i known => ?_⟩
    refine (mem_support_redraw.1 mem).2 i fun fresh => ?_
    have known := known.resolve_left (mem_unknown.1 fresh).2
    cases i with
    | encode z => exact avoids ⟨_, fresh, ⟨z, rfl⟩, known⟩
    | vote w => exact (mem_unknown.1 fresh).2 known
  rw [add_mul, one_mul]
  refine (Law.pr_mono_support _ cause).trans ((Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_))
  · exact (pr_exists_encoding_mem_le subset_rfl _ _).trans (card_mul_density_le ready.card_le (ready.small_notMem arena))
  · exact (pr_not_proper_le ready.proper _).trans (crowding_le (ready.small_notMem arena))

end OneWayActions.Hashing.History
