import OneWayActions.Votes.Oracle

/-!
# Histories

To make failure exponentially unlikely, the proof repeats each experiment many times on one oracle. So every lemma about one
trial holds given the *history* of what the earlier trials have asked (Section 5.1). On a first reading, take it to be empty.
-/

noncomputable section
namespace OneWayActions
open Cryptography Classical

/-- The encodings among the winners. -/
abbrev Answer.encodings (a : Answer) : Finset (List Bool) := a.elected.toRight

namespace Hashing
variable {H : Hashing}

/-- Queries with their answers. -/
abbrev History (H : Hashing) : Type := List (H.Query × Answer)

/-- The encodings, valid or not, that occur in a query and its answer. -/
def Query.strings : H.Query → Answer → Finset (List Bool)
  | .encode _, a => {a.string}
  | .vote w, a => w.inputs ∪ a.encodings

/-- A bound on the number of lookups that it takes to answer a query. Unlike the size, it does not grow with padding. -/
def Query.weight : H.Query → ℕ
  | .encode _ => 1
  | .vote w => w.inputs.card + (1 + 2 * w.precision)

/-- The entry of the quotient's table that corresponds to an entry of the real table. -/
def Query.map (π : H.Position → H.Position) : H.Query → H.Query
  | .encode z => .encode (π z)
  | .vote w => .vote w

namespace History
variable (h : H.History)

/-- The encodings that occur in the history. -/
def strings : Finset (List Bool) := h.toFinset.biUnion fun e => e.1.strings e.2

theorem mem_strings {h : H.History} {y : List Bool} : y ∈ h.strings ↔ ∃ q a, (q, a) ∈ h ∧ y ∈ q.strings a := by
  simp [strings]

@[simp] theorem strings_append (h' : H.History) : (h ++ h').strings = h.strings ∪ h'.strings := by
  ext y
  simp only [mem_strings, Finset.mem_union, List.mem_append, or_and_right, exists_or]

/-- The entries of `F` whose contents occur in the history. -/
def known (F : Table H.Query) : Set H.Query :=
  {i | match i with
    | .encode z => F (.encode z) ∈ h.strings
    | .vote w => ∃ a, (.vote w, a) ∈ h}

@[simp] theorem encode_mem_known {F : Table H.Query} {z : H.Position} :
    .encode z ∈ h.known F ↔ F (.encode z) ∈ h.strings := Iff.rfl

@[simp] theorem vote_mem_known {F : Table H.Query} {w : H.Ballot} : .vote w ∈ h.known F ↔ ∃ a, (.vote w, a) ∈ h := Iff.rfl

theorem known_append (h' : H.History) (F : Table H.Query) : (h ++ h').known F = h.known F ∪ h'.known F := by
  ext (z | w) <;> simp [exists_or]

/-- In both tables the strings of the history stand for the same positions, and its votes have the same thresholds. -/
def Same (F₀ F : Table H.Query) : Prop := ∀ i, i ∈ h.known F₀ ∨ i ∈ h.known F → F i = F₀ i

/-- The law of a proper table whose entries `V` are random, given that its history is that of `F₀`. -/
def given (V : Finset H.Query) (F₀ : Table H.Query) : Law (Table H.Query) :=
  (redraw V F₀).cond fun F => F.Proper ∧ h.Same F₀ F

/-- The oracle `O`, except that the votes in the history keep their recorded answers. -/
def override (O : H.Query → Answer) (q : H.Query) : Answer :=
  if old : ∃ a, ¬IsEncoding q ∧ (q, a) ∈ h then old.choose else O q

end History

/-! ## Sizes -/

theorem card_upTo_pos (z : H.Position) : 0 < (H.upTo (H.length z)).card := Finset.card_pos.2 ⟨z, H.mem_upTo.2 le_rfl⟩

theorem length_pos (z : H.Position) : 0 < H.length z := by
  have : (2 * 1) ^ 5 ≤ 2 ^ H.length z := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (card_upTo_pos z)) 5).trans (H.sparse z)
  exact Nat.pos_of_ne_zero fun zero => by simp [zero] at this

theorem Query.weight_le (q : H.Query) : q.weight ≤ 3 * q.size := by
  cases q with
  | encode z => have := length_pos z; simp only [weight, size]; omega
  | vote w =>
    have : w.inputs.card ≤ ∑ y ∈ w.inputs, (y.length + 1) :=
      (Finset.card_eq_sum_ones _).trans_le (Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _)
    have := w.precision_pos
    simp only [weight, size, Ballot.size]
    omega

theorem costsAtMost_weight {α : Type} {M : H.Alg α} {q : ℕ} (cost : M.CostsAtMost Query.size q) :
    M.CostsAtMost Query.weight (3 * q) :=
  ((cost.add cost).add cost).of_le (fun i => by have := i.weight_le; omega) (by omega)

theorem Ballot.length_le_size (w : H.Ballot) {y : List Bool} (mem : y ∈ w.inputs) : y.length ≤ w.size := by
  have : y.length + 1 ≤ ∑ y ∈ w.inputs, (y.length + 1) :=
    Finset.single_le_sum (f := fun y : List Bool => y.length + 1) (fun _ _ => Nat.zero_le _) mem
  rw [size]
  omega

theorem Query.card_strings_le (q : H.Query) (F : Table H.Query) : (q.strings (oracle F q)).card ≤ q.weight := by
  cases q with
  | encode z => simp [strings, weight]
  | vote w =>
    exact (Finset.card_union_le _ _).trans <| Nat.add_le_add_left (Finset.card_toRight_le.trans <|
      Finset.card_image_le.trans <| (w.card_winners_le _ _).trans (Nat.le_add_left _ _)) _

/-- No string in a query or its answer is longer than the size of the query. -/
theorem Query.length_le_size {q : H.Query} {F : Table H.Query} (valid : F.Valid) {y : List Bool}
    (mem : y ∈ q.strings (oracle F q)) : y.length ≤ q.size := by
  cases q with
  | encode z => exact ((congrArg _ (Finset.mem_singleton.1 mem)).trans (valid (.encode z))).le
  | vote w =>
    rcases Finset.mem_union.1 mem with input | output
    · exact w.length_le_size input
    · obtain ⟨z, wins, rfl⟩ : ∃ z, w.Elects (w.positions F) (F (.vote w)) (.inr z) ∧ F (.encode z) = y := by
        simpa [oracle] using output
      exact (valid _).trans_le (wins.1 z rfl)

/-- A run adds few strings to the history, however much its queries are padded. -/
theorem card_strings_trace_le {α : Type} (M : H.Alg α) (F : Table H.Query) :
    (History.strings (M.trace (oracle F))).card ≤ ((M.asked (oracle F)).map Query.weight).sum := by
  rw [QueryAlg.trace]
  induction M.asked (oracle F) with
  | nil => simp [History.strings]
  | cons q l ih =>
    rw [List.map_cons, ← List.singleton_append, History.strings_append, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (by simpa [History.strings] using q.card_strings_le F) ih)

/-! ## Decoding -/

theorem encode_injective_of_proper {F : Table H.Query} (proper : F.Proper) : Function.Injective fun z => F (.encode z) :=
  fun z z' eq => Query.encode.inj (proper.injective _ _ ⟨z, rfl⟩ ⟨z', rfl⟩ eq)

theorem decode_eq_none {F : Table H.Query} {y : List Bool} : decode F y = none ↔ ∀ z, F (.encode z) ≠ y := by
  simp [decode, Function.partialInv]

theorem eq_of_decode_eq_some {F : Table H.Query} {y : List Bool} {z : H.Position} (h : decode F y = some z) :
    F (.encode z) = y := by
  simp only [decode, Function.partialInv] at h
  split_ifs at h with valid
  exact Option.some.inj h ▸ valid.choose_spec

theorem decode_eq_some {F : Table H.Query} (proper : F.Proper) {y : List Bool} {z : H.Position} :
    decode F y = some z ↔ F (.encode z) = y :=
  (encode_injective_of_proper proper).isPartialInv z y

theorem Ballot.length_positions_le (w : H.Ballot) {F : Table H.Query} (valid : F.Valid) {y : List Bool} {z : H.Position}
    (h : w.positions F y = some z) : H.length z ≤ w.size := by
  obtain ⟨input, found⟩ := Option.ite_none_right_eq_some.1 h
  exact (valid (.encode z)).ge.trans (eq_of_decode_eq_some found ▸ w.length_le_size input)

theorem Ballot.positions_congr (w : H.Ballot) {F F' : Table H.Query}
    (h : ∀ y ∈ w.inputs, ∀ z, F' (.encode z) = y ↔ F (.encode z) = y) : w.positions F' = w.positions F :=
  funext fun y => if_ctx_congr Iff.rfl (fun mem => congrArg (fun p : H.Position → Prop =>
    if h : ∃ z, p z then some h.choose else none) (funext fun z => propext (h y mem z))) fun _ => rfl

/-! ## What an answer depends on -/

@[simp] theorem string_oracle (F : Table H.Query) (q : H.Query) : (oracle F q).string = F q := by cases q <;> rfl

theorem mem_encodings_oracle {F : Table H.Query} {w : H.Ballot} {y : List Bool} :
    y ∈ (oracle F (.vote w)).encodings ↔ ∃ z, w.Elects (w.positions F) (F (.vote w)) (.inr z) ∧ F (.encode z) = y := by
  simp [oracle]

/-- The answer to a vote depends only on its threshold, the positions of its inputs, and the encodings of its winners. -/
theorem oracle_vote_congr {F F' : Table H.Query} {w : H.Ballot} (threshold : F' (.vote w) = F (.vote w))
    (inputs : ∀ y ∈ w.inputs, ∀ z, F' (.encode z) = y ↔ F (.encode z) = y)
    (winners : ∀ z, w.Elects (w.positions F) (F (.vote w)) (.inr z) → F' (.encode z) = F (.encode z)) :
    oracle F' (.vote w) = oracle F (.vote w) := by
  simp only [oracle, threshold, w.positions_congr inputs, Answer.mk.injEq, true_and]
  refine Finset.image_congr ?_
  rintro (a | z) mem
  · rfl
  · exact congrArg Sum.inr (winners z ((w.mem_winners _ _).1 mem))

namespace History.Same
variable {h : H.History} {F₀ F F' : Table H.Query}

protected theorem refl (h : H.History) (F : Table H.Query) : h.Same F F := fun _ _ => rfl

protected theorem symm (same : h.Same F₀ F) : h.Same F F₀ := fun i known => (same i known.symm).symm

theorem known_eq (same : h.Same F₀ F) : h.known F = h.known F₀ := by
  ext (z | w)
  · exact ⟨fun known => by simpa [same _ (.inr known)] using known, fun known => by simpa [same _ (.inl known)] using known⟩
  · rfl

protected theorem trans (same : h.Same F₀ F) (same' : h.Same F F') : h.Same F₀ F' := fun i known => by
  rw [same'.known_eq, ← same.known_eq, or_self] at known
  exact (same' i (.inl known)).trans (same i (.inr known))

/-- Tables with the same history give the same answers to its queries. -/
theorem agrees (same : h.Same F₀ F) (agrees : Agrees (oracle F₀) h) : Agrees (oracle F) h := by
  rintro ⟨q, a⟩ mem
  obtain rfl : oracle F₀ q = a := agrees _ mem
  have seen {y} (hy : y ∈ q.strings (oracle F₀ q)) : y ∈ h.strings := mem_strings.2 ⟨_, _, mem, hy⟩
  cases q with
  | encode z => exact congrArg (Answer.mk · ∅) (same (.encode z) (.inl (seen (Finset.mem_singleton_self _))))
  | vote w =>
    refine oracle_vote_congr (same (.vote w) (.inl ⟨_, mem⟩)) (fun y input z => ?_) fun z wins =>
      same (.encode z) (.inl (seen (Finset.mem_union_right _ (mem_encodings_oracle.2 ⟨z, wins, rfl⟩))))
    have known := seen (Finset.mem_union_left _ input)
    constructor <;> rintro rfl
    · exact (same (.encode z) (.inr known)).symm
    · exact same (.encode z) (.inl known)

end History.Same

end Hashing
end OneWayActions
