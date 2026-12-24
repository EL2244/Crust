import OneWayActions.Votes.Histories
import OneWayActions.Tables.Paste
import OneWayActions.Background.Queries

/-!
# The quotient oracle

In the quotient by a hash function `π`, every position is replaced by its hash, and the hashes get the random encodings
(Sections 2.3 and 5.2). Votes are decided by a rule that sees only hashes. To someone who can decode, this oracle is no more
than a table of random strings: each query is answered by a few lookups.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

variable {H : Hashing} {α : Type} (π : H.Position → H.Position) (rule : H.Rule)

/-- **The quotient oracle** with the table `G`. -/
def quotient (G : Table H.Query) : H.Query → Answer
  | .encode z => ⟨G (.encode (π z)), ∅⟩
  | .vote w => ⟨G (.vote w), (rule w (w.positions G) (G (.vote w))).image (Sum.map id fun u => G (.encode u))⟩

/-- The real oracle is its own quotient by the identity. -/
theorem oracle_eq_quotient (F : Table H.Query) : oracle F = quotient id Ballot.winners F := by
  funext q
  cases q <;> rfl

/-! ## Answering queries by lookups -/

/-- Make the listed lookups, and evaluate `f` at any table that fits the replies. -/
def deduce (l : List (Lookup H.Query)) (f : Table H.Query → α) : TableAlg H.Query α :=
  (askAll l).map fun replies => f (epsilon fun G : Table H.Query => Agrees G.reply replies)

/-- That is the value of `f` at the true table, if `f` depends only on what the lookups reveal. -/
theorem run_deduce {l : List (Lookup H.Query)} {f : Table H.Query → α} {G : Table H.Query}
    (h : ∀ G' : Table H.Query, (∀ i, .read i ∈ l → G' i = G i) →
      (∀ y, .invert y ∈ l → ∀ z, G' (.encode z) = y ↔ G (.encode z) = y) → f G' = f G) :
    (deduce l f).run G.reply = f G := by
  have fits := epsilon_spec (p := fun G' : Table H.Query => Agrees G'.reply (l.map fun x => (x, G.reply x)))
    ⟨G, by simp [Agrees]⟩
  rw [deduce, QueryAlg.run_map, run_askAll]
  generalize (epsilon fun G' : Table H.Query => Agrees G'.reply _) = G' at fits
  have same (x) (mem : x ∈ l) (i) : G'.reply x i = G.reply x i := congrFun (fits _ (List.mem_map_of_mem mem)) i
  refine h G' (fun i mem => by simpa [Table.reply, Lookup.Hits] using same _ mem i) fun y mem z => ?_
  simpa [Table.reply, Lookup.Hits, IsEncoding] using congrArg (· ≠ none) (same _ mem (.encode z))

/-- To answer a vote, read its threshold and decode its inputs, count the votes in one's head, and encode the winners. -/
def emulate : H.Query → TableAlg H.Query Answer
  | .encode z => deduce [.read (.encode (π z))] fun G => ⟨G (.encode (π z)), ∅⟩
  | .vote w =>
    (deduce (.read (.vote w) :: w.inputs.toList.map .invert) fun G =>
      (G (.vote w), rule w (w.positions G) (G (.vote w)))).bind fun count =>
    deduce (count.2.toRight.toList.map fun u => .read (.encode u)) fun G =>
      ⟨count.1, count.2.image (Sum.map id fun u => G (.encode u))⟩

theorem run_deduce_count (w : H.Ballot) (G : Table H.Query) :
    (deduce (.read (.vote w) :: w.inputs.toList.map .invert) fun G =>
      (G (.vote w), rule w (w.positions G) (G (.vote w)))).run G.reply =
      (G (.vote w), rule w (w.positions G) (G (.vote w))) :=
  run_deduce fun G' read inverted => by
    rw [read _ List.mem_cons_self, w.positions_congr fun y mem => inverted y (by simpa using mem)]

@[simp] theorem run_emulate (q : H.Query) (G : Table H.Query) : (emulate π rule q).run G.reply = quotient π rule G q := by
  cases q with
  | encode z =>
    rw [emulate, run_deduce, quotient]
    exact fun G' read _ => by rw [read _ List.mem_cons_self]
  | vote w =>
    rw [emulate, QueryAlg.run_bind, run_deduce_count]
    refine run_deduce fun G' read _ => congrArg (Answer.mk _) (Finset.image_congr ?_)
    rintro (a | u) mem
    · rfl
    · exact congrArg Sum.inr (read _ (by simpa using mem))

theorem atMost_emulate (few : ∀ w p τ, (rule w p τ).card ≤ 2 * w.precision) (q : H.Query) :
    (emulate π rule q).AtMost q.weight := by
  cases q with
  | encode z => exact (atMost_askAll _).map _
  | vote w =>
    rw [emulate, deduce, QueryAlg.map, QueryAlg.bind_assoc]
    refine ((atMost_askAll _).bind (n := 2 * w.precision) fun _ => ((atMost_askAll _).map _).mono ?_).mono ?_
    · simpa using Finset.card_toRight_le.trans (few w _ _)
    · simp [Query.weight, Nat.add_assoc]

/-- A few lookups answer a query to the quotient oracle. -/
theorem exists_emulation (few : ∀ w p τ, (rule w p τ).card ≤ 2 * w.precision) (h : H.History) (q : H.Query) :
    ∃ A : TableAlg H.Query Answer, A.AtMost q.weight ∧
      ∀ G : Table H.Query, A.run G.reply = h.override (quotient π rule G) q := by
  unfold History.override
  split_ifs with old
  · exact ⟨.ret old.choose, trivial, fun _ => rfl⟩
  · exact ⟨emulate π rule q, atMost_emulate π rule few q, run_emulate π rule q⟩

/-! ## The lookups behind a run on the real oracle -/

/-- The algorithm `M`, with its queries to the real oracle answered by lookups. -/
def byLookups (M : H.Alg α) : TableAlg H.Query α := M.subst (emulate id Ballot.winners)

variable {M : H.Alg α} {F : Table H.Query}

theorem asked_byLookups :
    (byLookups M).asked F.reply = (M.asked (oracle F)).flatMap fun q => (emulate id Ballot.winners q).asked F.reply := by
  simp [byLookups, oracle_eq_quotient]

theorem length_byLookups_le : ((byLookups M).asked F.reply).length ≤ ((M.asked (oracle F)).map Query.weight).sum := by
  rw [asked_byLookups, List.length_flatMap]
  exact List.sum_le_sum fun q _ => (atMost_emulate id _ Ballot.card_winners_le q).length_le _

theorem atMost_byLookups {q : ℕ} (cost : M.CostsAtMost Query.size q) : (byLookups M).AtMost (3 * q) :=
  QueryAlg.atMost_iff_costsAtMost.2 <| (costsAtMost_weight cost).subst fun i =>
    QueryAlg.atMost_iff_costsAtMost.1 (atMost_emulate id _ Ballot.card_winners_le i)

/-- The lookups read the entry of each query. For a vote, they also invert its inputs and read its winners. -/
theorem mem_asked_byLookups {x : Lookup H.Query} : x ∈ (byLookups M).asked F.reply ↔ ∃ q ∈ M.asked (oracle F),
    x = .read q ∨ ∃ w, q = .vote w ∧
      ((∃ y ∈ w.inputs, .invert y = x) ∨ ∃ z, w.Elects (w.positions F) (F (.vote w)) (.inr z) ∧ .read (.encode z) = x) := by
  rw [asked_byLookups, List.mem_flatMap]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  cases q with
  | encode z => simp [emulate, deduce]
  | vote w =>
    rw [emulate, QueryAlg.asked_bind, run_deduce_count]
    simp [deduce]

theorem mem_strings_trace {y : List Bool} :
    y ∈ History.strings (M.trace (oracle F)) ↔ ∃ q ∈ M.asked (oracle F), y ∈ q.strings (oracle F q) := by
  simp [History.mem_strings, QueryAlg.mem_trace]

/-- An algorithm sees every entry that is read on its behalf. -/
theorem known_of_read {i : H.Query} (read : .read i ∈ (byLookups M).asked F.reply) :
    i ∈ History.known (M.trace (oracle F)) F := by
  obtain ⟨q, asked, ⟨⟨⟩⟩ | ⟨w, rfl, ⟨_, _, ⟨⟩⟩ | ⟨z, wins, ⟨⟩⟩⟩⟩ := mem_asked_byLookups.1 read
  · cases i with
    | encode z => exact mem_strings_trace.2 ⟨_, asked, Finset.mem_singleton_self _⟩
    | vote w => exact ⟨_, QueryAlg.mem_trace.2 ⟨asked, rfl⟩⟩
  · exact mem_strings_trace.2 ⟨_, asked, Finset.mem_union_right _ (mem_encodings_oracle.2 ⟨z, wins, rfl⟩)⟩

/-- Any other entry that it sees is an encoding that it has itself put into a vote. -/
theorem read_or_invert_of_known (proper : F.Proper) {i : H.Query} (known : i ∈ History.known (M.trace (oracle F)) F) :
    .read i ∈ (byLookups M).asked F.reply ∨ IsEncoding i ∧ .invert (F i) ∈ (byLookups M).asked F.reply := by
  obtain z | w := i
  case vote => exact .inl (mem_asked_byLookups.2 ⟨_, (QueryAlg.mem_trace.1 known.choose_spec).1, .inl rfl⟩)
  obtain ⟨z' | w, asked, mem⟩ := mem_strings_trace.1 known
  · obtain rfl : z = z' := encode_injective_of_proper proper (Finset.mem_singleton.1 mem)
    exact .inl (mem_asked_byLookups.2 ⟨_, asked, .inl rfl⟩)
  rcases Finset.mem_union.1 mem with input | output
  · exact .inr ⟨⟨z, rfl⟩, mem_asked_byLookups.2 ⟨_, asked, .inr ⟨w, rfl, .inl ⟨_, input, rfl⟩⟩⟩⟩
  · obtain ⟨z', wins, eq⟩ := mem_encodings_oracle.1 output
    obtain rfl : z' = z := encode_injective_of_proper proper eq
    exact .inl (mem_asked_byLookups.2 ⟨_, asked, .inr ⟨w, rfl, .inr ⟨z', wins, rfl⟩⟩⟩)

/-- So without luck, the entries that an algorithm has seen are the entries that were read on its behalf. -/
theorem readSet_byLookups (proper : F.Proper) {U : Finset H.Query} (unlucky : ¬Lucky U F ((byLookups M).asked F.reply)) :
    readSet U (byLookups M) F = {i | i ∈ U ∧ i ∈ History.known (M.trace (oracle F)) F} := by
  refine Set.ext fun i => and_congr_right fun fresh => ⟨known_of_read, fun known => ?_⟩
  by_contra unread
  obtain ⟨encoding, inverted⟩ := (read_or_invert_of_known proper known).resolve_left unread
  exact unlucky ⟨i, fresh, encoding, guesses_of_notMem inverted unread⟩

end OneWayActions.Hashing
