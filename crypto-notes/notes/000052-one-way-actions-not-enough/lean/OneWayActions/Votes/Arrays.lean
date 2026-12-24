import OneWayActions.Votes.Quotient
import OneWayActions.Votes.Conditioning

/-!
# A table for the quotient, made from what has been seen

Give the hash of each position that has been seen the true encoding of that position, and make up all other entries. If
nothing unlikely happens, the quotient with this table repeats the real run. This is step (2) in the proof of Lemma 5.5.
-/

noncomputable section
namespace OneWayActions.Hashing.History
open Cryptography Classical

variable {H : Hashing} (h : H.History) (V : Finset H.Query) (π : H.Position → H.Position) (F G : Table H.Query)

/-- A table for the quotient by `π`. It has the strings of `F` that occur in the history, at the hashes of their positions,
and the strings of `G` everywhere else. This is the paper's array `Γ`. -/
def array : Table H.Query := paste (Query.map π) {i | i ∈ V ∧ i ∈ h.known F} F G

/-- The entries of the array that are made up. -/
def madeUp : Finset H.Query := V.filter fun u => ∀ i ∈ V, i ∈ h.known F → i.map π ≠ u

/-- If `G` is a fresh table, then the entries that are made up are fresh, and the others are fixed. -/
theorem redraw_map_array :
    (redraw V blank).map (h.array V π F) = redraw (h.madeUp V π F) (h.array V π F blank) := by
  refine redraw_map_eq (Finset.filter_subset _ _) _ (fun G u mem => ?_) fun G same u old => ?_
  · exact paste_of_forall_ne F G fun i hi => (Finset.mem_filter.1 mem).2 i hi.1 hi.2
  · exact paste_congr fun missed => same u fun mem => old (Finset.mem_filter.2 ⟨mem, fun i hi known => missed i ⟨hi, known⟩⟩)

variable {h V π F G} {q Q B : ℕ}

/-- A hash function that is injective on the small tables permutes them, so none of their entries is made up. -/
theorem Ready.small_notMem_madeUp (ready : h.Ready F q Q B) (arena : IsArena V q) (length : ∀ z, H.length (π z) = H.length z)
    (inj : Set.InjOn (Query.map π) (h.known F)) : ∀ u ∈ H.small Q, .encode u ∉ h.madeUp V π F := fun u small mem => by
  obtain ⟨inside, missed⟩ := Finset.mem_filter.1 mem
  let s := (H.small Q).filter (H.length · ≤ q)
  have known (z) (hz : z ∈ s) : .encode z ∈ h.known F := ready.small z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  obtain ⟨z, hz, rfl⟩ := Finset.surj_on_of_inj_on_of_card_le (s := s) (t := s) (fun z _ => π z)
    (fun z hz => by simpa [s, mem_small, length] using hz)
    (fun z z' hz hz' eq => Query.encode.inj (inj (known z hz) (known z' hz') (congrArg Query.encode eq))) le_rfl
    u (Finset.mem_filter.2 ⟨small, arena.size_le _ inside⟩)
  exact missed _ (arena.encode_mem z (Finset.mem_filter.1 hz).2) (known z hz) rfl

/-- An entry is hashed to an entry that is made up, unless it collides with a known one. -/
theorem map_mem_madeUp (arena : IsArena V q) (length : ∀ z, H.length (π z) = H.length z) {i : H.Query} (inside : i ∈ V)
    (apart : ∀ j ∈ h.known F, j.map π ≠ i.map π) : i.map π ∈ h.madeUp V π F := by
  refine Finset.mem_filter.2 ⟨?_, fun j _ => apart j⟩
  cases i with
  | encode z => exact arena.encode_mem _ ((length z).trans_le (arena.size_le _ inside))
  | vote w => exact inside

variable (h V π F G q) in
/-- Nothing unlikely has happened: the hashes of the positions that were seen are distinct, and no encoding that is made up
has been seen. -/
structure Clean : Prop where
  proper : F.Proper
  valid : G.Valid
  arena : IsArena V q
  injective : Set.InjOn (Query.map π) (h.known F)
  unseen : ∀ u, .encode u ∈ h.madeUp V π F → G (.encode u) ∉ h.strings

theorem Clean.array_encode (clean : h.Clean V π F G q) {z : H.Position} (seen : F (.encode z) ∈ h.strings)
    (short : H.length z ≤ q) : h.array V π F G (.encode (π z)) = F (.encode z) :=
  paste_apply (i := Query.encode z) (clean.injective.mono fun _ hi => hi.2) F G ⟨clean.arena.encode_mem z short, seen⟩

/-- In the array, a string that has been seen stands for the hash of its true position. -/
theorem Clean.decode_array (clean : h.Clean V π F G q) {y : List Bool} (seen : y ∈ h.strings) (short : y.length ≤ q) :
    decode (h.array V π F G) y = (decode F y).map π := by
  cases found : decode (h.array V π F G) y with
  | none =>
    rw [(decode_eq_none (F := F)).2, Option.map_none]
    rintro z rfl
    exact decode_eq_none.1 found (π z) (clean.array_encode seen ((clean.proper.valid (.encode z)).ge.trans short))
  | some u =>
    have eq := eq_of_decode_eq_some found
    by_cases pasted : ∃ i ∈ {i | i ∈ V ∧ i ∈ h.known F}, i.map π = .encode u
    · obtain ⟨z | w, hi, ⟨⟩⟩ := pasted
      rw [clean.array_encode hi.2 (clean.arena.size_le _ hi.1)] at eq
      rw [(decode_eq_some clean.proper).2 eq, Option.map_some]
    · obtain rfl : G (.encode u) = y := (paste_of_forall_ne F G fun i hi eq => pasted ⟨i, hi, eq⟩).symm.trans eq
      exact absurd seen (clean.unseen u (Finset.mem_filter.2 ⟨clean.arena.encode_mem u
        ((clean.valid (.encode u)).ge.trans short), fun i hi known eq => pasted ⟨i, ⟨hi, known⟩, eq⟩⟩))

/-- The quotient gives the true answer to a query in the history, provided that its vote, if it is one, is called right. -/
theorem Clean.quotient_eq (clean : h.Clean V π F G q) {rule : H.Rule} {i : H.Query} (inside : i ∈ V)
    (asked : (i, oracle F i) ∈ h) (right : ∀ w, i = .vote w → rule w (fun y => (w.positions F y).map π) (F (.vote w)) =
      (w.winners (w.positions F) (F (.vote w))).image (Sum.map id π)) :
    quotient π rule (h.array V π F G) i = oracle F i := by
  have seen {y} (hy : y ∈ i.strings (oracle F i)) : y ∈ h.strings := mem_strings.2 ⟨_, _, asked, hy⟩
  have size := clean.arena.size_le i inside
  cases i with
  | encode z => exact congrArg (Answer.mk · ∅) (clean.array_encode (seen (Finset.mem_singleton_self _)) size)
  | vote w =>
    have threshold : h.array V π F G (.vote w) = F (.vote w) :=
      paste_apply (i := Query.vote w) (clean.injective.mono fun _ hi => hi.2) F G ⟨inside, _, asked⟩
    have inputs : w.positions (h.array V π F G) = fun y => (w.positions F y).map π := funext fun y => by
      simp only [Ballot.positions]
      split_ifs with input
      · exact clean.decode_array (seen (Finset.mem_union_left _ input)) ((w.length_le_size input).trans size)
      · rfl
    simp only [quotient, oracle, threshold, inputs, right w rfl, Finset.image_image, Answer.mk.injEq, true_and]
    refine Finset.image_congr ?_
    rintro (a | z) mem
    · rfl
    · have wins := (w.mem_winners _ _).1 mem
      exact congrArg Sum.inr (clean.array_encode (seen (Finset.mem_union_right _ (mem_encodings_oracle.2 ⟨z, wins, rfl⟩)))
        ((wins.1 z rfl).trans size))

/-- The array of a longer history is that of the shorter one, with the new entries pasted in. -/
theorem array_append {t : H.History} {F₀ : Table H.Query} (same : h.Same F₀ F)
    (inj : Set.InjOn (Query.map π) ((h ++ t).known F)) : (h ++ t).array V π F G =
      paste (Query.map π) {i | i ∈ h.unknown V F₀ ∧ i ∈ t.known F} F (h.array V π F₀ G) := by
  simp only [array]
  rw [known_append, same.known_eq] at inj ⊢
  funext u
  by_cases pasted : ∃ i ∈ {i | i ∈ V ∧ i ∈ h.known F₀ ∪ t.known F}, i.map π = u
  · obtain ⟨i, hi, rfl⟩ := pasted
    rw [paste_apply (inj.mono fun _ hj => hj.2) F G hi]
    by_cases old : i ∈ h.known F₀
    · rw [paste_of_forall_ne _ _ fun j hj eq => (mem_unknown.1 hj.1).2 (inj (.inr hj.2) hi.2 eq ▸ old),
        paste_apply (K := {i | i ∈ V ∧ i ∈ h.known F₀}) (inj.mono fun _ hj => .inl hj.2) F₀ G ⟨hi.1, old⟩, same i (.inl old)]
    · exact (paste_apply (K := {i | i ∈ h.unknown V F₀ ∧ i ∈ t.known F}) (inj.mono fun _ hj => .inr hj.2) F _
        ⟨mem_unknown.2 ⟨hi.1, old⟩, hi.2.resolve_left old⟩).symm
  · rw [paste_of_forall_ne F G fun i hi eq => pasted ⟨i, hi, eq⟩,
      paste_of_forall_ne F _ fun i hi eq => pasted ⟨i, ⟨(mem_unknown.1 hi.1).1, .inr hi.2⟩, eq⟩,
      paste_of_forall_ne F₀ G fun i hi eq => pasted ⟨i, ⟨hi.1, .inl hi.2⟩, eq⟩]

end OneWayActions.Hashing.History
