import QuantumIdealCipher.Oracles.Query.Naming

/-! # On formal variables, the circuit keeps exactly the held entries

If the entry at the query point is not held, its answer is free, and we give that name to the spare words of the first
empty cell. If it is held, its answer fails the uniformity test. So decompression leads to the same state in both cases.
Running it backwards, with the new content of the response register, leads to the table of the entries that are held
afterwards. This takes the place of Lemma 9.11. -/

noncomputable section
namespace QuantumIdealCipher.Query
open Classical Submodule
variable {σ : Shape} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {K U : Submodule F2 V} {z : Point σ V}
  {y : σ.Block V} {T : Table σ s V} {spot : Spot s}

/-! ## Decompression -/

/-- As the answer at `z`, the output words at the spot are independent of `U` and of the entries of the table. -/
def FreeAnswer (U : Submodule F2 V) (z : Point σ V) (T : Table σ s V) (spot : Spot s) : Prop :=
  ∀ l, Free U (insert (z.entry (T.output spot.1)) T.content) (z.entry (T.output spot.1)) (σ.answered z.back l)

/-- A free answer may serve as the name of the spare words. -/
theorem known_during (h : T.Ready z spot) (free : FreeAnswer (withPort K z y) z T spot) :
    (Sketch.atPort z y T.sketch).known K = (during z y T spot none).known K := by
  rw [atPort_sketch h.filled]
  refine Prod.ext rfl (knowledge_eq_of_names fun w => ?_)
  by_cases atSpot : ∃ l, w = .inr (spot.1, σ.answered false l)
  · obtain ⟨l, rfl⟩ := atSpot
    exact .inr ⟨ite_eq_left ⟨le_rfl, l, rfl⟩, passes_of_free h (free l)⟩
  refine .inl (if_congr ?_ rfl rfl)
  rcases w with w | ⟨i, p⟩
  · rfl
  refine and_congr_left fun ⟨l, output⟩ => ?_
  have elsewhere : i.val ≠ spot.1 := fun same => atSpot ⟨l, by rw [← output, ← Fin.ext same]⟩
  show spot.1.val ≤ i ↔ spot.1.val + 1 ≤ i
  omega

/-- Decompression takes the entry out of the table if it is there, and otherwise makes it from spare words. -/
theorem decompress_moves (h : T.Ready z spot) {found : Bool}
    (free : found = false ↔ FreeAnswer (withPort K z y) z T spot) :
    (decompress σ s).Moves K (.atPort z y (restored z T (some (spot, found))).sketch)
      (during z y T spot (some (spot, true))) := by
  have looks : TestCircuit.Moves [look σ s] K (.atPort z y (restored z T (some (spot, found))).sketch)
      (during z y (restored z T (some (spot, found))) spot (some (spot, found))) := by
    cases found
    · exact (look_moves h.filled.occupied (Nat.le_succ _) h.finds).congr (known_during h (free.1 rfl)) rfl
    · rw [restored, atPort_sketch h.filled_put]
      exact look_moves h.filled_put.occupied le_rfl h.finds_put
  have tests : TestCircuit.Moves [test σ s] K (during z y T spot (some (spot, found)))
      (during z y T spot (some (spot, true))) := by
    refine Prod.ext ((next_test _ _ _ _ _).trans ?_) rfl
    refine congrArg (fun b => ((z.back, z.tag), T.1, some (spot, b))) ?_
    cases found
    · exact ite_eq_left fun l => passes_of_free h (free.1 rfl l)
    · exact ite_eq_right fun passes => nomatch free.2 fun l => free_of_passes h (passes l)
  exact looks.append ((restore_moves found).inv.append tests)

/-! ## The held entries, with the entry at the query point taken out -/

/-- The table `T` has the entries held while `U` is known, except for the one at `z`. -/
structure TakenOut (O : Oracle σ V) (U : Submodule F2 V) (z : Point σ V) (T : Table σ s V) (spot : Spot s) : Prop where
  ready : T.Ready z spot
  /-- The answer at `z` is in the first empty cell. -/
  answer : T.output spot.1 = O.answer z
  content : insert (O.entryAt z) (O.held U) = insert (O.entryAt z) ↑T.content

/-- The table with the entry at `z` put back, if it is held. -/
def putBack (O : Oracle σ V) (U : Submodule F2 V) (z : Point σ V) (T : Table σ s V) (spot : Spot s) :
    Sketch (Hidden σ s) (Cells σ s) V :=
  (restored z T (some (spot, O.entryAt z ∈ O.held U))).sketch

variable {O : Oracle σ V} {r : Sketch (Hidden σ s) (Cells σ s) V}

omit [Module F2 V] in
theorem sketch_shift {i : Fin s} (empty : T.1.1 i = none) (g : σ.Block V) : (T.shift i g).sketch = T.sketch := by
  refine Prod.ext rfl (funext fun c => if_ctx_congr Iff.rfl (fun _ => rfl) fun named => congrArg some ?_)
  refine add_eq_left.2 (Finset.sum_eq_zero fun l _ => ite_eq_right ?_)
  rintro rfl
  exact named ⟨empty, l, rfl⟩

theorem exists_takenOut (shows : r.Shows (O.held U)) (room : (O.held U).ncard < s) (z : Point σ V) :
    ∃ (T : Table σ s V) (spot : Spot s), TakenOut O U z T spot ∧ r = putBack O U z T spot := by
  obtain ⟨T, k, filled, content, rfl⟩ := Sketch.shows_iff.1 shows
  have only (e) (he : e ∈ T.content) : e.Matches z ↔ e = O.entryAt z :=
    ⟨O.eq_entryAt (O.held_subset_entries (content.le he)), fun same => same ▸ O.entryAt_matches z⟩
  by_cases held : O.entryAt z ∈ O.held U
  · obtain ⟨T, spot, ready, rfl⟩ := filled.exists_put (content.ge held) only
    have entry := (only _ (ready.content_put ▸ Finset.mem_insert_self _ _)).1 (z.entry_matches _)
    refine ⟨T, spot, ⟨ready, z.entry_injective entry, ?_⟩, ?_⟩
    · simp [← content, ready.content_put, entry]
    · rw [putBack, decide_eq_true held, restored]
  · rw [← content, Set.ncard_coe_finset, filled.card_content] at room
    have ready := filled.ready (z := z) room fun e he hz => held (content.le ((only e he).1 hz ▸ he))
    refine ⟨_, _, ⟨ready.shift (O.answer z - T.output ⟨k, room⟩), ?_, ?_⟩, ?_⟩
    · simp [Table.output_shift]
    · rw [ready.content_shift, content]
    · rw [putBack, decide_eq_false held]
      exact (sketch_shift (filled.occupied.eq_none.2 le_rfl) _).symm

theorem TakenOut.shows (h : TakenOut O U z T spot) : (putBack O U z T spot).Shows (O.held U) := by
  by_cases held : O.entryAt z ∈ O.held U
  · rw [putBack, decide_eq_true held]
    refine Sketch.shows_iff.2 ⟨_, _, h.ready.filled_put, ?_, rfl⟩
    rw [h.ready.content_put, h.answer, Finset.coe_insert, ← Oracle.entryAt, ← h.content, Set.insert_eq_of_mem held]
  · rw [putBack, decide_eq_false held]
    refine Sketch.shows_iff.2 ⟨_, _, h.ready.filled, Set.ext fun e => ?_, rfl⟩
    obtain rfl | other := eq_or_ne e (O.entryAt z)
    · exact iff_of_false (h.ready.notMem _) held
    · simpa [other] using Set.ext_iff.1 h.content.symm e

theorem TakenOut.decompress_moves (h : TakenOut O (withPort K z y) z T spot) :
    (decompress σ s).Moves K (.atPort z y (putBack O (withPort K z y) z T spot))
      (during z y T spot (some (spot, true))) := by
  have finite : (O.held (withPort K z y)).Finite := h.shows.finite
  refine Query.decompress_moves h.ready ?_
  rw [FreeAnswer, h.answer, ← Oracle.entryAt, ← h.content, decide_eq_false_iff_not]
  refine ⟨O.free_answer (withPort_le.1 le_rfl).2.1 finite, fun free held => ?_⟩
  exact O.reduced_held _ _ held ⟨z.back, fun l => (free l).mono le_rfl (Set.subset_insert _ _)⟩

/-! ## The whole query -/

/-- Together with the answer, the same words are known before and after it is added to the response. -/
theorem learn_withPort (O : Oracle σ V) : O.learn (withPort K z (y + O.answer z)) z = O.learn (withPort K z y) z := by
  refine eq_of_forall_ge_iff fun U => ?_
  simp only [Oracle.learn, sup_le_iff, withPort_le, span_le, Set.range_subset_iff]
  exact and_congr_left fun answer => by simp only [Pi.add_apply, U.add_mem_iff_left (answer _)]

/-- **A query on formal variables.** The table holds the held entries before the query and after it. -/
theorem circuit_moves (pos : 0 < σ.width) (O : Oracle σ V) (shows : r.Shows (O.held (withPort K z y)))
    (room : (O.held (withPort K z y)).ncard < s) :
    ∃ r' : Sketch (Hidden σ s) (Cells σ s) V, r'.Shows (O.held (withPort K z (y + O.answer z))) ∧
      (O.held (withPort K z (y + O.answer z))).ncard ≤ (O.held (withPort K z y)).ncard + 1 ∧
      (circuit σ s).Moves K (.atPort z y r) (.atPort z (y + O.answer z) r') := by
  have known (y) : z.In (withPort K z y) := (withPort_le.1 le_rfl).2.1
  have same : insert (O.entryAt z) (O.held (withPort K z (y + O.answer z))) =
      insert (O.entryAt z) (O.held (withPort K z y)) := by
    rw [← O.held_learn pos (known _), learn_withPort, O.held_learn pos (known _)]
  obtain ⟨T, spot, before, rfl⟩ := exists_takenOut shows room z
  have after : TakenOut O (withPort K z (y + O.answer z)) z T spot :=
    ⟨before.ready, before.answer, same.trans before.content⟩
  have adds := add_moves (K := K) (z := z) (y := y) (T := T) (spot := spot)
  rw [before.answer] at adds
  refine ⟨_, after.shows, ?_, (before.decompress_moves.append adds).append after.decompress_moves.inv⟩
  exact (Set.ncard_le_ncard (same ▸ Set.subset_insert _ _) (shows.finite.insert _)).trans (Set.ncard_insert_le _ _)

end QuantumIdealCipher.Query
