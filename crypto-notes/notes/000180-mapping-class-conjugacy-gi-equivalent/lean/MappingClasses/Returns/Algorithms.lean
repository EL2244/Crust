import MappingClasses.Returns.LastShared
import MappingClasses.Returns.FirstOccurrences
import MappingClasses.Frames.Crossings

/-!
# Computing closest returns

Two arcs can have exponentially many closest returns, so we cannot list them. We find the three kinds that matter: the
first return, a return that survives when both arcs are moved, and the returns at which a spiral ends. For the last two
we change to a triangulation in which the transversal is an edge.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

/-- One can find the first crossing of an arc with a simple arc. -/
theorem canFind_isFirst :
    CanFind (fun ((T, p, r, s) : Triangulation × Cusp × Cusp × Cusp) => T.IsArc (p, s) ∧ (T.meets p r s).Nonempty)
      fun (T, p, r, s) (u : Lift) => T.IsFirst p r s u.1 := by
  classical
  refine ⟨fun (T, p, r, s) => toLift <|
    let w := canFind_firstCrossed.run (T, [(p, s)], p, r)
    carry (p, s) (if T.SameArc (p, s) w then w else (w.2, w.1)), by polytime, ?_⟩
  rintro ⟨T, p, r, s⟩ ⟨hs, _, crosses⟩
  have lift {v} (hv : v ∈ T.deck) : (v p, v s) ∈ T.arcs {a | a ∈ [(p, s)]} :=
    ⟨(p, s), List.mem_cons_self, .inl (sameArc_smul hv _)⟩
  have first := canFind_firstCrossed.spec (T, [(p, s)], p, r)
    ⟨by simpa using hs.isArcSystem, fun h => h (lift crosses.1) crosses.2⟩
  dsimp only at first ⊢
  generalize canFind_firstCrossed.run _ = w at first ⊢
  obtain ⟨u, hu, eq, ends⟩ : ∃ u ∈ T.deck, carry (p, s) (if T.SameArc (p, s) w then w else (w.2, w.1)) = u ∧
      (u p = w.1 ∧ u s = w.2 ∨ u s = w.1 ∧ u p = w.2) := by
    split_ifs with same
    · obtain ⟨u, hu, ends⟩ := same
      exact ⟨u, hu, carry_eq (deck_le_modular hu) hs.ne ends.1 ends.2, .inl ends⟩
    · obtain ⟨u, hu, ends⟩ : T.SameArc (s, p) w := by simpa [arcs, same] using first.mem
      exact ⟨u, hu, carry_eq (deck_le_modular hu) hs.ne ends.2 ends.1, .inr ends⟩
  rw [eq, coe_toLift (deck_le_lifts hu)]
  exact first.isFirst lift hu ends

/-- One can find a list that contains the last return that `r` shares with another chord. -/
theorem canFind_lastShared :
    CanFind (fun ((T, p, r, s, _) : Triangulation × Cusp × Cusp × Cusp × Cusp) => T.IsArc (p, r) ∧ T.IsArc (p, s))
      fun (T, p, r, s, y) (L : List Lift) => ∀ u : Lift, T.IsLastShared p r s y u.1 → u ∈ L := by
  refine ⟨fun (T, p, r, s, y) =>
    let (T', φ) := canFind_frame.run (T, [(p, s)])
    (T'.lastShared (φ.1 p) (φ.1 r) (φ.1 s) (φ.1 y)).map (φ⁻¹ * · * φ), by polytime, ?_⟩
  rintro ⟨T, p, r, s, y⟩ ⟨hr, hs⟩ u last
  have frame := canFind_frame.spec (T, [(p, s)]) (by simpa using hs.isArcSystem)
  dsimp only at frame ⊢
  generalize canFind_frame.run _ = F at frame ⊢
  refine List.mem_map.2 ⟨F.2 * u * F.2⁻¹, ?_, by simp [mul_assoc]⟩
  rw [← toLift_coe (F.2 * u * F.2⁻¹)]
  exact (last.conj frame.1).mem_lastShared (hr.map frame.1) (frame.2 _ List.mem_cons_self)

/-- **For four simple arcs, one can find a common return** if there is one. -/
theorem canFind_commonReturn :
    CanFind (fun ((T, p, r₀, r₁, s₀, s₁) : Triangulation × Cusp × Cusp × Cusp × Cusp × Cusp) =>
        T.IsArc (p, r₀) ∧ T.IsArc (p, r₁) ∧ T.IsArc (p, s₀) ∧ T.IsArc (p, s₁))
      fun (T, p, r₀, r₁, s₀, s₁) (o : Option Lift) =>
        (o = none → ∀ u, ¬ T.IsCommonReturn p r₀ r₁ s₀ s₁ u) ∧
          ∀ u, o = some u → T.IsCommonReturn p r₀ r₁ s₀ s₁ u.1 := by
  classical
  refine ⟨fun (T, p, r₀, r₁, s₀, s₁) =>
    (canFind_lastShared.run (T, p, r₀, s₀, r₁)).find? fun u => T.IsCommonReturn p r₀ r₁ s₀ s₁ u.1, ?_, ?_⟩
  · simp only [IsCommonReturn, returns, mem_meets, Set.mem_ofPred_eq]
    polytime
  rintro ⟨T, p, r₀, r₁, s₀, s₁⟩ ⟨hr₀, hr₁, hs₀, -⟩
  refine ⟨fun none v common => ?_, fun u found => by simpa using List.find?_some found⟩
  obtain ⟨u, last⟩ := exists_isLastShared hr₀ common.1.1 common.2.2.1.1
  exact List.find?_eq_none.1 none ⟨u, deck_le_lifts last.mem.1⟩
    (canFind_lastShared.spec (T, p, r₀, s₀, r₁) ⟨hr₀, hs₀⟩ _ last)
    (decide_eq_true (last.isCommonReturn hr₀ hr₁ hs₀ common))

/-- One can list chords that leave `r` at polynomially many places, so that wherever `r` takes a new route between two
crossings, one of them leaves it on the way. -/
theorem canFind_turnoffs : CanFind (fun ((T, p, _, s) : Triangulation × Cusp × Cusp × Cusp) => T.IsArc (p, s))
    fun (T, p, r, s) (Y : List Cusp) => ∀ u ∈ T.meets p r s, ∀ v ∈ T.meets p r s, ¬ Before p s v u →
      T.Repeats p r s u v ∨ ∃ y ∈ Y, u ∈ T.meets p y s ∧ v ∉ T.meets p y s := by
  refine ⟨fun (T, p, r, s) =>
    let (T', φ) := canFind_frame.run (T, [(p, s)])
    (T'.cuttingSequence (φ.1 p) (φ.1 r)).seams.map fun k => φ.1⁻¹ (turnoff (φ.1 p) (φ.1 r) (k.val - 1)),
    by polytime, ?_⟩
  rintro ⟨T, p, r, s⟩ hs u hu v hv later
  have frame := canFind_frame.spec (T, [(p, s)]) (by simpa using IsArc.isArcSystem hs)
  dsimp only at frame ⊢
  generalize canFind_frame.run _ = F at frame ⊢
  obtain ⟨T', φ, _⟩ := F
  obtain ⟨hφ : IsLift T T' φ, edge⟩ := frame
  obtain ⟨i, hi⟩ := exists_meetsAt (edge _ List.mem_cons_self) (hφ.conj_mem_meets.2 hu)
  obtain ⟨j, hj⟩ := exists_meetsAt (edge _ List.mem_cons_self) (hφ.conj_mem_meets.2 hv)
  dsimp only at hi hj ⊢
  have du := hφ.conj_mem hu.1
  have dv := hφ.conj_mem hv.1
  have lt : i < j := lt_of_not_ge fun le => later (hφ.before_conj.1 ((hj.before_iff hi dv du).2 le))
  obtain ⟨k, hk, across⟩ | ⟨i', early, same⟩ :=
    (T'.cuttingSequence (φ p) (φ r)).exists_seam_or_earlier lt (by simpa [toList_cuttingSequence] using hj.lt)
  · refine .inr ⟨_, List.mem_map_of_mem hk, ?_⟩
    have crossed : k.val - 1 < weight (φ p) (φ r) := lt_of_le_of_lt (by omega) hj.lt
    rw [← hφ.conj_mem_meets, ← hφ.conj_mem_meets, Perm.coe_inv, apply_symm_apply, hi.mem_meets_turnoff du crossed,
      hj.mem_meets_turnoff dv crossed]
    omega
  · obtain ⟨c, d, copy, hc, hd⟩ := hi.exists_copy hj du dv lt.le early same
    have repeats : T'.Repeats _ _ _ _ _ := ⟨c, d, copy, by rw [hi.before_iff hc du copy.hc.1]; omega,
      by rw [hj.before_iff hd dv copy.hd.1]; omega⟩
    exact .inl (by simpa [mul_assoc] using repeats.conj hφ.inv)

/-- One can find a list that contains every return from which `r` takes a new route to the next return. -/
theorem canFind_departures :
    CanFind (fun ((T, p, r, s) : Triangulation × Cusp × Cusp × Cusp) => T.IsArc (p, r) ∧ T.IsArc (p, s))
      fun (T, p, r, s) (L : List Lift) =>
        ∀ (u : Lift) v, T.Consecutive p r s u.1 v → u ∉ L → T.Repeats p r s u.1 v := by
  refine ⟨fun (T, p, r, s) =>
    (canFind_turnoffs.run (T, p, r, s)).flatMap fun y => canFind_lastShared.run (T, p, r, s, y), by polytime, ?_⟩
  rintro ⟨T, p, r, s⟩ ⟨hr, hs⟩ u v next unlisted
  refine (canFind_turnoffs.spec (T, p, r, s) hs _ next.left.1 _ next.right.1 next.not_before).resolve_right ?_
  exact fun ⟨y, hy, hu, hv⟩ => unlisted (List.mem_flatMap.2
    ⟨y, hy, canFind_lastShared.spec (T, p, r, s, y) ⟨hr, hs⟩ u (next.isLastShared hr hs hu hv)⟩)

/-- There can be exponentially many returns, but **one can find a list that contains the ends of all spirals.** -/
theorem canFind_spiralEnds :
    CanFind (fun ((T, p, r, s) : Triangulation × Cusp × Cusp × Cusp) => T.IsArc (p, r) ∧ T.IsArc (p, s))
      fun (T, p, r, s) (L : List Lift) => ∀ v, T.EndsSpiral p r s v → ∃ v' ∈ L, v'.1 = v := by
  refine ⟨fun (T, p, r, s) => canFind_departures.run (T, p, r, s) ++ (canFind_departures.run (T, p, s, r)).map (·⁻¹),
    by polytime, ?_⟩
  rintro ⟨T, p, r, s⟩ ⟨hr, hs⟩ v ⟨u, w, first, second, ne⟩
  let v' : Lift := ⟨v, deck_le_lifts first.right.1.1⟩
  refine ⟨v', by_contra fun unlisted => ne (first.step_eq second hr hs ?_ ?_), rfl⟩
  · exact canFind_departures.spec (T, p, s, r) ⟨hs, hr⟩ v'⁻¹ _ (first.inv hr hs)
      fun h => unlisted (List.mem_append_right _ (List.mem_map.2 ⟨_, h, inv_inv _⟩))
  · exact canFind_departures.spec (T, p, r, s) ⟨hr, hs⟩ v' _ second fun h => unlisted (List.mem_append_left _ h)

end MappingClasses
