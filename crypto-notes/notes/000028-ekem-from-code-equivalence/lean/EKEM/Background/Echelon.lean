import EKEM.Definitions.Codes

/-! # The reduced echelon basis

A codeword is determined by its entries at the pivots, and these can be anything. It follows that `echelonBasis` lists a
basis of the code, and that its matrix is in reduced row echelon form. -/

noncomputable section
namespace EKEM
open Finset Module

variable {N : ℕ} {C : Code N} {c c' : Fin N → F} {i j : Fin N}

/-- The first nonzero entry of `c` is at `i`. -/
abbrev Leads (c : Fin N → F) (i : Fin N) : Prop := (Matrix.replicateRow Unit c).IsLeadingEntry () i

theorem Leads.ne_zero (h : Leads c i) : c i ≠ 0 := h.2

theorem Leads.eq_zero (h : Leads c i) (lt : j < i) : c j = 0 := h.1 j lt

theorem Leads.le (h : Leads c i) (hj : c j ≠ 0) : i ≤ j := not_lt.1 (mt h.eq_zero hj)

theorem exists_leads (h : c ≠ 0) : ∃ i, Leads c i := Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 h

theorem mem_pivots : i ∈ pivots C ↔ ∃ c ∈ C, Leads c i := by simp [pivots, Matrix.IsLeadingEntry, and_comm]

theorem eq_zero_of_pivots (hc : c ∈ C) (h : ∀ j ∈ pivots C, c j = 0) : c = 0 := by
  by_contra ne
  obtain ⟨i, hi⟩ := exists_leads ne
  exact hi.ne_zero (h i (mem_pivots.2 ⟨c, hc, hi⟩))

theorem eq_of_pivots (hc : c ∈ C) (hc' : c' ∈ C) (h : ∀ j ∈ pivots C, c j = c' j) : c = c' :=
  sub_eq_zero.1 (eq_zero_of_pivots (C.sub_mem hc hc') fun j hj => sub_eq_zero.2 (h j hj))

theorem exists_of_pivots (C : Code N) (y : Fin N → F) : ∃ c ∈ C, ∀ j ∈ pivots C, c j = y j := by
  suffices ∀ k : ℕ, ∃ c ∈ C, ∀ j ∈ pivots C, j.val < k → c j = y j from
    (this N).imp fun c h => ⟨h.1, fun j hj => h.2 j hj j.2⟩
  intro k
  induction k with
  | zero => exact ⟨0, C.zero_mem, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, agree⟩ := ih
    by_cases h : ∃ i ∈ pivots C, i.val = k
    · obtain ⟨i, hi, rfl⟩ := h
      obtain ⟨d, hd, leads⟩ := mem_pivots.1 hi
      refine ⟨c + ((y i - c i) / d i) • d, C.add_mem hc (C.smul_mem _ hd), fun j hj lt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | eq
      · simp [leads.eq_zero lt, agree j hj lt]
      · simp [Fin.ext eq, leads.ne_zero]
    · exact ⟨c, hc, fun j hj lt => agree j hj (by grind)⟩

theorem echelonRow_spec (C : Code N) (i : Fin N) :
    echelonRow C i ∈ C ∧ ∀ j ∈ pivots C, echelonRow C i j = if j = i then 1 else 0 :=
  Classical.epsilon_spec (exists_of_pivots C fun j => if j = i then 1 else 0)

theorem echelonRow_mem (C : Code N) (i : Fin N) : echelonRow C i ∈ C := (echelonRow_spec C i).1

theorem echelonRow_pivot (i : Fin N) (hj : j ∈ pivots C) : echelonRow C i j = if j = i then 1 else 0 :=
  (echelonRow_spec C i).2 j hj

theorem echelonRow_eq (hc : c ∈ C) (h : ∀ j ∈ pivots C, c j = if j = i then 1 else 0) : echelonRow C i = c :=
  eq_of_pivots (echelonRow_mem C i) hc fun j hj => (echelonRow_pivot i hj).trans (h j hj).symm

theorem echelonRow_of_notMem (hi : i ∉ pivots C) : echelonRow C i = 0 :=
  echelonRow_eq C.zero_mem fun j hj => (ite_eq_right fun h : j = i => hi (h ▸ hj)).symm

theorem sum_echelonRow_pivot (y : Fin N → F) (hj : j ∈ pivots C) : (∑ i, y i • echelonRow C i) j = y j := by
  simp [Finset.sum_apply, echelonRow_pivot _ hj]

theorem sum_echelonRow_mem (C : Code N) (y : Fin N → F) : ∑ i, y i • echelonRow C i ∈ C :=
  C.sum_mem fun i _ => C.smul_mem _ (echelonRow_mem C i)

theorem sum_echelonRow (hc : c ∈ C) : ∑ i, c i • echelonRow C i = c :=
  eq_of_pivots (sum_echelonRow_mem C c) hc fun _ => sum_echelonRow_pivot c

theorem span_echelonRow (C : Code N) : Submodule.span F (Set.range (echelonRow C)) = C :=
  le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 (echelonRow_mem C))) fun _ hc =>
    sum_echelonRow hc ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem card_pivots (C : Code N) : #(pivots C) = finrank F C := by
  let read : C →ₗ[F] pivots C → F := (LinearMap.funLeft F F Subtype.val).comp C.subtype
  have bij : Function.Bijective read := by
    refine ⟨fun c c' h => Subtype.ext (eq_of_pivots c.2 c'.2 fun j hj => congrFun h ⟨j, hj⟩), fun y => ?_⟩
    obtain ⟨c, hc, h⟩ := exists_of_pivots C fun j => if h : j ∈ pivots C then y ⟨j, h⟩ else 0
    exact ⟨⟨c, hc⟩, funext fun j => (h j j.2).trans (dite_eq_left j.2)⟩
  simp [(LinearEquiv.ofBijective read bij).finrank_eq]

theorem leads_echelonRow (hi : i ∈ pivots C) : Leads (echelonRow C i) i := by
  obtain ⟨j, hj⟩ := exists_leads (c := echelonRow C i) fun h => by simpa [h] using echelonRow_pivot i hi
  obtain rfl : j = i := by simpa [echelonRow_pivot i (mem_pivots.2 ⟨_, echelonRow_mem C i, hj⟩)] using hj.ne_zero
  exact hj

/-! ## The list `echelonBasis` deserves its name -/

theorem length_echelonBasis (C : Code N) : (echelonBasis C).length = finrank F C := by
  simp [echelonBasis, card_pivots]

theorem span_echelonBasis (C : Code N) : Submodule.span F {c | c ∈ echelonBasis C} = C := by
  refine le_antisymm (Submodule.span_le.2 fun c hc => ?_) ((span_echelonRow C).ge.trans (Submodule.span_le.2 ?_))
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact echelonRow_mem C i
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ pivots C
    · exact Submodule.subset_span (List.mem_map_of_mem (by simpa using hi))
    · simp [echelonRow_of_notMem hi]

theorem isReducedRowEchelon (C : Code N) : (Matrix.of (echelonBasis C).get).IsReducedRowEchelon := by
  let pivot : Fin (echelonBasis C).length ↪o Fin N := (pivots C).orderEmbOfFin (by simp [echelonBasis])
  have mem (i) : pivot i ∈ pivots C := orderEmbOfFin_mem ..
  have leads (i) := leads_echelonRow (mem i)
  rw [show (echelonBasis C).get = fun i => echelonRow C (pivot i) from funext fun i => List.getElem_map _]
  refine ⟨fun i i' lt j zero => ?_, fun i j h => ?_, fun i i' j lt h => ?_⟩
  · exact (leads i').eq_zero ((not_lt.1 fun h => (leads i).ne_zero (zero _ h)).trans_lt (pivot.strictMono lt))
  · simp [← (leads i).unique h, echelonRow_pivot _ (mem i)]
  · simp [← (leads i').unique h, echelonRow_pivot _ (mem i'), lt.ne']

end EKEM
