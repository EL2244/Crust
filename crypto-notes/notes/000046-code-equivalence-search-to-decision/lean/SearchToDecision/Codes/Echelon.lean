import SearchToDecision.Codes.Generators

/-!
# Every code has a generator matrix in reduced row echelon form

Its pivots are the positions at which some codeword has its first nonzero entry.
-/

noncomputable section
namespace SearchToDecision
open Matrix LinearCode
open Fintype (card)

variable {F : Type} [Field F] {n k : ℕ} {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F} {pivot : Fin k → Fin n}

/-! ## Pivots -/

/-- A matrix of full rank in reduced row echelon form has a pivot in every row. The pivots increase, their columns form an
identity matrix, and each row is zero to the left of its pivot. -/
theorem exists_pivots (hG : G.IsReducedRowEchelon) (full : G.rank = k) :
    ∃ pivot : Fin k → Fin n, StrictMono pivot ∧ G.submatrix id pivot = 1 ∧ ∀ i, ∀ j < pivot i, G i j = 0 := by
  have independent : LinearIndependent F G.row := rank_eq_card_height_iff_linearIndependent.1 (by simpa using full)
  choose pivot leading using fun i => row_ne_zero_iff_exists_isLeadingEntry.1 (independent.ne_zero i)
  refine ⟨pivot, fun i i' lt => not_le.1 fun le => ?_, Matrix.ext fun i i' => ?_, fun i => (leading i).1⟩
  · exact (leading i').2 (hG.isRowEchelon lt fun j hj => (leading i).1 j (hj.trans_le le))
  · obtain rfl | ne := eq_or_ne i i'
    · exact (hG.eq_one (leading i)).trans (one_apply_eq i).symm
    · exact (hG.eq_zero_of_ne_of_isLeadingEntry ne (leading i')).trans (one_apply_ne ne).symm

/-- Conversely, a matrix with such pivots is in reduced row echelon form. -/
theorem isReducedRowEchelon_of_pivots (increasing : StrictMono pivot) (identity : G.submatrix id pivot = 1)
    (before : ∀ i, ∀ j < pivot i, G i j = 0) : G.IsReducedRowEchelon := by
  have atPivot (i i' : Fin k) : G i (pivot i') = if i = i' then 1 else 0 := congrFun₂ identity i i'
  have leading (i : Fin k) : G.IsLeadingEntry i (pivot i) := ⟨before i, by simp [atPivot]⟩
  refine ⟨fun i i' lt j zero => before i' j ?_, fun i j hj => ?_, fun i i' j lt hj => ?_⟩
  · exact (not_lt.1 fun earlier => (leading i).2 (zero _ earlier)).trans_lt (increasing lt)
  · rw [hj.unique (leading i), atPivot, ite_eq_left rfl]
  · rw [hj.unique (leading i'), atPivot, ite_eq_right lt.ne]

/-! ## The echelon form of a code -/

/-- Some word of `C` has its first nonzero entry at `j`. -/
def IsLeading (C : LinearCode F (Fin n)) (j : Fin n) : Prop := ∃ c ∈ C, c j ≠ 0 ∧ ∀ l < j, c l = 0

theorem exists_isLeading_le {c : Fin n → F} (mem : c ∈ C) {j : Fin n} (nonzero : c j ≠ 0) : ∃ l ≤ j, IsLeading C l ∧ c l ≠ 0 := by
  obtain ⟨l, hl, least⟩ := Set.exists_min_image {l | c l ≠ 0} id (Set.toFinite _) ⟨j, nonzero⟩
  exact ⟨l, least j nonzero, ⟨c, mem, hl, fun l' earlier => by_contra fun h => not_le.2 earlier (least l' h)⟩, hl⟩

theorem exists_reducedEchelon (dimension : dim C = k) :
    ∃ G : Matrix (Fin k) (Fin n) F, G.IsReducedRowEchelon ∧ ofGenerator G = C := by
  classical
  obtain ⟨m, pivot, increasing, pivots⟩ :
      ∃ (m : ℕ) (pivot : Fin m → Fin n), StrictMono pivot ∧ ∀ j, IsLeading C j ↔ j ∈ Set.range pivot :=
    ⟨_, _, ((Finset.univ.filter (IsLeading C)).orderEmbOfFin rfl).strictMono, by rw [Finset.range_orderEmbOfFin]; simp⟩
  -- One word for each pivot. On the pivots they form a triangular matrix, which we invert.
  choose W mem lead before using fun i => (pivots (pivot i)).2 ⟨i, rfl⟩
  have triangular : ((of W).submatrix id pivot).rank = card (Fin m) :=
    le_antisymm (rank_le_card_width _) (card_le_rank_of_triangular id id id lead fun i j ne nonzero =>
      lt_of_le_of_ne (not_lt.1 fun lt => nonzero (before i _ (increasing lt))) ne)
  obtain ⟨G, inside, identity⟩ : ∃ G : Matrix (Fin m) (Fin n) F, ofGenerator G ≤ C ∧ G.submatrix id pivot = 1 := by
    obtain ⟨V, inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1 triangular
    exact ⟨V * of W, (ofGenerator_le_iff_exists_mul.2 ⟨V, rfl⟩).trans (ofGenerator_le.2 mem), inverse⟩
  have atPivot (x : Fin m → F) (i : Fin m) : (x ᵥ* G) (pivot i) = x i := by
    change (x ᵥ* G.submatrix id pivot) i = x i
    rw [identity, vecMul_one]
  -- A codeword that vanishes on the pivots is zero.
  have spans : ofGenerator G = C := by
    refine le_antisymm inside fun c hc => mem_ofGenerator.2 ⟨fun i => c (pivot i), funext fun j => by_contra fun differ => ?_⟩
    obtain ⟨l, -, leading, nonzero⟩ := exists_isLeading_le (C.sub_mem (inside (mem_ofGenerator.2 ⟨fun i => c (pivot i), rfl⟩)) hc)
      (j := j) (sub_ne_zero.2 differ)
    obtain ⟨i, rfl⟩ := (pivots l).1 leading
    exact nonzero (sub_eq_zero.2 (atPivot _ i))
  obtain rfl : m = k := by
    rw [← dimension, ← spans, dim_ofGenerator fun x zero => funext fun i => by rw [← atPivot x, zero]; rfl, Fintype.card_fin]
  refine ⟨G, isReducedRowEchelon_of_pivots increasing identity fun i j earlier => by_contra fun nonzero => ?_, spans⟩
  obtain ⟨l, le, leading, nonzero⟩ := exists_isLeading_le (inside (row_mem_ofGenerator G i)) nonzero
  obtain ⟨i', rfl⟩ := (pivots l).1 leading
  exact nonzero ((congrFun₂ identity i i').trans (one_apply_ne (increasing.lt_iff_lt.1 (le.trans_lt earlier)).ne'))

theorem echelon_spec (dimension : dim C = k) : (echelon k C).IsReducedRowEchelon ∧ ofGenerator (echelon k C) = C :=
  Classical.epsilon_spec (exists_reducedEchelon dimension)

theorem rank_echelon (dimension : dim C = k) : (echelon k C).rank = k := by
  rw [← dim_ofGenerator_eq_rank, (echelon_spec dimension).2, dimension]

theorem exists_echelon_eq_unit_mul {Y : Matrix (Fin k) (Fin n) F} (full : Y.rank = k) :
    ∃ S : Matrix (Fin k) (Fin k) F, IsUnit S ∧ echelon k (ofGenerator Y) = S * Y :=
  exists_unit_of_ofGenerator_eq (by simpa using full) (echelon_spec ((dim_ofGenerator_eq_rank Y).trans full)).2

/-- The pivots of a matrix in reduced row echelon form depend only on the code. -/
theorem isLeading_iff_pivot (identity : G.submatrix id pivot = 1) (before : ∀ i, ∀ j < pivot i, G i j = 0) (j : Fin n) :
    IsLeading (ofGenerator G) j ↔ ∃ i, pivot i = j := by
  constructor
  · rintro ⟨c, mem, nonzero, first⟩
    obtain ⟨x, rfl⟩ := mem_ofGenerator.1 mem
    obtain ⟨i, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, x i * G i j ≠ 0 from nonzero)
    have atPivot : (x ᵥ* G.submatrix id pivot) i = x i := by rw [identity, vecMul_one]
    exact ⟨i, le_antisymm (not_lt.1 fun lt => right_ne_zero_of_mul term (before i j lt))
      (not_lt.1 fun lt => left_ne_zero_of_mul term (atPivot.symm.trans (first _ lt)))⟩
  · rintro ⟨i, rfl⟩
    exact ⟨G i, row_mem_ofGenerator G i, ((congrFun₂ identity i i).trans (one_apply_eq i)).trans_ne one_ne_zero, before i⟩

end SearchToDecision
