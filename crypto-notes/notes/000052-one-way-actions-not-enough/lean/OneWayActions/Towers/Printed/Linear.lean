import OneWayActions.Towers.Printed.Gaps
import OneWayActions.Towers.Printed.Subspaces
import OneWayActions.Towers.Printed.Flags
import OneWayActions.Towers.Printed.Tuples

/-!
# The linear tower

This is the tower of Section 7.2, in the sense of Definition 6.2. The positions are matrices, a descriptor is a space of rows,
and two matrices are in one class if they agree on that space.
-/

noncomputable section
namespace OneWayActions.Printed
open Module Matrix
open scoped RightActions
open Fintype (card)

variable {F : Type} [Field F] {N s : ℕ}

variable (s) in
/-- Two matrices are in one class if `x z = x z'` for all rows `x` in `B`. -/
def rowClasses (B : Submodule F (Fin N → F)) : Setoid (Matrix (Fin N) (Fin s) F) where
  r z z' := ∀ x ∈ B, x ᵥ* z = x ᵥ* z'
  iseqv := ⟨fun _ _ _ => rfl, fun h x mem => (h x mem).symm, fun h h' x mem => (h x mem).trans (h' x mem)⟩

theorem rowClasses_iff {B : Submodule F (Fin N → F)} {z z' : Matrix (Fin N) (Fin s) F} :
    rowClasses s B z z' ↔ B ≤ LinearMap.eqLocus z.vecMulLinear z'.vecMulLinear := Iff.rfl

/-- The dimension `ρⱼ` of the descriptors of level `j`. -/
def rowDim (c Q j : ℕ) : ℕ := 2 + ∑ i ∈ Finset.Icc 1 j, gap c Q i

theorem rowDim_add_gap_le {c Q j j' : ℕ} (lt : j < j') : rowDim c Q j + gap c Q j' ≤ rowDim c Q j' := by
  obtain ⟨k, rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
  have : ∑ i ∈ Finset.Icc 1 j, gap c Q i ≤ ∑ i ∈ Finset.Icc 1 k, gap c Q i :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
  rw [rowDim, rowDim, Finset.sum_Icc_succ_top (by omega)]
  omega

theorem rowDim_mono {c Q j j' : ℕ} (le : j ≤ j') : rowDim c Q j ≤ rowDim c Q j' :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right le)) 2

theorem gap_add_two_le_rowDim {c Q j : ℕ} (pos : 1 ≤ j) : gap c Q j + 2 ≤ rowDim c Q j :=
  (Nat.add_comm _ _).trans_le (rowDim_add_gap_le (j := 0) pos)

variable [Fintype F] {c j j' : ℕ}

/-- A uniform subspace of `W` rarely merges two matrices that `W` tells apart. -/
theorem pr_rowClasses_le {W : Submodule F (Fin N → F)} (pos : 1 ≤ j) (fits : rowDim c (card F) j ≤ finrank F W)
    {z z' : Matrix (Fin N) (Fin s) F} (apart : ¬rowClasses s W z z') :
    ((between ⊥ W (rowDim c (card F) j)).pr fun B => rowClasses s B z z') ≤ errorAt c j := by
  refine (pr_between_le (mt rowClasses_iff.2 apart) fits).trans (le_trans ?_
    (div_pow_le_errorAt (Fintype.one_lt_card (α := F)) ((Nat.le_add_right _ 2).trans (gap_add_two_le_rowDim pos))))
  gcongr
  norm_num

variable (F N s) in
/-- The columns of a matrix are pieces. -/
def columnPiece (pos : 1 ≤ j) (lt : j < j') (fits : rowDim c (card F) j' ≤ N) (i : Fin s) :
    Piece F (rowClasses s) (between ⊥ (⊤ : Submodule F (Fin N → F)) (rowDim c (card F) j))
      (between ⊥ ⊤ (rowDim c (card F) j')) (fun B => between ⊥ B (rowDim c (card F) j)) (errorAt c j) (errorAt c j') where
  N := N
  ρ := rowDim c (card F) j
  m := rowDim c (card F) j'
  l z k := z k i
  B := id
  determines _ _ _ same x mem := congrFun (same x mem) i
  dimensions := ⟨rowDim_mono lt.le, fits⟩
  uniform := Law.map_id _
  uniform' := Law.map_id _
  large := sq_div_errorAt_le Fintype.one_lt_card (gap_add_two_le_rowDim pos)
  large' := sq_div_errorAt_le Fintype.one_lt_card (gap_add_two_le_rowDim (by omega))
  nested _ _ := Law.map_id _
  correlation x ne := by
    have low := gap_add_two_le_rowDim (c := c) (Q := card F) pos
    have le := rowDim_add_gap_le (c := c) (Q := card F) lt
    have whole : finrank F (⊤ : Submodule F (Fin N → F)) = N := by simp
    have line : finrank F (Submodule.span F {x}) = 1 := finrank_span_singleton ne
    simp only [id]
    rw [between_cond Submodule.mem_top ne (by omega) (by omega), between_cond Submodule.mem_top ne (by omega) (by omega)]
    refine ((correlation_flags (by omega) le (by simpa using fits)).congr fun B mem => ?_).mono
      (le_trans ?_ (div_pow_le_errorAt (Fintype.one_lt_card (α := F)) le_rfl))
    · obtain ⟨contains, -, dimension⟩ := (mem_support_between le_top (by omega) (by omega)).1 mem
      exact between_cond (contains (Submodule.mem_span_singleton_self x)) ne (by omega) (by omega)
    · gcongr
      norm_num

/-- **The linear tower** (Section 7.2), for any group that acts from the right and keeps the classes. -/
theorem isTower_linear {J : ℕ} (large : 100 ≤ c) (height : 2 ≤ J) (columns : 1 ≤ s) (fits : rowDim c (card F) J ≤ N)
    {L : Type} [Group L] [MulAction Lᵐᵒᵖ (Matrix (Fin N) (Fin s) F)]
    (invariant : ∀ (B : Submodule F (Fin N → F)) z z' (v : L), rowClasses s B z z' → rowClasses s B (z <• v) (z' <• v)) :
    IsTower (2 * 10 ^ 4) c ({⊥} : Set (Subgroup L)) J (rowClasses s)
      (fun j => between ⊥ (⊤ : Submodule F (Fin N → F)) (rowDim c (card F) j))
      fun j _ B => between ⊥ B (rowDim c (card F) j) := by
  have whole : finrank F (⊤ : Submodule F (Fin N → F)) = N := by simp
  have room {j : ℕ} (le : j ≤ J) : rowDim c (card F) j ≤ N := (rowDim_mono le).trans fits
  have dimension {j : ℕ} (le : j ≤ J) {B : Submodule F (Fin N → F)}
      (mem : B ∈ (between ⊥ ⊤ (rowDim c (card F) j)).support) : finrank F B = rowDim c (card F) j :=
    ((mem_support_between bot_le (by simp) (whole.symm ▸ room le)).1 mem).2.2
  have coupled (j j' : ℕ) (lt : j < j') (le : j' ≤ J) :
      Coupled (rowClasses s) (between ⊥ (⊤ : Submodule F (Fin N → F)) (rowDim c (card F) j))
        (between ⊥ ⊤ (rowDim c (card F) j')) fun B => between ⊥ B (rowDim c (card F) j) :=
    ⟨bind_between (by simp) (rowDim_mono lt.le) (by simpa using room le), fun B' mem' B mem z z' same x hx =>
      same x (((mem_support_between bot_le (by simp) (dimension le mem' ▸ rowDim_mono lt.le)).1 mem).2.1 hx)⟩
  have correlation (j j' : ℕ) (lt : j < j') (le : j' ≤ J) :
      CorrelationLe (between ⊥ (⊤ : Submodule F (Fin N → F)) (rowDim c (card F) j))
        (between ⊥ ⊤ (rowDim c (card F) j')) (fun B => between ⊥ B (rowDim c (card F) j)) (errorAt c j') := by
    refine (correlation_flags (by simp) (rowDim_add_gap_le lt) (by simpa using room le)).mono
      (le_trans ?_ (div_pow_le_errorAt (Fintype.one_lt_card (α := F)) le_rfl))
    gcongr
    norm_num
  refine ⟨height, rfl, invariant, fun j j' _ => coupled j j', ?_, ?_, fun j j' _ => correlation j j', ?_⟩
  · rintro i pos le _ rfl v₀ z z'
    by_cases same : z <• v₀ = z'
    · refine (Law.pr_eq_zero _ ?_).trans_le errorAt_pos.le
      rintro B ⟨h, rfl, -, ne⟩
      exact ne (by rwa [one_mul])
    · refine le_trans (Law.pr_mono _ ?_) (pr_rowClasses_le (z := z <• v₀) (z' := z') pos (whole.symm ▸ room le) fun all =>
        same (ext_iff_vecMul.2 fun x => all x trivial))
      rintro B ⟨h, rfl, merged, -⟩
      rwa [one_mul] at merged
  · exact fun j j' pos lt le B' mem z z' => pr_rowClasses_le pos (dimension le mem ▸ rowDim_mono lt.le)
  · intro j j' pos lt le θ high Φ
    have positive : 0 < θ := lt_of_lt_of_le (by positivity) high
    have one : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
    let P := columnPiece F N s pos lt (room le)
    obtain ⟨few, rare⟩ := tuples columns P (coupled j j' lt le) (correlation j j' lt le) positive
      ⟨errorAt_pos, errorAt_le_one⟩ (fun i => div_sq_le_of_share large high
        (le_trans (div_le_div_of_nonneg_right (one_le_pow₀ one) errorAt_pos.le) (P i).large)) Φ
    classical
    let matrix (t : ∀ i, Fin (P i).N → F) : Matrix (Fin N) (Fin s) F := of fun k i => t i k
    refine ⟨(popularTuples P Φ θ).toFinite.toFinset.image matrix, ?_, le_trans (Law.pr_mono _ ?_) (rare.trans ?_)⟩
    · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
      rw [← Set.ncard_eq_toFinset_card]
      exact few.trans (div_le_div_of_nonneg_right (by norm_num) positive.le)
    · rintro B ⟨u, heavy, unlisted⟩
      refine ⟨u, heavy, fun t popular agree => unlisted _ (Finset.mem_image_of_mem _ (by simpa using popular)) ?_⟩
      exact fun x mem => funext fun i => agree i x mem
    · have bits : (s : ℝ) ≤ Real.logb 2 (Nat.card (Matrix (Fin N) (Fin s) F)) := by
        have rows : 1 ≤ N := le_trans (by unfold rowDim; omega) fits
        have count : 2 ^ s ≤ Nat.card (Matrix (Fin N) (Fin s) F) := by
          rw [Matrix, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin, Nat.card_fin]
          exact (Nat.pow_le_pow_left Fintype.one_lt_card s).trans (Nat.le_self_pow (by omega) _)
        rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 Nat.card_pos), Real.rpow_natCast]
        exact_mod_cast count
      have := Real.rpow_nonneg (errorAt_pos (c := c) (j := j')).le (1 / 3)
      gcongr

omit [Fintype F] in
/-- The invertible matrices multiply from the right. -/
@[reducible] def rightMultiplication : MulAction (GL (Fin s) F)ᵐᵒᵖ (Matrix (Fin N) (Fin s) F) where
  smul v z := z * v.unop.val
  one_smul := Matrix.mul_one
  mul_smul v w z := (Matrix.mul_assoc z _ _).symm

omit [Fintype F] in
/-- A subspace of matrices, such as columns for `s = 1`, acts by translation. -/
@[reducible] def translation (V : Submodule F (Matrix (Fin N) (Fin s) F)) :
    MulAction (Multiplicative V)ᵐᵒᵖ (Matrix (Fin N) (Fin s) F) where
  smul v z := z + v.unop.toAdd.1
  one_smul := add_zero
  mul_smul v w z := (add_assoc z _ _).symm

/-- The tower for case (c) of Theorem 6.1. -/
theorem isTower_rightMultiplication {J : ℕ} (large : 100 ≤ c) (height : 2 ≤ J) (columns : 1 ≤ s)
    (fits : rowDim c (card F) J ≤ N) :
    letI := rightMultiplication (F := F) (N := N) (s := s)
    IsTower (2 * 10 ^ 4) c ({⊥} : Set (Subgroup (GL (Fin s) F))) J (rowClasses s)
      (fun j => between ⊥ (⊤ : Submodule F (Fin N → F)) (rowDim c (card F) j))
      fun j _ B => between ⊥ B (rowDim c (card F) j) :=
  letI := rightMultiplication (F := F) (N := N) (s := s)
  isTower_linear large height columns fits fun _ z z' v same x mem =>
    show x ᵥ* (z * v.val) = x ᵥ* (z' * v.val) by rw [← vecMul_vecMul, ← vecMul_vecMul, same x mem]

/-- The tower for case (a), where `s = 1`. -/
theorem isTower_translation {J : ℕ} (large : 100 ≤ c) (height : 2 ≤ J) (columns : 1 ≤ s)
    (fits : rowDim c (card F) J ≤ N) (V : Submodule F (Matrix (Fin N) (Fin s) F)) :
    letI := translation V
    IsTower (2 * 10 ^ 4) c ({⊥} : Set (Subgroup (Multiplicative V))) J (rowClasses s)
      (fun j => between ⊥ (⊤ : Submodule F (Fin N → F)) (rowDim c (card F) j))
      fun j _ B => between ⊥ B (rowDim c (card F) j) :=
  letI := translation V
  isTower_linear large height columns fits fun _ z z' v same x mem =>
    show x ᵥ* (z + v.toAdd.1) = x ᵥ* (z' + v.toAdd.1) by rw [vecMul_add, vecMul_add, same x mem]

end OneWayActions.Printed
