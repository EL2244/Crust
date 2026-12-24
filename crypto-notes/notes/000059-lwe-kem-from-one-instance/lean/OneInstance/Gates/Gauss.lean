import OneInstance.Solver.Trials

/-!
# Gaussian elimination is correct

A trial is specified with a matrix inverse. This file gives the algorithm that carries it out, and the next counts its
gates. The matrix has a top left square, with rows and columns `n`, and further rows `l` and columns `κ`. Only multiples of
the top rows are ever added to other rows.
-/

noncomputable section
namespace OneInstance.Gauss
open Matrix

variable {F n l κ : Type} [Field F] [DecidableEq F] [DecidableEq n] [DecidableEq l]

/-! ## The algorithm -/

/-- A row of the list with a nonzero entry in the column `j`, or else the row `j`. -/
def pivot (M : Matrix (n ⊕ l) (n ⊕ κ) F) (j : n) (rest : List n) : n :=
  (rest.find? fun i => M (.inl i) (.inl j) ≠ 0).getD j

/-- The row `j`, plus the multiple of the row `p` that makes its diagonal entry 1. -/
def normalRow (M : Matrix (n ⊕ l) (n ⊕ κ) F) (j : n) (p : n ⊕ κ → F) : n ⊕ κ → F :=
  fun k => M (.inl j) k + (1 - M (.inl j) (.inl j)) / p (.inl j) * p k

/-- Makes `u` the row `j`, and subtracts multiples of it to clear the column `j` in the other rows. -/
def clearWith (M : Matrix (n ⊕ l) (n ⊕ κ) F) (j : n) (u : n ⊕ κ → F) : Matrix (n ⊕ l) (n ⊕ κ) F :=
  of fun r k => if r = .inl j then u k else M r k - M r (.inl j) * u k

/-- Turns the column `j` into a unit vector, with the help of the row `i`. -/
def clear (M : Matrix (n ⊕ l) (n ⊕ κ) F) (j i : n) : Matrix (n ⊕ l) (n ⊕ κ) F := clearWith M j (normalRow M j (M (.inl i)))

/-- Clears the listed columns one after another. -/
def eliminate : List n → Matrix (n ⊕ l) (n ⊕ κ) F → Matrix (n ⊕ l) (n ⊕ κ) F
  | [], M => M
  | j :: rest, M => eliminate rest (clear M j (pivot M j rest))

omit [DecidableEq n] [DecidableEq l] in
theorem pivot_spec (M : Matrix (n ⊕ l) (n ⊕ κ) F) (j : n) (rest : List n) : pivot M j rest ∈ j :: rest ∧
    (M (.inl (pivot M j rest)) (.inl j) = 0 → ∀ i ∈ j :: rest, M (.inl i) (.inl j) = 0) := by
  rw [pivot]
  cases found : rest.find? fun i => M (.inl i) (.inl j) ≠ 0 <;> grind

variable [Fintype n] [Fintype κ] {M N E : Matrix (n ⊕ l) (n ⊕ κ) F}

/-! ## What the row operations preserve -/

/-- The top rows of the two matrices have the same solutions, and the other rows agree on these solutions. -/
def Equivalent (M N : Matrix (n ⊕ l) (n ⊕ κ) F) : Prop :=
  ∀ z b, M *ᵥ z = Sum.elim (0 : n → F) b ↔ N *ᵥ z = Sum.elim (0 : n → F) b

theorem equivalent_clear (M : Matrix (n ⊕ l) (n ⊕ κ) F) (j i : n) : Equivalent M (clear M j i) := by
  intro z b
  set c := (1 - M (.inl j) (.inl j)) / M (.inl i) (.inl j) with hc
  have value (r : n ⊕ l) : (clear M j i *ᵥ z) r = if r = .inl j then (M *ᵥ z) (.inl j) + c * (M *ᵥ z) (.inl i)
      else (M *ᵥ z) r - M r (.inl j) * ((M *ᵥ z) (.inl j) + c * (M *ᵥ z) (.inl i)) := by
    simp only [clear, clearWith, normalRow, mulVec, dotProduct, of_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← hc]
    split <;> exact Finset.sum_congr rfl fun k _ => by ring
  -- If the row `j` is its own pivot, it is scaled by `1 + c`.
  have scaled (own : i = j) : 1 + c ≠ 0 := by
    by_cases zero : M (.inl j) (.inl j) = 0 <;> simp [hc, own, zero, sub_div]
  simp only [funext_iff, value]
  generalize M *ᵥ z = v
  have top (k : n) : Sum.elim (0 : n → F) b (.inl k) = 0 := rfl
  refine ⟨fun h r => ?_, fun h r => ?_⟩
  · split <;> simp [*]
  · have atJ := h (.inl j)
    rw [ite_eq_left rfl, top] at atJ
    have other (r) (ne : r ≠ .inl j) : v r = Sum.elim (0 : n → F) b r := by simpa [ne, atJ] using h r
    obtain rfl | ne := eq_or_ne r (.inl j)
    · obtain rfl | ne := eq_or_ne i j
      · exact (mul_eq_zero.1 ((one_add_mul _ _).trans atJ)).resolve_left (scaled rfl)
      · simpa [other (.inl i) (by simpa)] using atJ
    · exact other r ne

theorem equivalent_eliminate (todo : List n) (M : Matrix (n ⊕ l) (n ⊕ κ) F) : Equivalent M (eliminate todo M) := by
  induction todo generalizing M with
  | nil => exact fun _ _ => Iff.rfl
  | cons j rest ih => exact fun z b => (equivalent_clear M j _ z b).trans (ih _ z b)

omit [DecidableEq F] [DecidableEq n] [DecidableEq l] in
theorem mulVec_left (M : Matrix (n ⊕ l) (n ⊕ κ) F) (x : n → F) : M *ᵥ Sum.elim x 0 = M.toCols₁ *ᵥ x := by
  ext r
  simp [mulVec, dotProduct]

omit [DecidableEq F] [DecidableEq l] in
/-- The top left square is invertible if the top rows have no solution but 0 within its columns. -/
theorem isUnit_iff (M : Matrix (n ⊕ l) (n ⊕ κ) F) :
    IsUnit M.toBlocks₁₁ ↔ ∀ x b, M *ᵥ Sum.elim x 0 = Sum.elim (0 : n → F) b → x = 0 := by
  have blocks (x : n → F) : M *ᵥ Sum.elim x 0 = Sum.elim (M.toBlocks₁₁ *ᵥ x) (M.toBlocks₂₁ *ᵥ x) := by
    rw [mulVec_left]
    ext (r | r) <;> rfl
  rw [← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero M.toBlocks₁₁.mulVecLin).trans (forall_congr' fun x => ?_)
  rw [blocks, mulVecLin_apply]
  exact ⟨fun h b e => h (funext fun i => congrFun e (.inl i)), fun h e => h _ (by rw [e])⟩

omit [DecidableEq F] [DecidableEq l] in
theorem Equivalent.isUnit_iff (h : Equivalent M N) : IsUnit M.toBlocks₁₁ ↔ IsUnit N.toBlocks₁₁ := by
  simp only [Gauss.isUnit_iff, h _ _]

/-! ## Every column gets cleared -/

/-- The columns that are not on the list are unit vectors already. -/
def ClearedBut (todo : List n) (M : Matrix (n ⊕ l) (n ⊕ κ) F) : Prop :=
  ∀ k ∉ todo, ∀ r, M r (.inl k) = if r = .inl k then 1 else 0

/-- There is a nonzero pivot, since otherwise the column `j` of the square would be a combination of the cleared ones. -/
theorem pivot_ne_zero {j : n} {rest : List n} (unit : IsUnit M.toBlocks₁₁) (cleared : ClearedBut (j :: rest) M) :
    M (.inl (pivot M j rest)) (.inl j) ≠ 0 := by
  intro zero
  have vanishes := (pivot_spec M j rest).2 zero
  have same : M.toBlocks₁₁ *ᵥ (fun k => M (.inl k) (.inl j)) = M.toBlocks₁₁ *ᵥ Pi.single j 1 := by
    ext i
    have term (k : n) : M (.inl i) (.inl k) * M (.inl k) (.inl j) = if i = k then M (.inl k) (.inl j) else 0 := by
      by_cases listed : k ∈ j :: rest
      · simp [vanishes k listed]
      · simp [cleared k listed]
    simp [toBlocks₁₁, mulVec, dotProduct, term, Pi.single_apply]
  simpa [vanishes j (by simp)] using congrFun (mulVec_injective_iff_isUnit.2 unit same) j

theorem cleared_eliminate {todo : List n} (unit : IsUnit M.toBlocks₁₁) (cleared : ClearedBut todo M) :
    ClearedBut [] (eliminate todo M) := by
  induction todo generalizing M with
  | nil => exact cleared
  | cons j rest ih =>
    refine ih ((equivalent_clear M j _).isUnit_iff.1 unit) fun k unlisted r => ?_
    obtain rfl | other := eq_or_ne k j
    · simp [clear, clearWith, normalRow, pivot_ne_zero unit cleared]
    · have done : k ∉ j :: rest := by simp [other, unlisted]
      have notPivot : pivot M j rest ≠ k := fun h => done (h ▸ (pivot_spec M j rest).1)
      by_cases row : r = .inl j <;> simp [clear, clearWith, normalRow, cleared k done, notPivot, other.symm, row]

/-! ## The result -/

/-- Gaussian elimination clears all the columns of the square. -/
def reduced (M : Matrix (n ⊕ l) (n ⊕ κ) F) : Matrix (n ⊕ l) (n ⊕ κ) F := eliminate Finset.univ.toList M

theorem reduced_left (unit : IsUnit M.toBlocks₁₁) (r : n ⊕ l) (k : n) :
    reduced M r (.inl k) = if r = .inl k then 1 else 0 :=
  cleared_eliminate unit (fun k unlisted => absurd (by simp) unlisted) k (by simp) r

/-- The elimination shows whether the square is invertible. -/
theorem reduced_eq_one_iff : (reduced M).toBlocks₁₁ = 1 ↔ IsUnit M.toBlocks₁₁ :=
  ⟨fun one => (equivalent_eliminate _ M).isUnit_iff.2 (one ▸ isUnit_one), fun unit => by
    ext i k
    simp [toBlocks₁₁, reduced_left unit, Matrix.one_apply]⟩

/-- If it is, the elimination performs the row operations by which a trial is specified. -/
theorem reduced_eq [Fintype l] (unit : IsUnit M.toBlocks₁₁) :
    reduced M = rowOperations M.toCols₁ * M := by
  refine ext_iff_mulVec.2 fun z => ?_
  obtain ⟨x, b, parts⟩ : ∃ x b, reduced M *ᵥ z = Sum.elim x b := ⟨_, _, (Sum.elim_comp_inl_inr _).symm⟩
  -- The vector `z - (x, 0)` solves the top rows of the result, so it solves those of `M`.
  have solves : reduced M *ᵥ (z - Sum.elim x 0) = Sum.elim (0 : n → F) b := by
    rw [mulVec_sub, parts, mulVec_left]
    ext (r | r) <;> simp [mulVec, dotProduct, reduced_left unit]
  have before := (equivalent_eliminate _ M _ _).2 solves
  rw [mulVec_sub, mulVec_left, sub_eq_iff_eq_add] at before
  have top : (M *ᵥ z) ∘ .inl = M.toBlocks₁₁ *ᵥ x := funext fun i => (congrFun before (.inl i)).trans (zero_add _)
  have bottom : (M *ᵥ z) ∘ .inr = b + M.toBlocks₂₁ *ᵥ x := funext fun i => congrFun before (.inr i)
  have inverse := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 unit)
  have blocks : M.toCols₁.toRows₁ = M.toBlocks₁₁ ∧ M.toCols₁.toRows₂ = M.toBlocks₂₁ := ⟨rfl, rfl⟩
  rw [parts, ← mulVec_mulVec, rowOperations, fromBlocks_mulVec, top, bottom]
  simp [blocks, inverse, Matrix.mul_assoc, neg_mulVec]

end OneInstance.Gauss
