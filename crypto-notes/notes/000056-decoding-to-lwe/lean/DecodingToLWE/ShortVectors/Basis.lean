import DecodingToLWE.ShortVectors.Counting

/-! # A basis for the lattice of a matrix

The lattice {z : M z = 0 modulo q} is given by equations, and an algorithm for the shortest vector expects a basis. Let
M = (A | C) with A invertible modulo q. Then the equations say that z₁ = -A⁻¹ C z₂ modulo q, so the columns of

    q   -A⁻¹ C
    0      1

are a basis. -/

noncomputable section
namespace DecodingToLWE.ShortVectors
open Matrix
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {q : ℕ} {r : ℝ}

/-! ## The first minimum -/

theorem length_comp (e : κ ≃ ν) (z : ν → ℤ) : length (z ∘ e) = length z := by
  rw [length_eq, length_eq z, ← e.sum_comp]; rfl

/-- There is a shortest vector, since squared lengths are natural numbers. -/
theorem firstMinimum_le_iff [Nonempty κ] (B : Matrix κ κ ℤ) : firstMinimum B ≤ r ↔ ∃ c ≠ 0, length (B *ᵥ c) ≤ r := by
  let square (c : κ → ℤ) : ℕ := ∑ j, ((B *ᵥ c) j).natAbs ^ 2
  have root (c) : length (B *ᵥ c) = √(square c) := by simp [length_eq, square]
  obtain ⟨c, nonzero, least⟩ : ∃ c ≠ 0, ∀ d ≠ 0, square c ≤ square d :=
    ⟨_, Function.argminOn_mem square {c | c ≠ 0} (exists_ne 0), fun _ h => Function.argminOn_le square {c | c ≠ 0} h⟩
  have shortest : IsLeast {l | ∃ c ≠ 0, length (B *ᵥ c) = l} (length (B *ᵥ c)) := by
    refine ⟨⟨c, nonzero, rfl⟩, ?_⟩
    rintro _ ⟨d, other, rfl⟩
    rw [root, root]
    gcongr
    exact least d other
  rw [firstMinimum, shortest.csInf_eq]
  exact ⟨fun short => ⟨c, nonzero, short⟩, fun ⟨d, other, short⟩ => (shortest.2 ⟨d, other, rfl⟩).trans short⟩

/-- It does not matter how the coordinates are named. -/
theorem firstMinimum_submatrix (e : κ ≃ ν) (B : Matrix ν ν ℤ) : firstMinimum (B.submatrix e e) = firstMinimum B := by
  simp only [firstMinimum, submatrix_mulVec_equiv, length_comp]
  refine congrArg sInf (Set.ext fun l => ⟨fun ⟨c, nonzero, h⟩ => ⟨_, ?_, h⟩, fun ⟨c, nonzero, h⟩ => ⟨c ∘ e, ?_, ?_⟩⟩)
  · exact fun zero => nonzero (funext fun j => by simpa using congrFun zero (e j))
  · exact fun zero => nonzero (funext fun j => by simpa using congrFun zero (e.symm j))
  · simpa [Function.comp_def] using h

/-! ## The lattice of (1 | T) -/

variable [DecidableEq ι] [DecidableEq κ]

/-- The basis of the lattice of (1 | T). -/
def systematicBasis (T : Matrix ι κ (ZMod q)) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ :=
  fromBlocks (diagonal fun _ => (q : ℤ)) (T.map fun t => ((-t).val : ℤ)) 0 1

theorem systematicBasis_mulVec (T : Matrix ι κ (ZMod q)) (c : ι ⊕ κ → ℤ) :
    systematicBasis T *ᵥ c = Sum.elim (fun i => q * c (.inl i) + ∑ j, ((-T i j).val : ℤ) * c (.inr j)) (c ∘ .inr) := by
  rw [systematicBasis, fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add]
  refine congrArg (Sum.elim · (c ∘ .inr)) (funext fun i => ?_)
  rw [Pi.add_apply, mulVec_diagonal]
  rfl

variable [NeZero q]

omit [Fintype ι] [Fintype κ] in
theorem systematicBasis_entries (T : Matrix ι κ (ZMod q)) : ∀ i j, 0 ≤ systematicBasis T i j ∧ systematicBasis T i j ≤ q
  | .inl i, .inl j => by by_cases same : i = j <;> simp [systematicBasis, same]
  | .inl i, .inr j => ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (-T i j).val_le⟩
  | .inr _, .inl _ => ⟨le_rfl, Int.natCast_nonneg q⟩
  | .inr i, .inr j => by
    have := NeZero.pos q
    rw [show systematicBasis T (.inr i) (.inr j) = if i = j then 1 else 0 from Matrix.one_apply]
    split <;> omega

/-- Its columns are independent. -/
theorem det_systematicBasis (T : Matrix ι κ (ZMod q)) : (systematicBasis T).det ≠ 0 := by
  rw [systematicBasis, det_fromBlocks_zero₂₁, det_one, mul_one, det_diagonal, Finset.prod_const]
  exact pow_ne_zero _ (Int.natCast_ne_zero.2 (NeZero.ne q))

/-- They generate the lattice. -/
theorem systematicBasis_spans (T : Matrix ι κ (ZMod q)) (z : ι ⊕ κ → ℤ) :
    (∃ c, systematicBasis T *ᵥ c = z) ↔ (fun i => (z (.inl i) : ZMod q)) + T *ᵥ (fun j => (z (.inr j) : ZMod q)) = 0 := by
  have row (i : ι) : (z (.inl i) : ZMod q) + ∑ j, T i j * (z (.inr j) : ZMod q) = 0 ↔
      ∃ c : ℤ, z (.inl i) - ∑ j, ((-T i j).val : ℤ) * z (.inr j) = q * c := by
    refine Iff.trans ?_ (ZMod.intCast_zmod_eq_zero_iff_dvd _ q)
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, neg_mul,
      Finset.sum_neg_distrib, sub_neg_eq_add]
  constructor
  · rintro ⟨c, spans⟩
    refine funext fun i => (row i).2 ⟨c (.inl i), ?_⟩
    rw [← spans, systematicBasis_mulVec]
    exact add_sub_cancel_right _ _
  · intro zero
    choose c multiple using fun i => (row i).1 (congrFun zero i)
    refine ⟨Sum.elim c (z ∘ .inr), (systematicBasis_mulVec _ _).trans (funext ?_)⟩
    rintro (i | j)
    exacts [(eq_add_of_sub_eq (multiple i)).symm, rfl]

/-! ## The lattice of (A | C) -/

/-- The matrix A⁻¹ C, where `e` divides the columns of `M` into (A | C). -/
def solved (e : ι ⊕ κ ≃ ν) (M : Matrix ι ν (ZMod q)) : Matrix ι κ (ZMod q) :=
  (M.submatrix id (e ∘ .inl))⁻¹ * M.submatrix id (e ∘ .inr)

variable {e : ι ⊕ κ ≃ ν} {M : Matrix ι ν (ZMod q)}

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [NeZero q] in
/-- By convention A⁻¹ is zero if A is not invertible. -/
theorem solved_eq_zero (singular : ¬IsUnit (M.submatrix id (e ∘ .inl)).det) : solved e M = 0 := by
  rw [solved, nonsing_inv_apply_not_isUnit _ singular, Matrix.zero_mul]

omit [DecidableEq κ] [NeZero q] in
/-- (A | C) and (1 | A⁻¹ C) have the same kernel. -/
theorem solved_kernel (invertible : IsUnit (M.submatrix id (e ∘ .inl)).det) (z : ν → ZMod q) :
    z ∘ e ∘ .inl + solved e M *ᵥ (z ∘ e ∘ .inr) = 0 ↔ M *ᵥ z = 0 := by
  have factor : M *ᵥ z = M.submatrix id (e ∘ .inl) *ᵥ (z ∘ e ∘ .inl + solved e M *ᵥ (z ∘ e ∘ .inr)) := by
    rw [mulVec_add, mulVec_mulVec, solved, mul_nonsing_inv_cancel_left _ _ invertible]
    exact funext fun i => (e.sum_comp fun j => M i j * z j).symm.trans (Fintype.sum_sum_type _)
  rw [factor, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 invertible)).eq_iff' (mulVec_zero _)]

/-- **The basis has the short vectors of the lattice of `M`.** -/
theorem firstMinimum_solved [Nonempty κ] (invertible : IsUnit (M.submatrix id (e ∘ .inl)).det) :
    firstMinimum (systematicBasis (solved e M)) ≤ r ↔ ∃ z ∈ shortVectors M r, z ≠ 0 := by
  have spans (z : ν → ℤ) : (∃ c, systematicBasis (solved e M) *ᵥ c = z ∘ e) ↔ M *ᵥ (fun j => (z j : ZMod q)) = 0 :=
    (systematicBasis_spans _ _).trans (solved_kernel invertible fun j => (z j : ZMod q))
  rw [firstMinimum_le_iff]
  constructor
  · rintro ⟨c, nonzero, short⟩
    obtain ⟨z, named⟩ : ∃ z : ν → ℤ, systematicBasis (solved e M) *ᵥ c = z ∘ e :=
      ⟨(systematicBasis (solved e M) *ᵥ c) ∘ e.symm, funext fun j => congrArg _ (e.symm_apply_apply j).symm⟩
    refine ⟨z, ⟨(spans z).1 ⟨c, named⟩, by rwa [named, length_comp] at short⟩, ?_⟩
    rintro rfl
    exact nonzero (eq_zero_of_mulVec_eq_zero (det_systematicBasis _) named)
  · rintro ⟨z, ⟨member, short⟩, nonzero⟩
    obtain ⟨c, named⟩ := (spans z).2 member
    refine ⟨c, ?_, by rwa [named, length_comp]⟩
    rintro rfl
    exact nonzero (funext fun j => by simpa using (congrFun named (e.symm j)).symm)

end DecodingToLWE.ShortVectors
