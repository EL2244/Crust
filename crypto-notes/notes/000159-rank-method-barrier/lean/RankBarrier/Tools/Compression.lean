import RankBarrier.Tools.Flanders

/-!
# Deleting rows and columns (Section 3.1)

A compression deletes some rows and columns, in any bases, from all matrices at once. Here the deleted rows and columns are
set to zero, so that the size of the matrices stays the same and compressions compose as linear maps.
-/

namespace RankBarrier

open Matrix

variable {F : Type} [Field F] {p q c c' : ℕ}

local notation "𝕄" => Matrix (Fin p) (Fin q) F

/-- The linear map `M ↦ L M R`. -/
def sandwich {l m n o : Type} [Fintype m] [Fintype n] (L : Matrix l m F) (R : Matrix n o F) :
    Matrix m n F →ₗ[F] Matrix l o F := mulRightLinearMap l F R ∘ₗ mulLeftLinearMap n F L

@[simp] theorem sandwich_apply {l m n o : Type} [Fintype m] [Fintype n] (L : Matrix l m F) (R : Matrix n o F)
    (M : Matrix m n F) : sandwich L R M = L * M * R := rfl

/-- `Z` is a *compression of cost at most `c`*: it multiplies on the left and on the right by matrices that differ from
the identity by a total rank of at most `c`. -/
def IsCompression (c : ℕ) (Z : 𝕄 →ₗ[F] 𝕄) : Prop :=
  ∃ (L : Matrix (Fin p) (Fin p) F) (R : Matrix (Fin q) (Fin q) F), (1 - L).rank + (1 - R).rank ≤ c ∧ Z = sandwich L R

/-- One can delete the column space of `A` and the row space of `D`. -/
theorem exists_compression {I J : Type} [Fintype I] [Fintype J] (A : Matrix (Fin p) I F) (D : Matrix J (Fin q) F) :
    ∃ (L : Matrix (Fin p) (Fin p) F) (R : Matrix (Fin q) (Fin q) F),
      L * A = 0 ∧ D * R = 0 ∧ IsCompression (A.rank + D.rank) (sandwich L R) := by
  classical
  obtain ⟨A', hA⟩ := exists_mul_mul_eq_self A
  obtain ⟨D', hD⟩ := exists_mul_mul_eq_self D
  refine ⟨1 - A * A', 1 - D' * D, by simp [Matrix.sub_mul, hA], by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hD],
    _, _, ?_, rfl⟩
  rw [sub_sub_cancel, sub_sub_cancel]
  exact add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _)

namespace IsCompression

variable {Z Z' : Matrix (Fin p) (Fin q) F →ₗ[F] Matrix (Fin p) (Fin q) F}

protected theorem id : IsCompression 0 (LinearMap.id : 𝕄 →ₗ[F] 𝕄) :=
  ⟨1, 1, by simp, LinearMap.ext fun _ => by simp⟩

theorem mono (h : IsCompression c Z) (le : c ≤ c') : IsCompression c' Z :=
  let ⟨L, R, cost, e⟩ := h
  ⟨L, R, cost.trans le, e⟩

/-- The costs of successive compressions add. -/
theorem andThen (h : IsCompression c Z) (h' : IsCompression c' Z') : IsCompression (c + c') (Z' ∘ₗ Z) := by
  obtain ⟨L, R, cost, rfl⟩ := h
  obtain ⟨L', R', cost', rfl⟩ := h'
  refine ⟨L' * L, R * R', ?_, LinearMap.ext fun _ => by simp [Matrix.mul_assoc]⟩
  rw [show 1 - L' * L = (1 - L') + L' * (1 - L) by simp [Matrix.mul_sub],
    show 1 - R * R' = (1 - R') + (1 - R) * R' by simp [Matrix.sub_mul]]
  have := rank_add_le (1 - L') (L' * (1 - L))
  have := rank_add_le (1 - R') ((1 - R) * R')
  have := rank_mul_le_right L' (1 - L)
  have := rank_mul_le_left (1 - R) R'
  omega

/-- A compression raises no rank. -/
theorem rank_apply_le (h : IsCompression c Z) (M : 𝕄) : (Z M).rank ≤ M.rank := by
  obtain ⟨L, R, -, rfl⟩ := h
  exact rank_mul_mul_le L M R

/-- A compression lowers a rank by at most its cost. -/
theorem rank_le (h : IsCompression c Z) (M : 𝕄) : M.rank ≤ (Z M).rank + c := by
  obtain ⟨L, R, cost, rfl⟩ := h
  calc M.rank = (L * M * R + ((1 - L) * M + L * M * (1 - R))).rank := by simp [Matrix.mul_sub, Matrix.sub_mul]
    _ ≤ _ := (rank_add_le _ _).trans <| Nat.add_le_add_left
      ((rank_add_le _ _).trans ((add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _)).trans cost)) _

/-- Two compressions that were chosen independently can be made together: what either of them equates, it equates. -/
theorem exists_both (h : IsCompression c Z) (h' : IsCompression c' Z') :
    ∃ Y : 𝕄 →ₗ[F] 𝕄, IsCompression (c + c') Y ∧ ∀ M M', Z M = Z M' ∨ Z' M = Z' M' → Y M = Y M' := by
  obtain ⟨L, R, -, e⟩ := _root_.id h
  obtain ⟨L', R', cost', rfl⟩ := h'
  obtain ⟨L₂, R₂, hL, hR, h₂⟩ := exists_compression (L * (1 - L')) ((1 - R') * R)
  have cost := (add_le_add (rank_mul_le_right L (1 - L')) (rank_mul_le_left (1 - R') R)).trans cost'
  have left : L₂ * L = L₂ * L * L' := by simpa [Matrix.mul_sub, Matrix.mul_assoc, sub_eq_zero] using hL
  have right : R * R₂ = R' * (R * R₂) := by simpa [Matrix.sub_mul, Matrix.mul_assoc, sub_eq_zero] using hR
  have factor (M : 𝕄) : (sandwich L₂ R₂ ∘ₗ Z) M = L₂ * L * sandwich L' R' M * (R * R₂) :=
    calc _ = L₂ * L * M * (R * R₂) := by simp [e, Matrix.mul_assoc]
      _ = L₂ * L * L' * M * (R' * (R * R₂)) := by rw [← left, ← right]
      _ = _ := by simp [Matrix.mul_assoc]
  refine ⟨_, h.andThen (h₂.mono cost), ?_⟩
  rintro M M' (eq | eq)
  · exact congrArg (sandwich L₂ R₂) eq
  · rw [factor, factor, eq]

/-- Any finite number of compressions can be made together. -/
theorem exists_all {ι : Type} (s : Finset ι) {Z : ι → 𝕄 →ₗ[F] 𝕄} (h : ∀ i ∈ s, IsCompression c (Z i)) :
    ∃ Y : 𝕄 →ₗ[F] 𝕄, IsCompression (s.card * c) Y ∧ ∀ i ∈ s, ∀ M M', Z i M = Z i M' → Y M = Y M' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, IsCompression.id.mono (Nat.zero_le _), by simp⟩
  | insert i s hi ih =>
    obtain ⟨Y, hY, all⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨Y', hY', both⟩ := hY.exists_both (h i (Finset.mem_insert_self i s))
    refine ⟨Y', by rwa [Finset.card_insert_of_notMem hi, Nat.succ_mul], fun j hj M M' e => both M M' ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [.inr e, .inl (all j hj M M' e)]

end IsCompression

end RankBarrier
