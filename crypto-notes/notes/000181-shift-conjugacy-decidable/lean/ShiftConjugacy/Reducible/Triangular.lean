import ShiftConjugacy.Equivalences
/-!
# Changing the edges between two components (Lemma 13.3)

The main step of Theorem 13.2. Two block triangular matrices have the same diagonal blocks A₁ and A₂, and corners C and
C'. A map T_m(Y) = (I, Y; 0, A₂^m) that intertwines them is realizable as soon as 0 ≤ Y ≤ h_m C. The operators α and β
of the paper are multiplication by A₁ on the left and by A₂ on the right.
-/
namespace ShiftConjugacy.Components
open Matrix
variable {ι κ ι' κ' : Type}

theorem nonneg_fromBlocks {A : Matrix ι ι' ℤ} {B : Matrix ι κ' ℤ} {C : Matrix κ ι' ℤ} {D : Matrix κ κ' ℤ} :
    Nonneg (fromBlocks A B C D) ↔ Nonneg A ∧ Nonneg B ∧ Nonneg C ∧ Nonneg D := by
  refine ⟨fun h => ⟨fun i j => h (.inl i) (.inl j), fun i j => h (.inl i) (.inr j), fun i j => h (.inr i) (.inl j),
    fun i j => h (.inr i) (.inr j)⟩, ?_⟩
  rintro ⟨a, b, c, d⟩ (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
variable {A₁ : Matrix ι ι ℤ} {A₂ : Matrix κ κ ℤ} {C C' Y : Matrix ι κ ℤ} {m : ℕ}

/-! ## Steps on one diagonal block extend to the whole matrix -/

theorem extend_upper {B₁ : Matrix ι' ι' ℤ} {R : Matrix ι' ι ℤ} (h : PositiveSteps B₁ A₁ R) (hC : Nonneg C)
    (h₂ : Nonneg A₂) : PositiveSteps (fromBlocks B₁ (R * C) 0 A₂) (fromBlocks A₁ C 0 A₂) (fromBlocks R 0 0 1) := by
  induction h with
  | step S hR hS hA hB =>
    refine .step (fromBlocks S C 0 A₂) (nonneg_fromBlocks.2 ⟨hR, .zero, .zero, .one⟩)
      (nonneg_fromBlocks.2 ⟨hS, hC, .zero, h₂⟩) ?_ ?_ <;> simp [fromBlocks_multiply, hA, hB]
  | trans _ h ih ih' =>
    simpa [fromBlocks_multiply, Matrix.mul_assoc] using Steps.trans (ih ((Steps.nonneg h).2.2.mul hC)) (ih' hC)

theorem extend_lower {B₂ : Matrix κ' κ' ℤ} {R : Matrix κ κ' ℤ} (h : PositiveSteps A₂ B₂ R) (hC : Nonneg C)
    (h₁ : Nonneg A₁) : PositiveSteps (fromBlocks A₁ C 0 A₂) (fromBlocks A₁ (C * R) 0 B₂) (fromBlocks 1 0 0 R) := by
  induction h with
  | step S hR hS hA hB =>
    refine .step (fromBlocks A₁ C 0 S) (nonneg_fromBlocks.2 ⟨.one, .zero, .zero, hR⟩)
      (nonneg_fromBlocks.2 ⟨h₁, hC, .zero, hS⟩) ?_ ?_ <;> simp [fromBlocks_multiply, hA, hB]
  | trans h _ ih ih' =>
    simpa [fromBlocks_multiply, Matrix.mul_assoc] using Steps.trans (ih hC) (ih' (hC.mul (Steps.nonneg h).2.2))

/-- Realizability can be carried across a commutative square with two realizable sides. -/
theorem realizable_square {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {A' : Matrix ι' ι' ℤ} {B' : Matrix κ' κ' ℤ}
    {R : Matrix ι κ ℤ} {R' : Matrix ι' κ' ℤ} {U : Matrix ι ι' ℤ} {V : Matrix κ κ' ℤ} (hU : PositiveSteps A A' U)
    (hV : PositiveSteps B B' V) (hR : A * R = R * B) (square : R * V = U * R') :
    RealizableBySteps A B R ↔ RealizableBySteps A' B' R' := by
  rw [← hV.realizable.mul_iff_left hV.isEquivalence hR, square, hU.realizable.mul_iff_right hU.isEquivalence]

/-! ## The corner of a power -/

/-- h_m C, the corner of the m-th power of the matrix with corner C. -/
def corner (A₁ : Matrix ι ι ℤ) (A₂ : Matrix κ κ ℤ) : ℕ → Matrix ι κ ℤ → Matrix ι κ ℤ
  | 0, _ => 0
  | m + 1, C => A₁ ^ m * C + corner A₁ A₂ m C * A₂

theorem triangular_pow (A₁ : Matrix ι ι ℤ) (A₂ : Matrix κ κ ℤ) (C : Matrix ι κ ℤ) (m : ℕ) :
    fromBlocks A₁ C 0 A₂ ^ m = fromBlocks (A₁ ^ m) (corner A₁ A₂ m C) 0 (A₂ ^ m) := by
  induction m with
  | zero => simp [corner]
  | succ m ih => simp [pow_succ, ih, fromBlocks_multiply, corner]

theorem corner_add : corner A₁ A₂ m (C + C') = corner A₁ A₂ m C + corner A₁ A₂ m C' := by
  induction m with
  | zero => simp [corner]
  | succ m ih => simp only [corner, ih, Matrix.mul_add, Matrix.add_mul]; abel

theorem corner_mul_left {B₁ : Matrix ι' ι' ℤ} {M : Matrix ι' ι ℤ} (h : B₁ * M = M * A₁) :
    corner B₁ A₂ m (M * C) = M * corner A₁ A₂ m C := by
  induction m with
  | zero => simp [corner]
  | succ m ih => simp only [corner, ih, Matrix.mul_add, ← Matrix.mul_assoc, pow_intertwine h]

theorem corner_mul_pow (n : ℕ) : corner A₁ A₂ m (C * A₂ ^ n) = corner A₁ A₂ m C * A₂ ^ n := by
  induction m with
  | zero => simp [corner]
  | succ m ih => simp only [corner, ih, Matrix.add_mul, Matrix.mul_assoc, pow_mul_comm']

/-- (α - β) h_m = α^m - β^m. -/
theorem corner_commutator : corner A₁ A₂ m (A₁ * Y - Y * A₂) = A₁ ^ m * Y - Y * A₂ ^ m := by
  induction m with
  | zero => simp [corner]
  | succ m ih => simp only [corner, ih, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, pow_succ]; abel

/-! ## The maps T_m(Y) -/

/-- Equation (13.1), which says that T_m(Y) intertwines the matrices with corners C and C'. -/
def Intertwines (A₁ : Matrix ι ι ℤ) (A₂ : Matrix κ κ ℤ) (m : ℕ) (C Y C' : Matrix ι κ ℤ) : Prop :=
  C' = C * A₂ ^ m + (A₁ * Y - Y * A₂)

theorem Intertwines.eq (h : Intertwines A₁ A₂ m C Y C') :
    fromBlocks A₁ C 0 A₂ * fromBlocks 1 Y 0 (A₂ ^ m) = fromBlocks 1 Y 0 (A₂ ^ m) * fromBlocks A₁ C' 0 A₂ := by
  rw [show C' = _ from h]
  simp [fromBlocks_multiply, pow_mul_comm']
  abel

theorem Intertwines.pow_mul (h : Intertwines A₁ A₂ m C Y C') (n : ℕ) :
    Intertwines A₁ A₂ m (A₁ ^ n * C) (A₁ ^ n * Y) (A₁ ^ n * C') := by
  rw [Intertwines, show C' = _ from h]
  simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, pow_mul_comm']

theorem Intertwines.mul_pow (h : Intertwines A₁ A₂ m C Y C') (n : ℕ) :
    Intertwines A₁ A₂ m (C * A₂ ^ n) (Y * A₂ ^ n) (C' * A₂ ^ n) := by
  rw [Intertwines, show C' = _ from h]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, pow_mul_comm', pow_mul_comm A₂ n m]

variable (h₁ : Nonneg A₁) (h₂ : Nonneg A₂)
include h₁ h₂

/-- The case m = 1. If 0 ≤ Y ≤ C, then T_1(Y) is a single step. -/
theorem triangular_step (hY : Nonneg Y) (le : Nonneg (C - Y)) :
    PositiveSteps (fromBlocks A₁ C 0 A₂) (fromBlocks A₁ (C * A₂ + (A₁ * Y - Y * A₂)) 0 A₂) (fromBlocks 1 Y 0 A₂) := by
  refine .step (fromBlocks A₁ (C - Y) 0 1) (nonneg_fromBlocks.2 ⟨.one, hY, .zero, h₂⟩)
    (nonneg_fromBlocks.2 ⟨h₁, le, .zero, .one⟩) (by simp [fromBlocks_multiply]) ?_
  simp [fromBlocks_multiply, Matrix.sub_mul]
  abel

/-- All three corners may be multiplied by (αβ)^n, because diag(A₁, I) and diag(I, A₂) are steps. -/
theorem Intertwines.realizable_iff_scaled (h : Intertwines A₁ A₂ m C Y C') (hC : Nonneg C) (hC' : Nonneg C') (n : ℕ) :
    RealizableBySteps (fromBlocks A₁ C 0 A₂) (fromBlocks A₁ C' 0 A₂) (fromBlocks 1 Y 0 (A₂ ^ m)) ↔
      RealizableBySteps (fromBlocks A₁ (A₁ ^ n * C * A₂ ^ n) 0 A₂) (fromBlocks A₁ (A₁ ^ n * C' * A₂ ^ n) 0 A₂)
        (fromBlocks 1 (A₁ ^ n * Y * A₂ ^ n) 0 (A₂ ^ m)) := by
  rw [← realizable_square (extend_upper (.pow h₁ n) hC h₂) (extend_upper (.pow h₁ n) hC' h₂) (h.pow_mul n).eq
    (by simp [fromBlocks_multiply])]
  exact realizable_square (extend_lower (.pow h₂ n) ((h₁.pow n).mul hC) h₁)
    (extend_lower (.pow h₂ n) ((h₁.pow n).mul hC') h₁) (h.pow_mul n).eq
    (by simp [fromBlocks_multiply, pow_mul_comm A₂ n])

/-- The corner Z of the step that is split off. It is the entrywise minimum of α^m Y and (αβ)^m C. Both are at least
Z₀ = β^m Y - h_m β^(m+1) C, the first because C' ≥ 0 and the second because Y ≤ h_(m+1) C. -/
theorem Intertwines.exists_first_corner (h : Intertwines A₁ A₂ (m + 1) C Y C') (hC : Nonneg C) (hC' : Nonneg C')
    (hY : Nonneg Y) (le : Nonneg (corner A₁ A₂ (m + 1) C - Y)) :
    ∃ Z, Nonneg Z ∧ Nonneg (A₁ ^ m * Y - Z) ∧ Nonneg (A₁ ^ m * C * A₂ ^ m - Z) ∧
      Nonneg (Z - (Y * A₂ ^ m - corner A₁ A₂ m C * A₂ ^ (m + 1))) := by
  have first : Nonneg (A₁ ^ m * Y - (Y * A₂ ^ m - corner A₁ A₂ m C * A₂ ^ (m + 1))) := by
    have := (nonneg_fromBlocks.2 ⟨h₁, hC', .zero, h₂⟩).pow m
    rw [triangular_pow, show C' = _ from h, corner_add, corner_mul_pow, corner_commutator] at this
    convert (nonneg_fromBlocks.1 this).2.1 using 1
    abel
  have second : Nonneg (A₁ ^ m * C * A₂ ^ m - (Y * A₂ ^ m - corner A₁ A₂ m C * A₂ ^ (m + 1))) := by
    convert le.mul (h₂.pow m) using 1
    simp only [corner, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, pow_succ']
    abel
  refine ⟨of fun i j => min ((A₁ ^ m * Y) i j) ((A₁ ^ m * C * A₂ ^ m) i j), ?_, ?_, ?_, ?_⟩ <;> intro i j
  · exact le_min ((h₁.pow m).mul hY i j) (((h₁.pow m).mul hC).mul (h₂.pow m) i j)
  · exact sub_nonneg.2 (min_le_left _ _)
  · exact sub_nonneg.2 (min_le_right _ _)
  · exact sub_nonneg.2 (le_min (sub_nonneg.1 (first i j)) (sub_nonneg.1 (second i j)))

/-- **Lemma 13.3.** If 0 ≤ Y ≤ h_m C, then T_m(Y) is realizable. -/
theorem triangular (h : Intertwines A₁ A₂ m C Y C') (hC : Nonneg C) (hC' : Nonneg C') (hY : Nonneg Y)
    (le : Nonneg (corner A₁ A₂ m C - Y)) :
    RealizableBySteps (fromBlocks A₁ C 0 A₂) (fromBlocks A₁ C' 0 A₂) (fromBlocks 1 Y 0 (A₂ ^ m)) := by
  induction m generalizing C C' Y with
  | zero =>
    obtain rfl : Y = 0 := by ext i j; exact le_antisymm (by simpa [corner] using le i j) (hY i j)
    obtain rfl : C' = C := by simpa [Intertwines] using h
    simpa using (Steps.pow (nonneg_fromBlocks.2 ⟨h₁, hC, .zero, h₂⟩) 0).realizable
  | succ m ih =>
    -- After scaling, the map is a step T_1(Z) followed by T_m(Y₁), where Y₁ = β^m (α^m Y - Z).
    rw [h.realizable_iff_scaled h₁ h₂ hC hC' m]
    obtain ⟨Z, hZ, below_Y, below_C, above_Z₀⟩ := h.exists_first_corner h₁ h₂ hC hC' hY le
    have step := triangular_step h₁ h₂ hZ below_C
    rw [Matrix.mul_assoc _ (A₂ ^ m) A₂, ← pow_succ] at step
    have intertwines : Intertwines A₁ A₂ m (A₁ ^ m * C * A₂ ^ (m + 1) + (A₁ * Z - Z * A₂))
        ((A₁ ^ m * Y - Z) * A₂ ^ m) (A₁ ^ m * C' * A₂ ^ m) := by
      rw [Intertwines, show A₁ ^ m * C' * A₂ ^ m = _ from (h.pow_mul m).mul_pow m]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, pow_mul_comm',
        pow_mul_comm A₂ m (m + 1)]
      abel
    -- The difference between the two sides of the new inequality is α^m (Z - Z₀).
    have fits : Nonneg (corner A₁ A₂ m (A₁ ^ m * C * A₂ ^ (m + 1) + (A₁ * Z - Z * A₂)) -
        (A₁ ^ m * Y - Z) * A₂ ^ m) := by
      convert (h₁.pow m).mul above_Z₀ using 1
      rw [corner_add, corner_mul_pow, corner_mul_left (pow_mul_comm' A₁ m).symm, corner_commutator]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have rest := ih intertwines (nonneg_fromBlocks.1 step.nonneg.2.1).2.1 (((h₁.pow m).mul hC').mul (h₂.pow m))
      (below_Y.mul (h₂.pow m)) fits
    simpa [fromBlocks_multiply, Matrix.sub_mul, pow_succ'] using step.realizable.trans step.isEquivalence.AR rest

end ShiftConjugacy.Components
