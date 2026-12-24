import MatrixMortality.SL3.Group
import MatrixMortality.Machines

/-!
# Testing a computation (Lemma 7.2)

The translation part of the product (7.3) is a number whose digits are the mistakes of a guessed computation. They could
cancel through carries, but with alternating signs a carry can never die out once it is made.

The paper finds the carries by expanding the translation part in convergents. Here they are read off directly: the part
of the product from the separator `C_j` onward has the translation part `(6 b_j + w_j) φ_{j+1} + y_j φ_j`. This gives
the same equations (7.6) to (7.8), and the rest follows the paper's Steps 1 to 4.
-/

namespace MatrixMortality

/-- The integer `6ρ`, where `ρ` is the ratio of the operation. -/
def Op.sixTimesRatio : Op → ℤ
  | inc₁ => 12 | inc₂ => 18 | dec₁ => 3 | dec₂ => 2 | zero₁ | zero₂ => 6

/-- The integer `6/ρ`. -/
def Op.sixOverRatio : Op → ℤ
  | inc₁ => 3 | inc₂ => 2 | dec₁ => 12 | dec₂ => 18 | zero₁ | zero₂ => 6

namespace SL3

/-! ## The product -/

/-- The first factor of the `j`-th operation. -/
def A (op : Op) (j : Bool) : Affine := lambda (!j) true op.sixTimesRatio 6

/-- The second factor of the `j`-th operation. -/
def B (op : Op) (j : Bool) : Affine := lambda j true (-op.sixOverRatio) (-6)

/-- The separator after the `j`-th operation. Its sign is `(-1)^j`. -/
def C (j : Bool) : Affine := lambda (!j) (!j) 0 0

/-- The last separator. -/
def C' (j : Bool) : Affine := lambda (!j) (!j) 6 0

/-- An operation, with guesses `a` and `b` for the number `2^n₁ 3^n₂` before and after it. -/
structure Guess where
  op : Op
  a : ℕ
  b : ℕ
  a_pos : 0 < a
  b_pos : 0 < b

/-- The product (7.3) from the separator `C_j` onward: `C_j A^a B^b C_{j+1} ⋯ C'_ℓ`. -/
def pattern : (j : Bool) → List Guess → Affine
  | j, [] => C' j
  | j, g :: l => C j * (A g.op (!j) ^ g.a * (B g.op (!j) ^ g.b * pattern (!j) l))

/-- The equations (7.5): the guesses lead from `N` to 1, each with the ratio of its operation. -/
def Correct : (N : ℕ) → List Guess → Prop
  | N, [] => N = 1
  | N, g :: l => g.a = N ∧ g.op.Ratio g.a g.b ∧ Correct g.b l

/-! ## The carries -/

/-- The equations (7.6) and (7.7) for the operation after `C_j`. The carries at its two blocks are `u` and `w`. Those at
the separators before and after it, each multiplied by the sign of its separator, are `z` and `z'`. -/
structure Carries (j : Bool) (g : Guess) (z u w z' : ℤ) : Prop where
  before : sign (!j) * z = g.a * (400 * u + g.op.sixTimesRatio) - 6 * g.b + w
  after : sign j * z' = -(g.b * (400 * w - g.op.sixOverRatio)) - 6 * g.a + u

/-- The product from `C_j` onward has the translation part `X φ_{j+1} + (-1)^j z φ_j`. -/
def Leaves (j : Bool) (l : List Guess) (X z : ℤ) : Prop := translation (pattern j l) = vec (!j) X (sign (!j) * z)

variable {j : Bool} {g : Guess} {l : List Guess} {X z u w z' : ℤ}

theorem leaves_nil : Leaves j [] X z ↔ X = 6 ∧ z = 0 := by
  cases j <;> simp [Leaves, pattern, C', translation_lambda, vec_inj] <;> omega

/-- The carries of a product satisfy (7.6), (7.7) and (7.8). -/
theorem leaves_cons : Leaves j (g :: l) X z ↔
    ∃ u w z', Carries j g z u w z' ∧ 6 * g.a + u = X - 400 * z ∧ Leaves (!j) l (6 * g.b + w) z' := by
  obtain ⟨y, p, rest⟩ := exists_vec (!j) (translation (pattern (!j) l))
  obtain ⟨w, rfl⟩ : ∃ w, p = 6 * g.b + w := ⟨p - 6 * g.b, by ring⟩
  obtain ⟨u, rfl⟩ : ∃ u, y = -(g.b * (400 * w - g.op.sixOverRatio)) - 6 * g.a + u := ⟨_, (add_sub_cancel ..).symm⟩
  have blocks : A g.op (!j) ^ g.a • B g.op (!j) ^ g.b • translation (pattern (!j) l) =
      vec (!j) (6 * g.a + u) (g.a * (400 * u + g.op.sixTimesRatio) - 6 * g.b + w) := by
    rw [rest, A, B, lambda_pow_smul, ← vec_not, lambda_pow_smul, vec_not, sign]
    congr 1 <;> ring
  simp only [Leaves, pattern, translation_mul, blocks]
  rw [C, lambda_smul, rest]
  simp only [vec_not (i := !j), vec_inj]
  constructor
  · rintro ⟨first, second⟩
    refine ⟨u, w, sign j * (-(g.b * (400 * w - g.op.sixOverRatio)) - 6 * g.a + u), ⟨?_, ?_⟩, ?_⟩ <;>
      cases j <;> grind [sign]
  · rintro ⟨u', w', z', ⟨before, after⟩, h⟩
    obtain rfl : w' = w := by omega
    obtain rfl : u' = u := by cases j <;> grind [sign]
    cases j <;> grind [sign]

/-- **Step 1.** A passive operation, one with `u = w = 0`, only hands the carry on: a negative carry stays negative, and
zero stays zero. If the carry is zero, then `b = ρ a`. -/
theorem Carries.passive (h : Carries j g z 0 0 z') : (z < 0 → z' < 0) ∧ (z = 0 → z' = 0 ∧ g.op.Ratio g.a g.b) := by
  obtain ⟨before, after⟩ := h
  revert before after
  cases j <;> cases g.op <;> simp only [Op.sixTimesRatio, Op.sixOverRatio, Op.Ratio, Bool.not, sign] <;> omega

/-- For a block of length `a` with the carry `u`, the paper's `s = a |K u + 6ρ|` is large compared with `a` and `u`. -/
theorem block_large {a u r : ℤ} (pos : 0 < a) (hr : 2 ≤ |r| ∧ |r| ≤ 18) :
    a ≤ |a * (400 * u + r)| ∧ 200 * |u| ≤ |a * (400 * u + r)| ∧ (u ≠ 0 → 200 * a ≤ |a * (400 * u + r)|) := by
  obtain ⟨one, large⟩ : 1 ≤ |400 * u + r| ∧ 200 * |u| ≤ |400 * u + r| := by
    simp only [abs_eq_max_neg] at hr ⊢
    omega
  rw [abs_mul, abs_of_pos pos]
  refine ⟨le_mul_of_one_le_right pos.le one, large.trans (le_mul_of_one_le_left (abs_nonneg _) pos), fun ne => ?_⟩
  have := abs_pos.2 ne
  exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (by omega) pos.le)

/-- **Step 2**, the bounds (7.10). An active operation has a carry beside it that is large against its blocks. -/
theorem Carries.active (h : Carries j g z u w z') (active : ¬(u = 0 ∧ w = 0)) :
    6 * g.a + |u| ≤ 196 * max |z| |z'| ∧ 6 * g.b + |w| ≤ 196 * max |z| |z'| := by
  have hs := block_large (u := u) (r := g.op.sixTimesRatio) (Nat.cast_pos.2 g.a_pos) (by cases g.op <;> decide)
  have ht := block_large (u := w) (r := -g.op.sixOverRatio) (Nat.cast_pos.2 g.b_pos) (by cases g.op <;> decide)
  obtain ⟨before, after⟩ := h
  rw [← sub_eq_add_neg] at ht
  generalize g.a * (400 * u + g.op.sixTimesRatio) = s at hs before
  generalize g.b * (400 * w - g.op.sixOverRatio) = t at ht after
  replace before : |s| - (6 * g.b + |w|) ≤ |z| := by
    clear hs ht after
    cases j <;> simp only [abs_eq_max_neg, Bool.not, sign] at before ⊢ <;> omega
  replace after : |t| - (6 * g.a + |u|) ≤ |z'| := by
    clear hs ht before
    cases j <;> simp only [abs_eq_max_neg, sign] at after ⊢ <;> omega
  have := abs_nonneg u
  have := abs_nonneg w
  omega

/-- The carry `z` after a block of length `b` with the carry `w` is persistent if it is too large for a jump down, or if
it is negative and `w = 0`. The paper's second case asks for a passive operation, of which only this is used. -/
def Persistent (b w z : ℤ) : Prop := 6 * b + |w| ≤ 196 * |z| ∨ w = 0 ∧ z < 0

/-- **Step 3.** A persistent carry is followed by another. -/
theorem Persistent.next {b w₀ : ℤ} (h : Persistent b w₀ z) (pos : 0 < b) (carries : Carries j g z u w z')
    (separator : 6 * g.a + u = 6 * b + w₀ - 400 * z) : Persistent g.b w z' := by
  have jump : z < 0 ∧ 204 * |z| ≤ 6 * g.a + u ∨ 0 < z ∧ 6 * g.a + u ≤ -204 * |z| := by
    simp only [Persistent, abs_eq_max_neg] at h ⊢
    omega
  have : 0 < |z| := abs_pos.2 (by omega)
  by_cases passive : u = 0 ∧ w = 0
  · obtain ⟨rfl, rfl⟩ := passive
    exact .inr ⟨rfl, carries.passive.1 (by omega)⟩
  · have := carries.active passive
    have := abs_le.1 (le_refl |u|)
    exact .inl (by omega)

/-- There is no carry at the end, so no carry is persistent. -/
theorem not_persistent {b : ℤ} (pos : 0 < b) (h : Leaves j l (6 * b + w) z) : ¬Persistent b w z := by
  induction l generalizing j b w z with
  | nil =>
    have := abs_nonneg w
    simp only [Persistent, (leaves_nil.1 h).2, abs_zero]
    omega
  | cons g l ih =>
    obtain ⟨u, w', z', carries, separator, rest⟩ := leaves_cons.1 h
    exact fun persistent => ih (Nat.cast_pos.2 g.b_pos) rest (persistent.next pos carries separator)

/-- **Step 4.** The first active operation would make a persistent carry. So all the carries vanish, and so do the
digits. -/
theorem correct_of_leaves {N : ℕ} (h : Leaves j l (6 * N) 0) : Correct N l := by
  induction l generalizing j N with
  | nil =>
    have := leaves_nil.1 h
    show N = 1
    omega
  | cons g l ih =>
    obtain ⟨u, w, z', carries, separator, rest⟩ := leaves_cons.1 h
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ w = 0 := by_contra fun active =>
      not_persistent (Nat.cast_pos.2 g.b_pos) rest (.inl (by simpa using (carries.active active).2))
    obtain ⟨rfl, ratio⟩ := carries.passive.2 rfl
    exact ⟨by omega, ratio, ih (by simpa using rest)⟩

theorem leaves_of_correct {N : ℕ} (h : Correct N l) : Leaves j l (6 * N) 0 := by
  induction l generalizing j N with
  | nil => exact leaves_nil.2 (by simp [show N = 1 from h])
  | cons g l ih =>
    obtain ⟨rfl, ratio, rest⟩ := h
    refine leaves_cons.2 ⟨0, 0, 0, ?_, by simp, by simpa using ih rest⟩
    constructor <;> revert ratio <;> cases g.op <;>
      simp only [Op.sixTimesRatio, Op.sixOverRatio, Op.Ratio, mul_zero] <;> omega

/-- **Lemma 7.2**, for a natural number `N`. -/
theorem translation_pattern_iff {N : ℕ} : translation (pattern false l) = ![6 * (N : ℤ), 0] ↔ Correct N l :=
  ⟨correct_of_leaves (j := false), leaves_of_correct (j := false)⟩

/-- **Lemma 7.2.** For an integer `N`, the product (7.3) has the translation part `6N e₁` if and only if the equations
(7.5) hold. -/
theorem translation_pattern_iff_int {N : ℤ} :
    translation (pattern false l) = ![6 * N, 0] ↔ ∃ n : ℕ, N = n ∧ Correct n l := by
  refine ⟨fun h : Leaves false l (6 * N) 0 => ?_, by rintro ⟨n, rfl, h⟩; exact translation_pattern_iff.2 h⟩
  have nonneg : 0 ≤ N := by
    cases l with
    | nil => have := leaves_nil.1 h; omega
    | cons g l =>
      obtain ⟨u, w, z', carries, separator, rest⟩ := leaves_cons.1 h
      obtain ⟨rfl, rfl⟩ : u = 0 ∧ w = 0 := by_contra fun active =>
        not_persistent (Nat.cast_pos.2 g.b_pos) rest (.inl (by simpa using (carries.active active).2))
      omega
  lift N to ℕ using nonneg
  exact ⟨N, rfl, correct_of_leaves h⟩

end SL3

end MatrixMortality
