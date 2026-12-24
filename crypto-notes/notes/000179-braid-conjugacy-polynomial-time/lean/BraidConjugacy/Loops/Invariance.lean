import BraidConjugacy.Loops.Disjoint

/-!
# Braids preserve the order

A braid is a homeomorphism of the disc that fixes the boundary, so it preserves the order of the loops at the base
point. We check this for a generator by following the first two letters of a word.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {β : Braid} {a b c d r s u x y : F} {i n : ℕ}

theorem dir_of_mul (i : ℕ) (x : F) : dir (of i * x) = 2 * i + 1 ↔ dir x ≠ 2 * i + 2 :=
  dir_letter_mul (l := (i, true))

theorem dir_of_inv_mul (i : ℕ) (x : F) : dir ((of i)⁻¹ * x) = 2 * i + 2 ↔ dir x ≠ 2 * i + 1 :=
  dir_letter_mul (l := (i, false))

/-- How the word of `σ i • x` begins, given the first letter of `x`. With `a = xᵢ` and `b = xᵢ₊₁`, the letters `a`,
`a⁻¹` and `b` give `a b`, `a b⁻¹` and any other word that begins with `a`, while `b⁻¹` gives `a⁻¹`, `b` or `b⁻¹`. -/
theorem dir_σ_smul (i : ℕ) (x : F) :
    (dir x ≤ 2 * i ∨ 2 * i + 4 < dir x) ∧ dir (σ i • x) = dir x ∨
    dir x = 2 * i + 1 ∧ dir (σ i • x) = 2 * i + 1 ∧ dir ((of i)⁻¹ * σ i • x) = 2 * i + 3 ∨
    dir x = 2 * i + 2 ∧ dir (σ i • x) = 2 * i + 1 ∧ dir ((of i)⁻¹ * σ i • x) = 2 * i + 4 ∨
    dir x = 2 * i + 3 ∧ dir (σ i • x) = 2 * i + 1 ∧
      dir ((of i)⁻¹ * σ i • x) ≠ 2 * i + 3 ∧ dir ((of i)⁻¹ * σ i • x) ≠ 2 * i + 4 ∨
    dir x = 2 * i + 4 ∧ 2 * i + 2 ≤ dir (σ i • x) ∧ dir (σ i • x) ≤ 2 * i + 4 := by
  induction x using letter_induction with
  | one => simp
  | cons l x h ih =>
    obtain ⟨j, e⟩ := l
    have letter : (mk [(j, e)] : F) = cond e (of j) (of j)⁻¹ := by cases e <;> rfl
    rw [dir_letter_mul.2 h, smul_mul', letter]
    generalize σ i • x = y at ih
    have back := dir_of_inv_mul i y
    clear letter
    by_cases h₁ : j = i
    · subst h₁
      cases e <;> simp only [Bool.cond_true, Bool.cond_false, smul_inv', σ_smul_of, ite_true, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left, opposite_mk, Bool.not_true, Bool.not_false, side_true, side_false] at h ⊢
      · have := (dir_of_inv_mul (j + 1) ((of j)⁻¹ * y)).2 (by omega)
        rw [this, (dir_of_mul j _).2 (by omega)]
        grind
      · have := (dir_of_mul (j + 1) ((of j)⁻¹ * y)).2 (by omega)
        rw [this, (dir_of_mul j _).2 (by omega)]
        grind
    by_cases h₂ : j = i + 1
    · subst h₂
      cases e <;> simp only [Bool.cond_true, Bool.cond_false, smul_inv', σ_smul_of, ite_true, ite_eq_right h₁, inv_mul_cancel_left,
        opposite_mk, Bool.not_true, Bool.not_false, side_true, side_false] at h ⊢
      · grind
      · rw [(dir_of_mul i y).2 (by omega)]
        grind
    · cases e <;> simp only [Bool.cond_true, Bool.cond_false, smul_inv', σ_smul_of, ite_eq_right h₁, ite_eq_right h₂,
        opposite_mk, Bool.not_true, Bool.not_false, side_true, side_false] at h ⊢
      · exact .inl ⟨by omega, (dir_of_inv_mul j y).2 (by omega)⟩
      · exact .inl ⟨by omega, (dir_of_mul j y).2 (by omega)⟩

/-- Two loops that begin with `xᵢ` are compared by their second letters. -/
theorem lt_of_second_dir (hx : dir x = 2 * i + 1)
    (h : Cyc (2 * i + 2) (dir ((of i)⁻¹ * x)) (dir ((of i)⁻¹ * y))) (hy : dir y = 2 * i + 1) : x < y := by
  have around : Cyc (of i)⁻¹ ((of i)⁻¹ * x) ((of i)⁻¹ * y) := cyc_of_cyc_dir h
  exact lt_of_cyc_one (by simpa only [mul_inv_cancel, mul_inv_cancel_left] using cyc_mul_left (of i) around)

theorem σ_smul_lt_of_dir_lt (i : ℕ) (h : dir x < dir y) : σ i • x < σ i • y := by
  have hx := dir_σ_smul i x
  have hy := dir_σ_smul i y
  have := dir_of_inv_mul i (σ i • y)
  by_cases lt : dir (σ i • x) < dir (σ i • y)
  · exact lt_of_dir_lt lt
  · exact lt_of_second_dir (i := i) (by omega) (by simp only [cyc_def]; omega) (by omega)

/-- Seen from the vertex where they part, any two loops lie in different directions. -/
theorem strictMono_σ_smul (i : ℕ) : StrictMono fun x : F => σ i • x := by
  intro x y h
  rcases (one_le_loop x).eq_or_lt with rfl | hx
  · exact σ_smul_lt_of_dir_lt i (by rw [dir_one]; exact Nat.pos_of_ne_zero (by simpa using h.ne'))
  obtain ⟨m, mx, my, xy⟩ := exists_median 1 x y
  have step {a b : F} := σ_smul_lt_of_dir_lt (x := a) (y := b) i
  have image : Cyc (σ i • (m⁻¹ * 1)) (σ i • (m⁻¹ * x)) (σ i • (m⁻¹ * y)) :=
    Or.imp (.imp step step) (.imp (.imp step step) (.imp step step)) (cyc_dir_of_median mx my xy (.inl ⟨hx, h⟩))
  exact lt_of_cyc_one (by simpa only [← smul_mul', mul_inv_cancel_left, smul_one] using cyc_mul_left (σ i • m) image)

/-- **Braids preserve the order of loops.** -/
@[simp] theorem Braid.smul_lt_smul (β : Braid) {x y : F} : β • x < β • y ↔ x < y := by
  obtain ⟨w, rfl⟩ := braid_surjective β
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l <;> rw [braid_cons, mul_smul, mul_smul, ← ih]
    · simpa using ((strictMono_σ_smul i).lt_iff_lt (a := (σ i)⁻¹ • braid w • x) (b := (σ i)⁻¹ • braid w • y)).symm
    · exact (strictMono_σ_smul i).lt_iff_lt

@[simp] theorem Braid.smul_le_smul (β : Braid) {x y : F} : β • x ≤ β • y ↔ x ≤ y := by
  simp only [← not_lt, Braid.smul_lt_smul]

theorem Braid.strictMono (β : Braid) : StrictMono fun x : F => β • x := fun _ _ => β.smul_lt_smul.2

@[simp] theorem Braid.cross_smul (β : Braid) : Cross (β • a) (β • b) (β • c) (β • d) ↔ Cross a b c d := by
  simp only [Cross, cyc_def, Braid.smul_lt_smul]

@[simp] theorem Braid.smul_mem_crossings (β : Braid) : β • u ∈ crossings (β • r) (β • s) ↔ u ∈ crossings r s := by
  show Cross _ _ _ _ ↔ Cross _ _ _ _
  rw [← β.cross_smul (a := 1) (b := r), smul_one, smul_mul']

@[simp] theorem Braid.apart_smul (β : Braid) : Apart (β • r) (β • s) ↔ Apart r s :=
  ⟨fun h _ hu => h _ (β.smul_mem_crossings.2 hu),
    fun h u hu => h (β⁻¹ • u) (β.smul_mem_crossings.1 (by rwa [smul_inv_smul]))⟩

@[simp] theorem Braid.simple_smul (β : Braid) : Simple (β • x) ↔ Simple x := β.apart_smul

@[simp] theorem Braid.smul_mem_returns (β : Braid) : β • u ∈ returns (β • r) (β • s) ↔ u ∈ returns r s :=
  and_congr β.smul_mem_crossings β.simple_smul

theorem IsLoop.smul (h : IsLoop n x) (hβ : β ∈ Br 0 n) : IsLoop n (β • x) :=
  ⟨smul_mem_Fr hβ h.mem, fun e => h.ne_one (β.strictMono.injective (e.trans (smul_one β).symm)),
    β.simple_smul.2 h.simple⟩

theorem Essential.smul (h : Essential n x) (hβ : β ∈ Br 0 n) : Essential n (β • x) := by
  have boundary := smul_around hβ le_rfl le_rfl
  exact ⟨h.toIsLoop.smul hβ, fun e => h.ne_boundary (β.strictMono.injective (e.trans boundary.symm)),
    fun e => h.ne_boundary_inv (β.strictMono.injective (by simp only [e, smul_inv', boundary]))⟩

theorem IsLoop.inv (h : IsLoop n x) : IsLoop n x⁻¹ :=
  ⟨inv_mem h.mem, inv_ne_one.2 h.ne_one, fun _ => Apart.not_cross_lifts h.simple (.inr (by simp)) (.inr (by simp))⟩

theorem Essential.inv (h : Essential n x) : Essential n x⁻¹ :=
  ⟨h.toIsLoop.inv, fun e => h.ne_boundary_inv (by rw [← e, inv_inv]), fun e => h.ne_boundary (inv_injective e)⟩

end BraidConjugacy
