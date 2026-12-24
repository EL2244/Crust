import Shared.Algebra.Representations.Defs
import Shared.Algebra.Representations.Young.Tableaux
import Shared.Algebra.Representations.Young.Coxeter

/-! # Young's orthogonal form

The symmetric group acts on the space that has the standard tableaux as a basis. Let `r` be the content of the entry
`i + 1` minus that of `i`. The transposition of these entries sends a tableau to `1 / r` times itself, plus
`√(1 - 1 / r²)` times the tableau with the two entries exchanged. (If that is not standard, then `r = ±1`.)
The tableaux of one shape span the Specht module `UnitaryRep.specht`. -/

noncomputable section

open Finset Equiv
open Matrix hiding swap

namespace UnitaryRep

variable {n : ℕ} {i j k l : Fin n}

namespace Young

/-- The coefficient of the tableau itself, when the two entries have contents `a` and `b`. -/
def stay (a b : ℤ) : ℂ := (b - a : ℂ)⁻¹

/-- The coefficient of the tableau with the two entries exchanged. -/
def move (a b : ℤ) : ℂ := (√(1 - ((b - a : ℝ) ^ 2)⁻¹) : ℝ)

/-- The matrix of the transposition of the consecutive entries `i` and `j`. A tableau is known by its contents. -/
def swapMatrix (i j : Fin n) : Matrix (StandardTableau n) (StandardTableau n) ℂ := of fun T S =>
  (if S = T then stay (T.content i) (T.content j) else 0) +
    if S.content = T.content ∘ swap i j then move (T.content i) (T.content j) else 0

theorem stay_comm (a b : ℤ) : stay b a = -stay a b := by rw [stay, stay, ← inv_neg, neg_sub]

theorem move_comm (a b : ℤ) : move b a = move a b := by rw [move, move, ← neg_sub (b : ℝ), neg_sq]

theorem stay_mul {a b : ℤ} (h : a ≠ b) : stay a b * (b - a) = 1 :=
  inv_mul_cancel₀ (sub_ne_zero.2 (Int.cast_injective.ne h.symm))

theorem move_sq (a b : ℤ) : move a b ^ 2 = 1 - stay a b ^ 2 := by
  have h : ((b - a : ℝ) ^ 2)⁻¹ ≤ 1 := by
    rcases eq_or_ne b a with rfl | h
    · simp
    · have : 0 < (b - a) ^ 2 := by have := sub_ne_zero.2 h; positivity
      exact inv_le_one_of_one_le₀ (by exact_mod_cast this)
  rw [move, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.2 h)]
  simp [stay]

theorem move_eq_zero_iff {a b : ℤ} : move a b = 0 ↔ b - a = 1 ∨ b - a = -1 := by
  rw [← pow_eq_zero_iff two_ne_zero, move_sq, sub_eq_zero, eq_comm, stay, inv_pow, inv_eq_one, sq,
    mul_self_eq_one_iff]
  norm_cast

/-- The action of a transposition on functions of the list of contents. -/
def act (i j : Fin n) (f : (Fin n → ℤ) → ℂ) (c : Fin n → ℤ) : ℂ :=
  stay (c i) (c j) * f c + move (c i) (c j) * f (c ∘ swap i j)

theorem swapMatrix_mulVec (h : i.val + 1 = j) (f : (Fin n → ℤ) → ℂ) :
    swapMatrix i j *ᵥ (fun T => f T.content) = fun T => act i j f T.content := by
  ext T
  simp only [mulVec, dotProduct, swapMatrix, of_apply, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true, act, add_right_inj]
  by_cases hT : T.cell i ≤ T.cell j
  · simp [move_eq_zero_iff.2 ((T.cell_le_cell_iff h).1 hT)]
  · simp only [← T.content_swap h hT, StandardTableau.content_injective.eq_iff, sum_ite_eq', mem_univ, ite_true]

theorem matrix_ext {A B : Matrix (StandardTableau n) (StandardTableau n) ℂ}
    (h : ∀ (f : (Fin n → ℤ) → ℂ) T, (A *ᵥ fun S => f S.content) T = (B *ᵥ fun S => f S.content) T) : A = B := by
  ext T S
  simpa [mulVec, dotProduct, StandardTableau.content_injective.eq_iff] using
    h (fun c => if c = S.content then 1 else 0) T

theorem comp_swap_swap (c : Fin n → ℤ) : (c ∘ swap i j) ∘ swap i j = c := by ext; simp

/-! ## The Coxeter relations -/

theorem swapMatrix_mul_self (h : i.val + 1 = j) : swapMatrix i j * swapMatrix i j = 1 := by
  refine matrix_ext fun f T => ?_
  rw [← mulVec_mulVec, swapMatrix_mulVec h, swapMatrix_mulVec h, one_mulVec]
  simp only [act, comp_swap_swap, Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [stay_comm (T.content i) (T.content j), move_comm (T.content i) (T.content j)]
  linear_combination f T.content * move_sq (T.content i) (T.content j)

theorem swapMatrix_comm (h : i.val + 1 = j) (hjk : j.val < k) (h' : k.val + 1 = l) :
    swapMatrix i j * swapMatrix k l = swapMatrix k l * swapMatrix i j := by
  refine matrix_ext fun f T => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, swapMatrix_mulVec h', swapMatrix_mulVec h, swapMatrix_mulVec h,
    swapMatrix_mulVec h']
  have hk : swap i j k = k := swap_apply_of_ne_of_ne (by omega) (by omega)
  have hl : swap i j l = l := swap_apply_of_ne_of_ne (by omega) (by omega)
  have hi : swap k l i = i := swap_apply_of_ne_of_ne (by omega) (by omega)
  have hj : swap k l j = j := swap_apply_of_ne_of_ne (by omega) (by omega)
  have hc : (T.content ∘ swap i j) ∘ swap k l = (T.content ∘ swap k l) ∘ swap i j :=
    congrArg (fun g : Perm (Fin n) => T.content ∘ g)
      (show swap i j * swap k l = swap k l * swap i j by rw [mul_swap_eq_swap_mul, hk, hl])
  simp only [act, hc, Function.comp_apply, hi, hj, hk, hl]
  ring

theorem swapMatrix_braid (h : i.val + 1 = j) (h' : j.val + 1 = k) :
    swapMatrix i j * swapMatrix j k * swapMatrix i j = swapMatrix j k * swapMatrix i j * swapMatrix j k := by
  refine matrix_ext fun f T => ?_
  simp only [← mulVec_mulVec]
  rw [swapMatrix_mulVec h, swapMatrix_mulVec h', swapMatrix_mulVec h, swapMatrix_mulVec h', swapMatrix_mulVec h,
    swapMatrix_mulVec h']
  have hx := stay_mul (T.content_ne (i := i) (j := j) (by omega) (by omega))
  have hy := stay_mul (T.content_ne (i := j) (j := k) (by omega) (by omega))
  have hz := stay_mul (T.content_ne (i := i) (j := k) (by omega) (by omega))
  dsimp only
  generalize T.content = c at hx hy hz ⊢
  have hk : swap i j k = k := swap_apply_of_ne_of_ne (by omega) (by omega)
  have hi : swap j k i = i := swap_apply_of_ne_of_ne (by omega) (by omega)
  have hc : ((c ∘ swap i j) ∘ swap j k) ∘ swap i j = ((c ∘ swap j k) ∘ swap i j) ∘ swap j k :=
    congrArg (fun g : Perm (Fin n) => c ∘ g)
      (show swap i j * swap j k * swap i j = swap j k * swap i j * swap j k by
        rw [swap_mul_swap_mul_swap (x := i) (by omega) (by omega), swap_comm i j, swap_comm j k,
          swap_mul_swap_mul_swap (by omega) (by omega), Equiv.swap_comm])
  simp only [act, hc, Function.comp_apply, swap_apply_left, swap_apply_right, hi, hk, comp_swap_swap]
  rw [stay_comm (c i) (c j), move_comm (c i) (c j), stay_comm (c j) (c k), move_comm (c j) (c k)]
  have hp := move_sq (c i) (c j)
  have hq := move_sq (c j) (c k)
  generalize stay (c i) (c j) = x, stay (c j) (c k) = y, stay (c i) (c k) = z, move (c i) (c j) = p,
    move (c j) (c k) = q at hx hy hz hp hq ⊢
  have hxyz : x * y = z * (x + y) := by linear_combination y * z * hx + x * z * hy - x * y * hz
  linear_combination ((x - y) * f c + p * f (c ∘ swap i j) - q * f (c ∘ swap j k)) * hxyz + z * f c * (hp - hq)

theorem conjTranspose_swapMatrix : (swapMatrix i j)ᴴ = swapMatrix i j := by
  ext T S
  have hiff : T.content = S.content ∘ swap i j ↔ S.content = T.content ∘ swap i j := by
    constructor <;> intro h <;> rw [h, comp_swap_swap]
  simp only [conjTranspose_apply, swapMatrix, of_apply, star_add, hiff, eq_comm (a := T)]
  congr 1 <;> split_ifs with h
  · simp [h, stay]
  · simp
  · rw [h, move_comm]; simp [move]
  · simp

theorem exists_monoidHom (n : ℕ) : ∃ f : Perm (Fin n) →* Matrix (StandardTableau n) (StandardTableau n) ℂ,
    ∀ i j : Fin n, i.val + 1 = j → f (swap i j) = swapMatrix i j :=
  Perm.exists_monoidHom_of_coxeter _ (fun _ _ => swapMatrix_mul_self) (fun _ _ _ _ => swapMatrix_comm)
    fun _ _ _ => swapMatrix_braid

end Young

open Young

/-! ## The representations -/

/-- Young's orthogonal form, on the tableaux of all shapes at once. -/
def young (n : ℕ) : UnitaryRep (Perm (Fin n)) (StandardTableau n) where
  toFun := (exists_monoidHom n).choose
  map_one' := map_one _
  map_mul' := map_mul _
  map_inv' g := by
    induction g using Perm.adjacent_induction with
    | one => simp
    | adjacent i j h => rw [swap_inv, (exists_monoidHom n).choose_spec i j h, conjTranspose_swapMatrix]
    | mul g h hg hh => rw [_root_.mul_inv_rev, MonoidHom.map_mul, MonoidHom.map_mul, conjTranspose_mul, hg, hh]

theorem young_swap (h : i.val + 1 = j) : young n (swap i j) = swapMatrix i j := (exists_monoidHom n).choose_spec i j h

/-- Tableaux of different shapes are not mixed. -/
theorem young_apply_of_shape_ne (g : Perm (Fin n)) {T S : StandardTableau n} (hTS : T.shape ≠ S.shape) :
    young n g T S = 0 := by
  induction g using Perm.adjacent_induction generalizing T S with
  | one => rw [_root_.map_one, one_apply_ne (mt (congrArg _) hTS)]
  | adjacent i j h =>
    rw [young_swap h, swapMatrix, of_apply, ite_eq_right (mt (congrArg _) hTS.symm), zero_add, ite_eq_right_iff,
      move_eq_zero_iff, ← T.cell_le_cell_iff h]
    intro hS
    by_contra hT
    exact hTS (by rw [StandardTableau.content_injective (hS.trans (T.content_swap h hT).symm), T.shape_swap])
  | mul g h hg hh =>
    rw [_root_.map_mul, mul_apply]
    refine sum_eq_zero fun U _ => ?_
    by_cases hU : T.shape = U.shape
    · rw [hh (hU ▸ hTS), mul_zero]
    · rw [hg hU, zero_mul]

/-- The Specht module of the partition `μ` of `n`, in Young's orthogonal form. It is zero unless `μ.card = n`. -/
def specht (n : ℕ) (μ : YoungDiagram) : UnitaryRep (Perm (Fin n)) (StandardTableau.OfShape n μ) where
  toFun g := of fun T S => young n g T S
  map_one' := by ext T S; simp [one_apply, Subtype.ext_iff]
  map_mul' g h := by
    ext T S
    simp only [of_apply, _root_.map_mul, mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (·.shape = μ), add_eq_left]
    exact sum_eq_zero fun U _ => by rw [young_apply_of_shape_ne h (S.2.symm ▸ U.2), mul_zero]
  map_inv' g := by ext T S; exact congrFun₂ ((young n).map_inv' g) T.1 S.1

theorem specht_apply {μ : YoungDiagram} (g : Perm (Fin n)) (T S : StandardTableau.OfShape n μ) :
    specht n μ g T S = young n g T S := rfl

end UnitaryRep
