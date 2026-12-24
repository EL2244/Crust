import Tanner.Girth.Words
import Tanner.SquareZero
import Tanner.Truncated

/-!
# The group of `H (q, s, m)`

In a product of `n ≤ m` matrices `1 + t z Z_θ`, the coefficient of `z ^ n` is the product of the `t Z_θ`. These have
rank one, and none of them kills the image of the next if their directions differ. So there is no short relation. On the
other hand, the group is small because its matrices have determinant `1`.
-/

noncomputable section

namespace Tanner.LargeGirth
open Truncated

variable {F : Type} [Field F] {s m : ℕ} {θ : Fin s → F}

theorem Z_mul_self {R : Type} [CommRing R] (θ : R) : Z θ * Z θ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply] <;> ring

/-- The first component of `g`. -/
def matrix (g : group m θ) : Matrix (Fin 2) (Fin 2) (Truncated F m) := g.1.1

/-- The second component `x (g)` of `g`. -/
def counters (g : group m θ) : Fin s → F := g.1.2.toAdd

@[simp] theorem matrix_one : matrix (1 : group m θ) = 1 := rfl

@[simp] theorem matrix_mul (g g' : group m θ) : matrix (g * g') = matrix g * matrix g' := rfl

theorem matrix_steps (i : Fin s) (t : F) :
    matrix (steps m θ i t) = 1 + (t • z : Truncated F m) • Z (algebraMap F (Truncated F m) (θ i)) := rfl

@[simp] theorem counters_one : counters (1 : group m θ) = 0 := rfl

@[simp] theorem counters_mul (g g' : group m θ) : counters (g * g') = counters g + counters g' := rfl

@[simp] theorem counters_steps (i : Fin s) (t : F) : counters (steps m θ i t) = Pi.single i t := rfl

theorem ext {g g' : group m θ} (h : matrix g = matrix g') (h' : counters g = counters g') : g = g' :=
  Subtype.ext (Prod.ext (Subtype.ext h) h')

variable (m θ) in
/-- With a block `!![1, xᵢ; 0, 1]` for each counter, the steps take the form `1 + t Nᵢ`. -/
theorem isSquareZero [Finite F] : IsSquareZero (steps m θ) := by
  let blocks : group m θ →* Matrix (Fin 2) (Fin 2) (Truncated F m) × (Fin s → Matrix (Fin 2) (Fin 2) F) :=
    { toFun g := (matrix g, fun j => 1 + counters g j • Z (0 : F))
      map_one' := Prod.ext rfl (funext fun j => by simp)
      map_mul' g g' := Prod.ext rfl (funext fun j => (one_add_smul_mul (Z_mul_self (0 : F)) _ _).symm) }
  refine .of_algebra blocks (fun i => ((z : Truncated F m) • Z (algebraMap F (Truncated F m) (θ i)), Pi.single i (Z 0)))
    (fun g g' same => ext (congrArg Prod.fst same) (funext fun j => ?_))
    (fun i => Prod.ext ?_ (funext fun j => ?_)) fun i t => Prod.ext ?_ (funext fun j => ?_)
  · simpa [blocks, Z] using congrArg (·.2 j 0 1) same
  · rw [Prod.fst_mul, Matrix.smul_mul, Matrix.mul_smul, Z_mul_self, smul_zero, smul_zero, Prod.fst_zero]
  · by_cases h : j = i <;> simp [h, Z_mul_self]
  · exact (matrix_steps i t).trans (congrArg _ (smul_assoc ..))
  · by_cases h : j = i <;> simp [blocks, h]

/-! ## No short relations -/

/-- The coefficient of `z ^ n` in the matrix of `g`. -/
def coeffs (n : ℕ) (g : group m θ) : Matrix (Fin 2) (Fin 2) F := (matrix g).map (coeff n)

theorem coeffs_one (n : ℕ) : coeffs n (1 : group m θ) = if n = 0 then 1 else 0 := by
  split_ifs with hn <;> ext a c <;> simp [coeffs, Matrix.one_apply, apply_ite (coeff _), coeff_one, hn]

theorem matrix_steps_mul (i : Fin s) (t : F) (g : group m θ) (a c : Fin 2) :
    matrix (steps m θ i t * g) a c = matrix g a c + z * ∑ b, (t * Z (θ i) a b) • matrix g b c := by
  rw [matrix_mul, matrix_steps, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  fin_cases a <;> simp [Z, Algebra.smul_def (R := F)] <;> ring

theorem coeffs_zero_steps_mul (i : Fin s) (t : F) (g : group m θ) : coeffs 0 (steps m θ i t * g) = coeffs 0 g := by
  have : coeff 0 (z : Truncated F m) = 0 := by simpa using coeff_z_pow (F := F) m.zero_le 1
  ext a c
  simp only [coeffs, Matrix.map_apply, matrix_steps_mul, map_add, coeff_zero_mul, this, zero_mul, add_zero]

theorem coeffs_succ_steps_mul {n : ℕ} (hn : n + 1 ≤ m) (i : Fin s) (t : F) (g : group m θ) :
    coeffs (n + 1) (steps m θ i t * g) = coeffs (n + 1) g + t • Z (θ i) * coeffs n g := by
  have shift (x : Truncated F m) : coeff (n + 1) (z * x) = coeff n x := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← pow_one z, z_pow, ← map_mul, coeff_mk hn, coeff_mk (by omega), pow_one, Polynomial.coeff_X_mul]
  ext a c
  simp only [coeffs, Matrix.map_apply, matrix_steps_mul, map_add, shift, map_sum, map_smul]
  rfl

/-- A product of `n` steps has degree at most `n` in `z`. -/
theorem coeffs_of_length_lt {w : List (Fin s × F)} {n : ℕ} (hw : w.length < n) (hn : n ≤ m) :
    coeffs n (wordValue (steps m θ) w) = 0 := by
  induction w generalizing n with
  | nil => exact (coeffs_one n).trans (ite_eq_right hw.ne')
  | cons x w ih =>
    rw [List.length_cons] at hw
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [wordValue_cons, coeffs_succ_steps_mul hn, ih (by omega) hn, ih (by omega) (by omega), mul_zero, add_zero]

/-- The top coefficient of a reduced word has a column that points in the direction of the first letter. -/
theorem top_column (hθ : θ.Injective) {x : Fin s × F} {w : List (Fin s × F)} (reduced : IsReduced (x :: w))
    (short : w.length + 1 ≤ m) :
    ∃ c ≠ 0, coeffs (w.length + 1) (wordValue (steps m θ) (x :: w)) 0 1 = c ∧
      coeffs (w.length + 1) (wordValue (steps m θ) (x :: w)) 1 1 = c * θ x.1 := by
  induction w generalizing x with
  | nil =>
    rw [wordValue_cons, coeffs_succ_steps_mul short]
    exact ⟨x.2, reduced.1 x List.mem_cons_self, by simp [coeffs_one, Z]⟩
  | cons y w ih =>
    obtain ⟨c, hc, top, bottom⟩ := ih reduced.tail (Nat.le_of_succ_le short)
    have turn : θ y.1 - θ x.1 ≠ 0 := sub_ne_zero.2 (hθ.ne ((List.isChain_cons.1 reduced.2).1 y.1 rfl).symm)
    rw [wordValue_cons, coeffs_succ_steps_mul short, coeffs_of_length_lt (Nat.lt_succ_self _) short, zero_add]
    refine ⟨x.2 * (θ y.1 - θ x.1) * c, mul_ne_zero (mul_ne_zero (reduced.1 x List.mem_cons_self) turn) hc, ?_⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, List.length_cons, top, bottom]
    constructor <;> simp [Z] <;> ring

theorem isFreeUpTo (hθ : θ.Injective) : IsFreeUpTo (steps m θ) m
  | [], _, _, _ => rfl
  | _ :: _, reduced, short, value => by
    obtain ⟨c, hc, top, -⟩ := top_column hθ reduced short
    rw [value, coeffs_one] at top
    exact (hc top.symm).elim

/-! ## The size of the group -/

variable [Fintype F]

theorem exists_word (g : group m θ) : ∃ w, wordValue (steps m θ) w = g := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, t, rfl⟩ := h
    exact ⟨[(i, t)], mul_one _⟩
  | one => exact ⟨[], rfl⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨⟨v, hv⟩, w, hw⟩ := h, h'
    exact ⟨v ++ w, by rw [wordValue_append, hv, hw]; rfl⟩
  | inv _ _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨wordInverse w, by rw [wordValue_wordInverse (isSquareZero m θ).map_add, hw]; rfl⟩

/-- Every matrix in the group is `1` modulo `z`. -/
theorem coeffs_zero (g : group m θ) : coeffs 0 g = 1 := by
  obtain ⟨w, rfl⟩ := exists_word g
  induction w with
  | nil => exact coeffs_one 0
  | cons x w ih => rwa [wordValue_cons, coeffs_zero_steps_mul]

/-- An element is determined by its counters and by three entries, each with `m` free coefficients. -/
theorem card_le : Fintype.card (group m θ) ≤ Fintype.card F ^ (3 * m + s) := by
  let free (g : group m θ) (a c : Fin 2) (n : Fin m) : F := coeffs (n + 1) g a c
  have injective : Function.Injective fun g => (free g 0 0, free g 0 1, free g 1 0, counters g) := fun g g' same => by
    simp only [Prod.mk.injEq] at same
    have entry {a c : Fin 2} (h : free g a c = free g' a c) : matrix g a c = matrix g' a c := Truncated.ext fun
      | 0, _ => congrFun₂ ((coeffs_zero g).trans (coeffs_zero g').symm) a c
      | n + 1, hn => congrFun h ⟨n, hn⟩
    have unit : IsUnit (matrix g' 0 0) := isUnit_of_coeff_zero_eq_one (congrFun₂ (coeffs_zero g') 0 0)
    have det : (matrix g).det = (matrix g').det := g.1.1.det_coe.trans g'.1.1.det_coe.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two, entry same.1, entry same.2.1, entry same.2.2.1, sub_left_inj] at det
    refine ext (Matrix.ext fun a c => ?_) same.2.2.2
    fin_cases a <;> fin_cases c
    exacts [entry same.1, entry same.2.1, entry same.2.2.1, unit.mul_left_cancel det]
  refine (Fintype.card_le_of_injective _ injective).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

omit [Fintype F] in
theorem counters_surjective : Function.Surjective (counters : group m θ → Fin s → F) := fun x => by
  rw [← Finset.univ_sum_single x]
  refine Finset.sum_induction _ (fun y => ∃ g : group m θ, counters g = y) ?_ ⟨1, rfl⟩
    fun i _ => ⟨steps m θ i (x i), rfl⟩
  rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
  exact ⟨g * g', rfl⟩

end Tanner.LargeGirth
