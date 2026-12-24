import ShiftConjugacy.Arithmetic.Radical
import ShiftConjugacy.Arithmetic.Casimir
/-!
# The quotient by the radical

The quotient is not built as a ring. An element of Λ has rational coordinates, which vanish exactly on the radical, and
acts on coordinates by a matrix `left` and a matrix `right`. The matrices `left` span a semisimple algebra, and whatever
commutes with them is of the form `right`.
-/
namespace ShiftConjugacy.Arithmetic.Order.Basis
open Matrix Finset
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {O : Order V} (b : O.Basis ι)
  {x y : O.ring} {g g' : Matrix ι ι ℚ}

/-- The coordinates of an element in the basis, modulo the radical. -/
def coord : O.ring →+ ι → ℚ :=
  .mk' (fun x => (fun j => (O.trace (x * b.vector j) : ℚ)) ᵥ* b.gram⁻¹.val) fun x y => by
    simp only [add_mul, map_add, Int.cast_add, ← add_vecMul]; rfl

theorem coord_gram (x : O.ring) (j : ι) : (b.coord x ᵥ* b.gram.val) j = O.trace (x * b.vector j) := by
  rw [coord, AddMonoidHom.mk'_apply, vecMul_vecMul, Units.inv_mul, vecMul_one]

theorem coord_vector (i : ι) : b.coord (b.vector i) = Pi.single i 1 :=
  vecMul_injective_of_isUnit b.gram.isUnit <| funext fun j =>
    (b.coord_gram _ j).trans ((b.gram_apply i j).symm.trans (congrFun (single_one_vecMul i _) j).symm)

theorem coord_eq_zero : b.coord x = 0 ↔ O.Radical x :=
  ⟨fun h => b.radical x fun j => Int.cast_eq_zero.1 ((b.coord_gram x j).symm.trans (by simp [h])),
    fun h => vecMul_injective_of_isUnit b.gram.isUnit <| funext fun j => (b.coord_gram x j).trans (by simp [h _])⟩

theorem coord_sum (z : ι → ℤ) : b.coord (∑ i, z i • b.vector i) = fun i => (z i : ℚ) := by
  simp only [map_sum, map_zsmul, coord_vector]
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem exists_coord {v : ι → ℚ} (h : ∀ i, v i ∈ ints) : ∃ x, b.coord x = v := by
  choose z hz using fun i => mem_ints.1 (h i)
  exact ⟨_, (b.coord_sum z).trans (funext hz)⟩

/-- An additive map that preserves the radical is given by a matrix. -/
theorem coord_map (F : O.ring →+ O.ring) (hF : ∀ x, O.Radical x → O.Radical (F x)) (x : O.ring) :
    b.coord x ᵥ* (of fun i => b.coord (F (b.vector i))) = b.coord (F x) := by
  obtain ⟨N, pos, int⟩ := exists_denominator (b.coord x)
  choose z hz using fun i => mem_ints.1 (int i)
  have := b.coord_eq_zero.2 <| hF (∑ i, z i • b.vector i - N • x) <| b.coord_eq_zero.1 <| by
    rw [map_sub, coord_sum, map_nsmul]; ext i; simp [hz]
  simp only [map_sub, map_sum, map_zsmul, map_nsmul, sub_eq_zero] at this
  ext j
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 pos.ne') ?_
  simpa [vecMul, dotProduct, Finset.sum_apply, hz, Finset.mul_sum, mul_assoc] using congrFun this j

theorem ext_coord (h : ∀ x, b.coord x ᵥ* g = b.coord x ᵥ* g') : g = g' :=
  ext_of_single_vecMul fun i => b.coord_vector i ▸ h _

/-- A matrix that is injective on the quotient is invertible. -/
theorem isUnit_of_coord (h : ∀ x, b.coord x ᵥ* g = 0 → O.Radical x) : IsUnit g := by
  refine isUnit_iff_det_ne_zero.2 fun zero => ?_
  obtain ⟨v, ne, zero⟩ := exists_vecMul_eq_zero_iff.2 zero
  obtain ⟨N, pos, int⟩ := exists_denominator v
  obtain ⟨x, hx⟩ := b.exists_coord (v := (N : ℚ) • v) int
  have := hx.symm.trans (b.coord_eq_zero.2 (h x (by rw [hx, smul_vecMul, zero, smul_zero])))
  exact ne (funext fun i => (mul_eq_zero.1 (congrFun this i)).resolve_left (Nat.cast_ne_zero.2 pos.ne'))

/-- The matrix of x ↦ yx. -/
def left (y : O.ring) : Matrix ι ι ℚ := of fun i => b.coord (y * b.vector i)

theorem coord_left (x y : O.ring) : b.coord x ᵥ* b.left y = b.coord (y * x) :=
  b.coord_map (.mulLeft y) (fun _ h => h.mul_left y) x

/-- The matrix of x ↦ xy. It stands for the image of y in the quotient. -/
def right : O.ring →+* Matrix ι ι ℚ :=
  have acts (x y) : b.coord x ᵥ* (of fun i => b.coord (b.vector i * y)) = b.coord (x * y) :=
    b.coord_map (.mulRight y) (fun _ h => h.mul_right y) x
  { toFun y := of fun i => b.coord (b.vector i * y)
    map_one' := b.ext_coord fun x => by rw [acts, mul_one, vecMul_one]
    map_zero' := b.ext_coord fun x => by rw [acts, mul_zero, map_zero, vecMul_zero]
    map_mul' y z := b.ext_coord fun x => by rw [← vecMul_vecMul, acts, acts, acts, mul_assoc]
    map_add' y z := b.ext_coord fun x => by rw [vecMul_add, acts, acts, acts, mul_add, map_add] }

theorem coord_right (x y : O.ring) : b.coord x ᵥ* b.right y = b.coord (x * y) :=
  b.coord_map (.mulRight y) (fun _ h => h.mul_right y) x

theorem right_eq_zero : b.right x = 0 ↔ O.Radical x :=
  ⟨fun h => b.coord_eq_zero.1 (by rw [← one_mul x, ← coord_right, h, vecMul_zero]),
    fun h => b.ext_coord fun y => by rw [coord_right, vecMul_zero, b.coord_eq_zero.2 (h.mul_left y)]⟩

theorem left_one : b.left 1 = 1 := b.ext_coord fun x => by rw [coord_left, one_mul, vecMul_one]

theorem left_mul (x y : O.ring) : b.left (x * y) = b.left y * b.left x :=
  b.ext_coord fun z => by simp only [← vecMul_vecMul, coord_left, mul_assoc]

theorem left_pow (x : O.ring) (k : ℕ) : b.left (x ^ k) = b.left x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, left_one]
  | succ k ih => rw [pow_succ, left_mul, ih, pow_succ']

theorem commute (x y : O.ring) : Commute (b.right x) (b.left y) :=
  b.ext_coord fun z => by simp only [← vecMul_vecMul, coord_left, coord_right, mul_assoc]

theorem sum_left (y : O.ring) : ∑ j, b.coord y j • b.left (b.vector j) = b.left y := b.ext_coord fun x => by
  simp only [vecMul_sum, vecMul_smul, coord_left]
  rw [← b.coord_right y, vecMul_eq_sum]; rfl

/-- What commutes with multiplication on the left is multiplication on the right, by the image of 1. -/
theorem right_eq (h : ∀ y, Commute g (b.left y)) (one : b.coord x = b.coord 1 ᵥ* g) : b.right x = g := by
  refine b.ext_coord fun y => ?_
  rw [coord_right, ← coord_left, one, vecMul_vecMul, h y, ← vecMul_vecMul, coord_left, mul_one]

/-- The central element, which is now invertible. -/
noncomputable def a : Frame ι :=
  (b.isUnit_of_coord (g := b.right O.a) fun x h => .of_mul (b.coord_eq_zero.1 (b.coord_right x _ ▸ h))).unit

theorem right_a : b.right O.a = b.a.val := rfl

theorem central (x : O.ring) : Commute b.a.val (b.right x) := (O.central x).map b.right

/-- The trace form of the regular representation is non-degenerate too. An element of its kernel generates a nil ideal
of the quotient. -/
theorem isUnit_regularGram : IsUnit (of fun i j => (b.left (b.vector i) * b.left (b.vector j)).trace) := by
  refine b.isUnit_of_coord fun x h => ?_
  have basis (j) : (b.left x * b.left (b.vector j)).trace = 0 := by
    simp only [← b.sum_left x, Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul]; exact congrFun h j
  have all (y) : (b.left x * b.left y).trace = 0 := by
    simp only [← b.sum_left y, Finset.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, basis, smul_zero, sum_const_zero]
  refine radical_of_pow fun y => (nilpotent_of_traces (b.left (x * y)) fun k => ?_).imp fun k zero => ?_
  · rw [← left_pow, pow_succ', mul_assoc, left_mul, trace_mul_comm, all]
  · rw [← b.coord_eq_zero, ← mul_one (_ ^ k), ← coord_left, left_pow, zero, vecMul_zero]

/-- The Gram matrix of this form. -/
noncomputable def regularGram : Frame ι := b.isUnit_regularGram.unit

/-- The basis that is dual to the matrices `left` of the basis vectors. -/
noncomputable def dual (i : ι) : Matrix ι ι ℚ := ∑ j, b.regularGram⁻¹.val i j • b.left (b.vector j)

theorem isCasimir : IsCasimir (fun i => b.left (b.vector i)) b.dual :=
  isCasimir_dual (fun _ _ => (b.left_mul ..).symm.trans (b.sum_left _).symm) ⟨_, (b.sum_left 1).trans b.left_one⟩
    b.regularGram fun _ _ => rfl

theorem commute_dual (x : O.ring) (i : ι) : Commute (b.right x) (b.dual i) :=
  .sum_right _ _ _ fun _ _ => (b.commute ..).smul_right _

end ShiftConjugacy.Arithmetic.Order.Basis
