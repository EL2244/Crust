import MatrixMortality.Definitions

/-!
# The group ℤ² ⋊ SL₂(ℤ) and the elements λ (Section 7.1)

The proof works in the semidirect product, which acts on ℤ² by affine maps, and passes to `3 × 3` matrices at the end.
The subscripts of the paper matter only modulo 2, and are Booleans here, with `true` for odd. So `i + 1` is `!i`.
-/

namespace MatrixMortality.SL3

open MatrixGroups SemidirectProduct
open Matrix.SpecialLinearGroup (transvection transvection_coe transvection_add transvection_inv)

/-- The usual action of SL₂(ℤ) on ℤ², in the multiplicative notation that semidirect products use. -/
def action : SL(2, ℤ) →* MulAut (Multiplicative (Fin 2 → ℤ)) :=
  (MulAutMultiplicative _).symm.toMonoidHom.comp (DistribMulAction.toAddAut _ _)

/-- The group ℤ² ⋊ SL₂(ℤ) of the pairs `(h, v)`. -/
abbrev Affine : Type := Multiplicative (Fin 2 → ℤ) ⋊[action] SL(2, ℤ)

/-- The translation `(I, v)`. -/
abbrev shift (v : Fin 2 → ℤ) : Affine := inl (.ofAdd v)

/-- The linear part `h` of `(h, v)`. -/
abbrev linear : Affine →* SL(2, ℤ) := rightHom

/-- The translation part `v` of `(h, v)`. -/
def translation (g : Affine) : Fin 2 → ℤ := g.left.toAdd

instance : SMul Affine (Fin 2 → ℤ) := ⟨fun g v => translation g + linear g • v⟩

theorem Affine.smul_def (g : Affine) (v : Fin 2 → ℤ) : g • v = translation g + linear g • v := rfl

theorem translation_mul (g h : Affine) : translation (g * h) = g • translation h := rfl

@[simp] theorem translation_one : translation 1 = 0 := rfl

@[simp] theorem translation_shift (v : Fin 2 → ℤ) : translation (shift v) = v := rfl

theorem translation_eq_smul_zero (g : Affine) : translation g = g • (0 : Fin 2 → ℤ) := by simp [Affine.smul_def]

theorem shift_mul_linear (g : Affine) : shift (translation g) * inr (linear g) = g := inl_left_mul_inr_right g

instance : MulAction Affine (Fin 2 → ℤ) where
  one_smul v := by simp [Affine.smul_def]
  mul_smul g h v := by simp only [Affine.smul_def, translation_mul, map_mul, mul_smul, smul_add, add_assoc]

/-! ## The `3 × 3` matrices -/

/-- The matrix with the blocks `h`, `v`, 0 and 1. -/
def toMatrix : Affine →* Mat 3 ℤ where
  toFun g := !![g.right 0 0, g.right 0 1, translation g 0; g.right 1 0, g.right 1 1, translation g 1; 0, 0, 1]
  map_one' := by decide
  map_mul' g h := by
    simp [translation_mul, Affine.smul_def, Matrix.SpecialLinearGroup.smul_def, Matrix.mul_apply, add_assoc,
      add_comm (translation g _), -Matrix.add_cons]

theorem toMatrix_shift (v : Fin 2 → ℤ) : toMatrix (shift v) = !![1, 0, v 0; 0, 1, v 1; 0, 0, 1] := rfl

theorem toMatrix_injective : Function.Injective toMatrix := fun g g' h => by
  have entry (i j) := congrFun (congrFun h i) j
  ext i j
  · fin_cases i
    exacts [entry 0 2, entry 1 2]
  · fin_cases i <;> fin_cases j
    exacts [entry 0 0, entry 0 1, entry 1 0, entry 1 1]

theorem toMatrix_mem (g : Affine) : toMatrix g ∈ ASL₂ :=
  ⟨by simpa [toMatrix, Matrix.det_fin_three] using (Matrix.det_fin_two _).symm.trans g.right.det_coe, rfl⟩

/-- The matrices in `ASL₂` are exactly those of the semidirect product. -/
theorem range_toMatrix : Set.range toMatrix = ASL₂ := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 toMatrix_mem) ?_
  rintro A ⟨det, row⟩
  refine ⟨⟨.ofAdd ![A 0 2, A 1 2], ⟨!![A 0 0, A 0 1; A 1 0, A 1 1], ?_⟩⟩, ?_⟩
  · simpa [Matrix.det_fin_three, row] using det
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, translation, row]

/-! ## Shears -/

/-- The vector `p φ_i + q φ_{i+1}`. -/
def vec : (i : Bool) → (p q : ℤ) → Fin 2 → ℤ
  | true, p, q => ![p, q]
  | false, p, q => ![q, p]

variable {i : Bool} {p q p' q' k l : ℤ} {v : Fin 2 → ℤ}

theorem vec_not : vec (!i) p q = vec i q p := by cases i <;> rfl

theorem vec_inj : vec i p q = vec i p' q' ↔ p = p' ∧ q = q' := by cases i <;> simp [vec, and_comm]

@[simp] theorem vec_zero : vec i 0 0 = 0 := by cases i <;> simp [vec]

theorem exists_vec (i : Bool) (v : Fin 2 → ℤ) : ∃ p q, v = vec i p q := by
  cases i <;> exact ⟨_, _, (FinVec.etaExpand_eq v).symm⟩

/-- The shear `R_i^k`. -/
def R : (i : Bool) → (k : ℤ) → SL(2, ℤ)
  | true, k => transvection zero_ne_one k
  | false, k => transvection one_ne_zero k

theorem R_add : R i (k + l) = R i k * R i l := by cases i <;> simp [R, transvection_add]

theorem R_inv : (R i k)⁻¹ = R i (-k) := by cases i <;> simp [R, transvection_inv]

theorem R_pow (n : ℕ) : R i k ^ n = R i (n * k) := by
  induction n with
  | zero => cases i <;> simp [R]
  | succ n ih => simp [pow_succ, ih, R_add, add_mul]

theorem R_smul : R i k • v = cond i ![v 0 + k * v 1, v 1] ![v 0, k * v 0 + v 1] := by
  cases i <;> simp [R, Matrix.SpecialLinearGroup.smul_def, transvection_coe]

/-! ## The elements λ -/

/-- A sign `ε = ±1` is a Boolean, with `true` for `+1`. -/
@[simp] def sign : Bool → ℤ
  | true => 1
  | false => -1

/-- The element `λ_i(ε, α, β)`, with `K = 400`. -/
def lambda (i ε : Bool) (α β : ℤ) : Affine := ⟨.ofAdd (vec i (α + sign ε * 400 * β) (2 * β)), R i (sign ε * 400)⟩

variable {ε : Bool} {α β : ℤ}

theorem linear_lambda : linear (lambda i ε α β) = R i (sign ε * 400) := rfl

theorem translation_lambda : translation (lambda i ε α β) = vec i (α + sign ε * 400 * β) (2 * β) := rfl

theorem lambda_zero : lambda i ε 0 0 = inr (R i (sign ε * 400)) := by simp [lambda]

theorem lambda_smul : lambda i ε α β • vec i p q = vec i (p + α + sign ε * 400 * (q + β)) (q + 2 * β) := by
  rw [Affine.smul_def, linear_lambda, translation_lambda, R_smul]
  cases i <;> simp [vec, -sign] <;> grind

/-- **One block** (compare Lemma 7.1). It contributes `α x` to its own digit and `β x` to each of its neighbours. The
number `q + β x`, which is multiplied by the partial quotient `ε K x`, is the carry at this position. -/
theorem lambda_pow_smul (x : ℕ) :
    lambda i ε α β ^ x • vec i p q = vec i (p + α * x + sign ε * 400 * x * (q + β * x)) (q + 2 * β * x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ', mul_smul, ih, lambda_smul]
    push_cast
    congr 1 <;> ring

end MatrixMortality.SL3
