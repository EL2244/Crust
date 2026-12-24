import LpnToLwe.Determinant.Shears

/-!
# The derivative of one minor

A minor of the first `i` columns does not depend on column `i`, and a minor of the first `i + 1` columns is linear in
it. Neither changes when a multiple of one of its columns is added to another.
-/

noncomputable section
namespace LpnToLwe.Determinant
open Finset Polynomial Function Matrix

variable {K ρ : Type} [Field K] (rows : ℕ → ρ) {n i p : ℕ}

/-- The minor of the first `n` columns of `z` on the first `n` of the given rows. -/
def minor (n : ℕ) (z : ℕ → ρ → K) : K := det (.of fun a b : Fin n => z a (rows b))

/-- Adding to some columns of a minor a multiple of its next column is multiplication by a unitriangular matrix. -/
theorem minor_congr (c : ℕ → K) {z z' : ℕ → ρ → K}
    (h : ∀ a < n, z' a = z a ∨ a + 1 < n ∧ z' a = z a + c a • z (a + 1)) : minor rows n z' = minor rows n z := by
  classical
  let N : Matrix (Fin n) (Fin n) K := .of fun a b => if z' a = z a then 0 else if b.val = a + 1 then c a else 0
  have triangular : det (1 + N) = 1 := by
    rw [det_of_isUpperTriangular fun a b (lt : b < a) => by simp [N, lt.ne', show b.val ≠ a + 1 by omega]]
    simp [N]
  rw [← one_mul (minor rows n z), ← triangular, minor, minor, ← det_mul, Matrix.add_mul, Matrix.one_mul]
  congr 1
  ext a b
  by_cases same : z' a = z a
  · simp [N, Matrix.mul_apply, same]
  · obtain ⟨lt, eq⟩ := (h a a.2).resolve_left same
    have next (k : Fin n) : k.val = a + 1 ↔ k = ⟨a + 1, lt⟩ := by simp [Fin.ext_iff]
    simpa [N, Matrix.mul_apply, same, next] using congrFun eq (rows b)

/-- A minor as a linear function of its column `a`. -/
def minorMap {a : ℕ} (ha : a < n) (z : ℕ → ρ → K) : (ρ → K) →ₗ[K] K :=
  detRowAlternating.toLinearMap (fun a b : Fin n => z a (rows b)) ⟨a, ha⟩ ∘ₗ .funLeft K K fun b : Fin n => rows b

theorem minorMap_apply {a : ℕ} (ha : a < n) (z : ℕ → ρ → K) (v : ρ → K) :
    minorMap rows ha z v = minor rows n (update z a v) := by
  refine congrArg detRowAlternating (funext₂ fun k b => ?_)
  by_cases h : k.val = a <;> simp [update_apply, Fin.ext_iff, h]

theorem minor_update_add_smul {a : ℕ} (ha : a < n) (z : ℕ → ρ → K) (u v : ρ → K) (c : K) :
    minor rows n (update z a (u + c • v)) =
      (C (minor rows n (update z a v)) * X + C (minor rows n (update z a u))).eval c := by
  simp only [← minorMap_apply rows ha, map_add, map_smul, eval_add, eval_mul, eval_C, eval_X, smul_eq_mul]
  ring

/-- Expansion along a last column that is a unit vector and meets at most the last row. -/
theorem minor_update_single [DecidableEq ρ] (z : ℕ → ρ → K) {k : ρ} (h : ∀ b < i, rows b ≠ k) :
    minor rows (i + 1) (update z i (Pi.single k 1)) = if rows i = k then minor rows i z else 0 := by
  have rest : (Matrix.of fun a b : Fin (i + 1) => update z i (Pi.single k 1) a (rows b)).submatrix
      Fin.castSucc Fin.castSucc = .of fun a b : Fin i => z a (rows b) := Matrix.ext fun a b => by simp [a.2.ne]
  rw [minor, det_succ_row _ (Fin.last i), Fin.sum_univ_castSucc, sum_eq_zero fun b _ => by simp [h b b.2],
    Fin.succAbove_last, rest]
  by_cases last : rows i = k <;> simp [last, minor, ← two_mul, pow_mul]

/-! ## Along a shear -/

/-- While column `i` is held fixed, a shear that does not move column `i - 1` has no effect. -/
theorem minor_shear_fixed (hn : n = i ∨ n = i + 1) (hp : i = 0 ∨ i % 2 = p % 2) (c : ℕ → K) (z : ℕ → ρ → K)
    (v : ρ → K) : minor rows n (update (shear p c z) i v) = minor rows n (update z i v) := by
  refine minor_congr rows c fun a ha => ?_
  by_cases last : a = i
  · simp [last]
  by_cases parity : a % 2 = p % 2
  · exact .inr ⟨by omega, by simp [shear, last, parity, show a + 1 ≠ i by omega]⟩
  · simp [shear, last, parity]

/-- A shear that does move column `i - 1` has only that effect. -/
theorem minor_shear_moving (hn : n = i + 1 ∨ n = i + 2) (hp : i % 2 = p % 2) (c : ℕ → K) (z : ℕ → ρ → K)
    (v : ρ → K) : minor rows n (update (shear p c z) (i + 1) v) =
      minor rows n (update (update z (i + 1) v) i (z i + c i • z (i + 1))) := by
  refine minor_congr rows c fun a ha => ?_
  obtain rfl | rfl | early : a = i + 1 ∨ a = i ∨ a < i := by omega
  · simp
  · simp [shear, hp]
  by_cases parity : a % 2 = p % 2
  · exact .inr ⟨by omega, by simp [shear, parity, early.ne, show a ≠ i + 1 by omega, show a + 1 ≠ i by omega]⟩
  · simp [shear, parity, early.ne, show a ≠ i + 1 by omega]

theorem degreeAlong_minor_update (hn : n = i ∨ n = i + 1) (v : ρ → K) :
    DegreeAlong i 1 fun z => minor rows n (update z i v) := fun p z => by
  by_cases hp : i = 0 ∨ i % 2 = p % 2
  · exact ⟨C (minor rows n (update z i v)), by simp, fun c => by simp [minor_shear_fixed rows hn hp]⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [moved, ite_eq_right (by omega)]
  exact ⟨_, natDegree_linear_le, fun c =>
    (minor_shear_moving rows hn (by omega) c z v).trans (minor_update_add_smul rows (by omega) _ _ _ _)⟩

/-- A minor of the first `i` columns has derivative zero in column `i`. -/
theorem differentiates_minor (i : ℕ) (v : ρ → K) : Differentiates i 1 (0 : K) v (minor rows i) fun _ => 0 := by
  have eq (z : ℕ → ρ → K) : minor rows i (update z i 0) = minor rows i z :=
    minor_congr rows 0 fun a ha => .inl (update_of_ne ha.ne _ _)
  refine ⟨0, ⟨by simp, by simp, fun z => ⟨C (minor rows i z), by simp, by simp, fun c => ?_⟩,
    by simpa only [eq] using degreeAlong_minor_update (K := K) (i := i) rows (.inl rfl) 0, fun _ => .const 0⟩,
    fun _ => rfl⟩
  rw [← eq, minor_shear_fixed rows (.inl rfl) (.inr rfl), eq, eval_C]

/-- To differentiate a minor of the first `i + 1` columns, replace column `i` by the direction. -/
theorem differentiates_minor_succ (i : ℕ) (v : ρ → K) :
    Differentiates i 1 (1 : K) v (minor rows (i + 1)) fun z => minor rows (i + 1) (update z i v) := by
  have line {p} (hp : i % 2 = p % 2) (z : ℕ → ρ → K) (c : ℕ → K) : minor rows (i + 1) (shear p c z) =
      (C (minor rows (i + 1) (update z i (z (i + 1)))) * X + C (minor rows (i + 1) (update z i (z i)))).eval (c i) := by
    rw [← update_eq_self i (shear p c z), minor_shear_fixed rows (.inr rfl) (.inr hp), shear, ite_eq_left hp,
      minor_update_add_smul rows i.lt_add_one]
  refine ⟨minorMap rows i.lt_add_one, ⟨fun z a ha => ?_, by simp [minorMap_apply],
    fun z => ⟨_, natDegree_linear_le, ?_, line rfl z⟩, fun p z => ?_,
    fun v => by simpa only [minorMap_apply] using degreeAlong_minor_update (i := i) rows (.inr rfl) v⟩,
    fun z => minorMap_apply rows _ z v⟩
  · rw [minorMap_apply]
    exact det_zero_of_row_eq (i := ⟨a, by omega⟩) (j := Fin.last i) (by simp [Fin.ext_iff, ha.ne])
      (by ext; simp [ha.ne])
  · simp [minorMap_apply]
  by_cases hp : i % 2 = p % 2
  · rw [moved, ite_eq_left hp]
    exact ⟨_, natDegree_linear_le, line hp z⟩
  · obtain ⟨P, degree, hP⟩ := degreeAlong_minor_update (i := i) rows (.inr rfl) (z i) p z
    refine ⟨P, degree, fun c => ?_⟩
    rw [← update_eq_self i (shear p c z), shear, ite_eq_right hp]
    exact hP c

end LpnToLwe.Determinant
