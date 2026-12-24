import Shared.LinearAlgebra.Rank
import TensorIsomorphism.Basic.Fields
import TensorIsomorphism.Definitions.ThreeLadders

/-!
# The linear algebra that the three ladders share

This file says what the choices in the moves achieve, and that they take polynomial time. The reason why a Drop lowers
the rank, for tensors and for forms, is `rank_mul_le_pred`.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Module Matrix
open scoped Matrix.Module

/-! ## Masks -/

theorem unif_map_of_injective {X : Type} [Finite X] [Nonempty X] {f : X → X} (h : f.Injective) :
    (unif X).map f = unif X :=
  law_bijective (Finite.injective_iff_bijective.1 h)

/-- Masks erase history, because a uniform mask times a fixed one is uniform. -/
theorem erases_of_product {G X : Type} [Finite G] [Nonempty G] {mask : G → X → X} {h : G} {x : X} (times : G → G)
    (injective : times.Injective) (eq : ∀ g, mask g (mask h x) = mask (times g) x) :
    law (mask · (mask h x)) = law (mask · x) :=
  (law_congr eq).trans (law_comp (unif_map_of_injective injective) (mask · x))

section Algebra
variable {F : GF} {V : Type} [AddCommGroup V] [Module F V] {k l m n r : ℕ}

/-! ## Entries and columns -/

theorem orZero_of_lt {Z : Type} [Zero Z] (x : Fin n → Z) {i : ℕ} (h : i < n) : orZero x i = x ⟨i, h⟩ := dite_eq_left h
theorem orZero_of_le {Z : Type} [Zero Z] (x : Fin n → Z) {i : ℕ} (h : n ≤ i) : orZero x i = 0 := dite_eq_right (by omega)
@[simp] theorem orZero_val {Z : Type} [Zero Z] (x : Fin n → Z) (i : Fin n) : orZero x i = x i := dite_eq_left i.2

theorem unitVector_val (i : Fin n) : (unitVector i : Fin n → F) = Pi.single i 1 := by
  funext j
  simp only [unitVector, Pi.single_apply, Fin.ext_iff]

theorem unitVector_ne_zero {u : ℕ} (h : u < n) : (unitVector u : Fin n → F) ≠ 0 := fun eq => by
  simpa [unitVector] using congrFun eq ⟨u, h⟩

theorem dotProduct_unitVector (x : Fin n → F) (u : ℕ) : x ⬝ᵥ unitVector u = orZero x u := by
  by_cases h : u < n
  · rw [orZero_of_lt x h, unitVector_val ⟨u, h⟩, dotProduct_single, mul_one]
  · rw [orZero_of_le x (by omega)]
    exact Finset.sum_eq_zero fun i _ => by rw [unitVector, ite_eq_right (by omega), mul_zero]

theorem mulVec_unitVector (M : Mat F m n) (u : ℕ) : M *ᵥ unitVector u = column M u :=
  funext fun i => dotProduct_unitVector (M i) u

theorem orZero_firstNonzero [DecidableEq V] {x : Fin n → V} (h : x ≠ 0) : orZero x (firstNonzero x) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  unfold firstNonzero
  cases found : Fin.find? fun u : Position n => orZero x u ≠ 0 with
  | none => exact absurd (by simpa using Fin.find?_eq_none_iff.1 found ⟨i, by omega⟩) hi
  | some u => simpa using (Fin.find?_eq_some_iff.1 found).1

theorem column_firstNonzeroColumn {M : Mat F m n} (h : M ≠ 0) : column M (firstNonzeroColumn M) ≠ 0 := by
  have eq (u : ℕ) : column M u = orZero M.col u := by
    funext i
    by_cases lt : u < n <;> simp [column, orZero, lt]
  rw [eq]
  exact orZero_firstNonzero fun zero => h (Matrix.ext fun i j => congrFun (congrFun zero j) i)

/-- **A projection that sends a nonzero column to zero lowers the rank.** -/
theorem rank_mul_le_pred {P : Mat F l m} {E : Mat F m n} (h : P *ᵥ column E (firstNonzeroColumn E) = 0) :
    (P * E).rank ≤ E.rank - 1 := by
  by_cases zero : E = 0
  · simp [zero]
  have larger : LinearMap.ker E.mulVecLin < LinearMap.ker (P * E).mulVecLin := by
    refine lt_of_le_not_ge (fun x (hx : E *ᵥ x = 0) => ?_) fun le => column_firstNonzeroColumn zero ?_
    · show (P * E) *ᵥ x = 0
      rw [← mulVec_mulVec, hx, mulVec_zero]
    · rw [← mulVec_unitVector] at h ⊢
      exact le (show (P * E) *ᵥ _ = 0 by rw [← mulVec_mulVec, h])
  have := Submodule.finrank_lt_finrank_of_lt larger
  have := E.rank_add_finrank_ker
  have := (P * E).rank_add_finrank_ker
  omega

/-! ## Echelon bases -/

theorem echelonBasis_mem (U : Submodule F (Fin m → F)) (i : Fin r) : echelonBasis U r i ∈ U := by
  show List.getD _ _ _ ∈ U
  rw [List.getD_eq_getElem?_getD]
  cases entry : ((List.ofFn fun j => echelon U j).filter (· ≠ 0))[i.val]? with
  | none => exact U.zero_mem
  | some x =>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_filter.1 (List.mem_of_getElem? entry)).1
    exact echelon_mem U j

theorem rank_echelonBasis {U : Submodule F (Fin m → F)} (le : r ≤ finrank F U) : (echelonBasis U r).rank = r := by
  let pivots := (List.finRange m).filter (echelon U · ≠ 0)
  have spans : U ≤ Submodule.span F (Set.range fun i : Fin pivots.length => echelon U pivots[i.val]) := by
    refine (span_echelon U).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    by_cases zero : echelon U j = 0
    · simp [zero]
    · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (show j ∈ pivots by simpa [pivots] using zero)
      exact Submodule.subset_span ⟨⟨i, lt⟩, rfl⟩
  have enough : r ≤ pivots.length :=
    le.trans ((Submodule.finrank_mono spans).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _)))
  let pivot (i : Fin r) : Fin m := pivots[i.val]'(by omega)
  have rows (i : Fin r) : echelonBasis U r i = echelon U (pivot i) := by
    show List.getD _ _ _ = _
    rw [List.ofFn_eq_map, List.filter_map]
    show (pivots.map _).getD _ _ = _
    simp [pivot, List.getElem?_eq_getElem (i.2.trans_le enough)]
  have isPivot (i : Fin r) : IsPivot U (pivot i) := by
    by_contra no
    exact of_decide_eq_true (List.mem_filter.1 (show pivot i ∈ pivots from List.getElem_mem _)).2
      (echelon_of_not_isPivot U no)
  have distinct : Function.Injective pivot := fun i j eq =>
    Fin.ext (((List.nodup_finRange m).filter _).getElem_inj_iff.1 eq)
  -- Reading off the entries at the pivots is a right inverse.
  refine (rank_eq_card_height_iff_exists_right_inverse.2 ⟨of fun j i => if j = pivot i then 1 else 0, ?_⟩).trans
    (Fintype.card_fin r)
  ext i j
  simp only [Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, rows,
    echelon_pivot U _ (isPivot j), distinct.eq_iff, Matrix.one_apply, @eq_comm _ j i]

theorem orthogonalTo_mulVec (c : Fin k → Fin m → F) (r : ℕ) (j : Fin k) : orthogonalTo c r *ᵥ c j = 0 :=
  funext fun i => (dotProduct_comm ..).trans (congrFun (echelonBasis_mem (LinearMap.ker (of c).mulVecLin) i) j)

/-- If there is room, the rows are independent. So the matrix is onto, and `genInverse` gives a right inverse. -/
theorem orthogonalTo_mul_genInverse (c : Fin k → Fin m → F) (le : r ≤ m - k) :
    orthogonalTo c r * genInverse (orthogonalTo c r) = 1 := by
  have small := rank_le_height (of c)
  have total := (of c).rank_add_finrank_ker.trans (Fintype.card_fin m)
  have full : (orthogonalTo c r).rank = r := rank_echelonBasis (by omega)
  simpa using mul_genInverse _ (rank_eq_card_height_iff_exists_right_inverse.1 (full.trans (Fintype.card_fin r).symm))

/-! ## Mixing a list -/

theorem sum_smul_mix (w : Fin k → F) (R : Mat F k k) (x : Fin k → V) :
    ∑ i, w i • (R • x) i = ∑ j, (w ᵥ* R) j • x j := by
  simp only [Matrix.Module.smul_apply, Finset.smul_sum, smul_smul, vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

/-- The witness `w` is nonzero, and Bob's sum `E = ∑ wᵢ xᵢ` of the slices has the property `P`. -/
def SumHas (P : V → Prop) (x : Fin k → V) (w : Fin k → F) : Prop := w ≠ 0 ∧ P (∑ i, w i • x i)

variable {P : V → Prop} {x : Fin k → V} {w : Fin k → F}

/-- Bob follows his sum through a mixing by `R` if he replaces `w` by `w R⁻¹`. -/
theorem SumHas.mix (h : SumHas P x w) (R : GLn F k) : SumHas P (R • x) (w ᵥ* R⁻¹.val) := by
  have back : (w ᵥ* R⁻¹.val) ᵥ* R.val = w := by rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
  exact ⟨fun zero => h.1 (by rw [← back, zero, zero_vecMul]), by rw [Units.smul_def, sum_smul_mix, back]; exact h.2⟩

/-- A linear map that is applied to every slice is applied to his sum. -/
theorem SumHas.map {V' : Type} [AddCommGroup V'] [Module F V'] {P' : V' → Prop} (h : SumHas P x w) (φ : V →ₗ[F] V')
    (keeps : ∀ E, P E → P' (φ E)) : SumHas P' (fun i => φ (x i)) w :=
  ⟨h.1, by simpa only [map_sum, map_smul] using keeps _ h.2⟩

/-- Once his sum is zero, everyone can see that the slices are dependent. -/
theorem SumHas.dependent (h : SumHas (· = 0) x w) : ¬LinearIndependent F x := fun independent =>
  h.1 (funext (Fintype.linearIndependent_iff.1 independent w h.2))

end Algebra

/-! ## Polynomial time -/

variable {α : Type} {e : α → Tree} {F : α → GF} {k m n r u : α → ℕ} {M : ∀ a, Mat (F a) (m a) (n a)}

@[ptime] theorem ptime_unitVector (hF : PTime e F) (hn : PTime e n) (hu : PTime e u) :
    PTime e fun a => (unitVector (u a) : Fin (n a) → F a) := by
  unfold unitVector
  polytime

@[ptime] theorem ptime_column (hF : PTime e F) (hm : PTime e m) (hM : PTime e M) (hu : PTime e u) :
    PTime e fun a => column (M a) (u a) := by
  have rows := hM.rows
  unfold column
  polytime

@[ptime] theorem ptime_deleteColumn (hF : PTime e F) (hm : PTime e m) (hn : PTime e n) (hM : PTime e M)
    (hu : PTime e u) : PTime e fun a => deleteColumn (M a) (u a) := by
  have rows := hM.rows
  unfold deleteColumn
  polytime

@[ptime] theorem ptime_ratio {x y : ∀ a, F a} (hF : PTime e F) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => ratio (x a) (y a) := by
  unfold ratio
  polytime

@[ptime] theorem ptime_firstNonzero {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, DecidableEq (V a)] [∀ a, Coded (V a)]
    {x : ∀ a, Fin (n a) → V a} (hV : PAdd e V) (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => firstNonzero (x a) := by
  simp only [firstNonzero, Fin.find?_eq_find?_finRange]
  polytime

@[ptime] theorem ptime_firstNonzeroColumn (hF : PTime e F) (hm : PTime e m) (hn : PTime e n) (hM : PTime e M) :
    PTime e fun a => firstNonzeroColumn (M a) :=
  show PTime e fun a => firstNonzero fun j i => M a i j by polytime

theorem ptime_echelonBasis {U : ∀ a, Submodule (F a) (Fin (m a) → F a)} (hF : PTime e F) (hm : PTime e m)
    (hr : PTime e r) (hU : PTime e fun a => echelon (U a)) : PTime e fun a => echelonBasis (U a) (r a) := by
  have rows := hU.rows
  unfold echelonBasis
  polytime

@[ptime] theorem ptime_orthogonalTo {c : ∀ a, Fin (k a) → Fin (m a) → F a} (hF : PTime e F) (hm : PTime e m)
    (hr : PTime e r) (hc : PTime e c) : PTime e fun a => orthogonalTo (c a) (r a) := by
  -- The orthogonal space is spanned by the columns of a projection onto it.
  have eq (a) : LinearMap.ker (of (c a)).mulVecLin =
      Submodule.span (F a) (Set.range fun j i => kernelProjection (of (c a)) i j) := by
    refine Eq.trans (le_antisymm ?_ ?_) (range_mulVecLin (kernelProjection _))
    · exact fun x hx => ⟨x, kernelProjection_mulVec _ hx⟩
    · rintro _ ⟨x, rfl⟩
      show of (c a) *ᵥ (kernelProjection (of (c a)) *ᵥ x) = 0
      rw [mulVec_mulVec, mul_kernelProjection, zero_mulVec]
  refine ptime_echelonBasis hF hm hr ?_
  simp only [eq]
  polytime

end TensorIsomorphism
