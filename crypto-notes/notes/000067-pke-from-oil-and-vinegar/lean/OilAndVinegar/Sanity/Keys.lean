import OilAndVinegar.Corollary.Planted

/-!
# The usual way to draw a key

Nothing here is used by the proofs. A key is usually drawn by hiding a fixed oil space behind a random change of
variables. These theorems check that this gives the distributions of `Definitions/Assumptions`.
-/

noncomputable section
namespace OilAndVinegar.Sanity
open Corollary Matrix Module Quadratic Submodule

variable {F : Type} [Field F] {o n K : ℕ}

/-- The vectors that `T` sends to a vector with zeros after its first `o` coordinates, the oil variables. -/
def hiddenOil (o : ℕ) (T : GL (Fin n) F) : Submodule F (Fin n → F) where
  carrier := {x | ∀ i : Fin n, o ≤ i → (T.val *ᵥ x) i = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual [mulVec_add]
  smul_mem' := by simp +contextual [mulVec_smul]

theorem mem_hiddenOil {T : GL (Fin n) F} {x : Fin n → F} :
    x ∈ hiddenOil o T ↔ ∀ i : Fin n, o ≤ i → (T.val *ᵥ x) i = 0 := .rfl

theorem mem_hiddenOil_mul {T g : GL (Fin n) F} {x : Fin n → F} :
    x ∈ hiddenOil o (T * g) ↔ g.val *ᵥ x ∈ hiddenOil o T := by
  simp [mem_hiddenOil]

theorem single_mem_hiddenOil {j : Fin n} (oil : j.val < o) : Pi.single j (1 : F) ∈ hiddenOil o (1 : GL (Fin n) F) := by
  intro i hi
  have : i ≠ j := by rintro rfl; omega
  simp [this]

theorem finrank_hiddenOil (le : o ≤ n) (T : GL (Fin n) F) : finrank F (hiddenOil o T) = o := by
  let coordinates : hiddenOil o T ≃ₗ[F] (Fin o → F) :=
    { toFun x i := (T.val *ᵥ x.val) (i.castLE le)
      invFun y := ⟨T⁻¹.val *ᵥ fun i => if h : i.val < o then y ⟨i, h⟩ else 0, fun i hi => by simp [hi.not_gt]⟩
      map_add' x y := by ext; simp [mulVec_add]
      map_smul' c x := by ext; simp [mulVec_smul]
      left_inv x := by
        have : (fun i : Fin n => if h : i.val < o then (T.val *ᵥ x.val) (Fin.castLE le ⟨i, h⟩) else 0) = T.val *ᵥ x.val := by
          funext i
          split_ifs with h
          exacts [rfl, (x.2 i (not_lt.1 h)).symm]
        ext1
        simp only [this]
        simp
      right_inv y := by ext; simp }
  simpa using coordinates.finrank_eq

/-- Invertible matrices act transitively on the subspaces of one dimension. -/
theorem exists_mulVec_mem_iff {O O' : Submodule F (Fin n → F)} (same : finrank F O = finrank F O') :
    ∃ g : GL (Fin n) F, ∀ x, g.val *ᵥ x ∈ O' ↔ x ∈ O := by
  obtain ⟨f⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq same
  obtain ⟨e, extends_f⟩ := exists_linearEquiv_restrict_eq f
  refine ⟨GeneralLinearGroup.toLin.symm (.ofLinearEquiv e), fun x => ?_⟩
  have value : (GeneralLinearGroup.toLin.symm (.ofLinearEquiv e) : GL (Fin n) F).val *ᵥ x = e x :=
    LinearMap.toMatrix'_mulVec e.toLinearMap x
  rw [value]
  refine ⟨fun mem => ?_, fun mem => extends_f ⟨x, mem⟩ ▸ (f ⟨x, mem⟩).2⟩
  obtain ⟨y, hy⟩ := f.surjective ⟨_, mem⟩
  obtain rfl : y = x := e.injective ((extends_f y).symm.trans (congrArg Subtype.val hy))
  exact y.2

variable [Fintype F]

theorem law_hiddenOil (le : o ≤ n) : law (hiddenOil (F := F) o) = randomSubspace F o n := by
  have : Nonempty {O : Submodule F (Fin n → F) // finrank F O = o} := ⟨_, finrank_hiddenOil le 1⟩
  have uniform : (law fun T => (⟨_, finrank_hiddenOil le T⟩ : {O : Submodule F (Fin n → F) // finrank F O = o})) = unif _ := by
    refine law_eq_unif_of_symm fun O O' => ?_
    obtain ⟨g, moves⟩ := exists_mulVec_mem_iff (O.2.trans O'.2.symm)
    refine ⟨.mulRight g, fun T => ?_⟩
    simp only [Subtype.ext_iff, Equiv.coe_mulRight, Submodule.ext_iff, mem_hiddenOil_mul, ← moves]
    exact ⟨fun h x => by simpa using h (g⁻¹.val *ᵥ x), fun h x => h _⟩
  rw [randomSubspace, unif_cond_eq_law, ← law_comp uniform]

/-- **Textbook keys.** Draw `o` quadratic forms without products of two oil variables, and compose them with a uniform
invertible matrix. The oil space and the public map are those of `randomKey`. -/
theorem textbook_key (le : o ≤ n) :
    ((randomKey F o n).map fun key => (key.1, publicMap key.2)) = do
      let T ← unif (GL (Fin n) F)
      let central ← (unif (PublicKey F o n)).cond fun P => ∀ u ij, ij.val.2.val < o → P u ij = 0
      return (hiddenOil o T, fun x => publicMap central (T.val *ᵥ x)) := by
  have central : (fun P : PublicKey F o n => ∀ u ij, ij.val.2.val < o → P u ij = 0) =
      (· ∈ vanishingKeys o (hiddenOil o 1)) := by
    refine funext fun P => propext ⟨fun zero x oil => funext fun u => ?_, fun vanishes u ⟨(i, j), ij⟩ oil => ?_⟩
    · rw [publicMap, form_apply]
      refine Finset.sum_eq_zero fun ij _ => ?_
      rcases lt_or_ge ij.val.2.val o with lt | ge
      · simp [zero u ij lt]
      · simp [show x ij.val.2 = 0 by simpa using oil _ ge]
    · have value (x) (hx : x ∈ hiddenOil o (1 : GL (Fin n) F)) : (P u).form x = 0 := congrFun (vanishes x hx) u
      have hj := single_mem_hiddenOil (F := F) oil
      have hi := single_mem_hiddenOil (F := F) (j := i) (lt_of_le_of_lt ij oil)
      simp [coeff_eq, polar_eq, value _ hi, value _ hj, value _ (add_mem hi hj)]
  choose compose composes using fun (T : GL (Fin n) F) (p : Quadratic F n) =>
    form_surjective (p.form.comp T.val.mulVecLin)
  have value (T p x) : (compose T p).form x = p.form (T.val *ᵥ x) := by simp [composes]
  have moved (T : GL (Fin n) F) : ((unifIn (vanishingKeys o (hiddenOil o (1 : GL (Fin n) F)))).map
      fun P u => compose T (P u)) = unifIn (vanishingKeys o (hiddenOil o T)) := by
    refine map_unifIn (fun P P' => funext fun u => form_injective ?_) (fun P hP x hx => funext fun u => ?_) fun P hP => ?_
    · ext x
      simp [value]
    · exact (value ..).trans (congrFun (hP _ (mem_hiddenOil_mul.1 (by simpa using hx))) u)
    · refine ⟨fun u => compose T⁻¹ (P u), fun x hx => funext fun u => ?_, funext fun u => form_injective ?_⟩
      · exact (value ..).trans (congrFun (hP _ (mem_hiddenOil_mul.1 (by simpa using hx))) u)
      · ext x
        simp [value]
  rw [central, randomKey_eq, ← law_hiddenOil le, law_bind, Law.bind_map]
  refine Law.bind_congr _ fun T => ?_
  rw [← moved, Law.map_map, Law.map_map]
  exact congrArg _ (funext fun P => Prod.ext rfl (funext fun x => funext fun u => value ..))

/-- **The same for bilinear forms.** Draw `K` forms with a zero upper left corner of side `o`, and change the basis by a
uniform invertible matrix. This is how Liu, Qiao, Tang and Zhang plant a subspace. -/
theorem textbook_forms (type : FormType) (le : o ≤ n) :
    plantedForms F type o n K = do
      let T ← unif (GL (Fin n) F)
      let M ← (unif (Fin K → Matrix (Fin n) (Fin n) F)).cond fun M =>
        ∀ u, IsForm type (M u) ∧ ∀ i j : Fin n, i.val < o → j.val < o → M u i j = 0
      return (hiddenOil o T, fun u => T.valᵀ * M u * T.val) := by
  have corner : (fun M : Fin K → Matrix (Fin n) (Fin n) F =>
      ∀ u, IsForm type (M u) ∧ ∀ i j : Fin n, i.val < o → j.val < o → M u i j = 0) =
      (· ∈ vanishingForms type K (hiddenOil o 1)) := by
    refine funext fun M => propext (forall_congr' fun u => and_congr_right fun _ => ⟨fun zero x hx y hy => ?_, ?_⟩)
    · simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rcases lt_or_ge i.val o with hi | hi
      · rcases lt_or_ge j.val o with hj | hj
        · simp [zero i j hi hj]
        · simp [show y j = 0 by simpa using hy _ hj]
      · simp [show x i = 0 by simpa using hx _ hi]
    · exact fun vanishes i j hi hj => by simpa using vanishes _ (single_mem_hiddenOil hi) _ (single_mem_hiddenOil hj)
  have value (A M : Matrix (Fin n) (Fin n) F) (x y) : x ⬝ᵥ (Aᵀ * M * A) *ᵥ y = (A *ᵥ x) ⬝ᵥ M *ᵥ A *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have into (g T : GL (Fin n) F) (M) (h : M ∈ vanishingForms type K (hiddenOil o T)) :
      (fun u => g.valᵀ * M u * g.val) ∈ vanishingForms type K (hiddenOil o (T * g)) := fun u => by
    refine ⟨?_, fun x hx y hy => (value ..).trans ((h u).2 _ (mem_hiddenOil_mul.1 hx) _ (mem_hiddenOil_mul.1 hy))⟩
    have form := (h u).1
    cases type
    · exact isForm_alternating_iff.2 fun x => (value ..).trans (isForm_alternating_iff.1 form _)
    · simp [isForm_symmetric_iff, isForm_symmetric_iff.1 form, Matrix.mul_assoc]
  have moved (T : GL (Fin n) F) : ((unifIn (vanishingForms type K (hiddenOil o (1 : GL (Fin n) F)))).map
      fun M u => T.valᵀ * M u * T.val) = unifIn (vanishingForms type K (hiddenOil o T)) := by
    refine map_unifIn (fun M M' => funext fun u => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun M hM => by simpa using into T 1 M hM) fun M hM => ⟨_, by simpa using into T⁻¹ T M hM, funext fun u => ?_⟩
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc T.valᵀ, ← transpose_mul]
  rw [corner, plantedForms_eq, ← law_hiddenOil le, law_bind]
  refine Law.bind_congr _ fun T => ?_
  rw [← moved, Law.map_map]
  rfl

end OilAndVinegar.Sanity
