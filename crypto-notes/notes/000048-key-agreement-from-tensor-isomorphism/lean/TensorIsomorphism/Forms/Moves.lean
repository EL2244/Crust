import TensorIsomorphism.Forms.Algebra

/-!
# Steering a list of forms

Bob watches the rank of the bilinear form `E` of his sum. Masks, Variable and Cut do not raise it, and a restriction
lowers it.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix Form
open scoped Matrix.Module

variable {F : GF} {τ : FormType} {k v n t : ℕ}

/-- A list of forms with a witness is live at rank `t`. -/
abbrev FormRankAtMost (t : ℕ) : (Fin k → Form F τ v) → (Fin k → F) → Prop :=
  SumHas fun f : Form F τ v => f.bilinear.rank ≤ t

/-! ## Masks -/

variable (g : GLn F k × GLn F v)

theorem maskForms_eq (f : Fin k → Form F τ v) :
    maskForms g f = g.1.val • (substₗ g.2.val).mapMatrixModule _ f := rfl

theorem maskForms_maskForms (h) (f : Fin k → Form F τ v) : maskForms g (maskForms h f) = maskForms (g * h) f := by
  simp only [maskForms_eq, map_smul, smul_smul, Prod.fst_mul, Prod.snd_mul, Units.val_mul]
  exact congrArg _ (funext fun i => subst_subst ..)

theorem maskForms_erases (f : Fin k → Form F τ v) : law (maskForms · (maskForms g f)) = law (maskForms · f) :=
  erases_of_product (· * g) (mul_left_injective g) (maskForms_maskForms · g f)

theorem maskForms_invariant : (unif (Fin k → Form F τ v)).map (maskForms g) = unif (Fin k → Form F τ v) :=
  unif_map_of_injective (Function.LeftInverse.injective (g := maskForms g⁻¹) fun f => by
    rw [maskForms_maskForms]
    exact funext fun i => by simp [maskForms_eq, Matrix.one_apply])

theorem maskForms_live {f : Fin k → Form F τ v} {w} (live : FormRankAtMost t f w) :
    FormRankAtMost t (maskForms g f) (w ᵥ* g.1⁻¹.val) :=
  (live.map (P' := fun f : Form F τ v => f.bilinear.rank ≤ t) (substₗ g.2.val) fun E le => by
    rw [substₗ_apply, bilinear_subst]
    exact (rank_sandwich_le ..).trans le).mix g.1

/-! ## Variable -/

/-- A form consists of a form in one variable fewer and the coefficients that involve the last variable. -/
def splitVariable : Form F τ (v + 1) ≃ₗ[F] Form F τ v × (Fin (τ.gain v) → F) where
  toEquiv := (Fin.snocEquiv _).symm.trans (.prodComm ..)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orZero_addVariable (f : Form F τ v) (c) (j : Fin (v + 1)) (i : ℕ) :
    orZero (f.addVariable c j) i = if h : j.val < v then orZero (f ⟨j, h⟩) i else orZero c i := by
  have parts := splitVariable.right_inv (f, c)
  cases j using Fin.lastCases with
  | last => rw [dite_eq_right (show ¬(Fin.last v).val < v from lt_irrefl v)]; exact congrArg (orZero ·.2 i) parts
  | cast j => rw [dite_eq_left (show j.castSucc.val < v from j.2)]; exact congrArg (fun p => orZero (p.1 j) i) parts

/-- The bilinear form of Bob's sum gains a zero row and a zero column. -/
theorem newVariable_steers :
    (newVariable : ListMove F k (Form F τ v) _ _).Steers (FormRankAtMost t) (FormRankAtMost t) := by
  refine Grow.steers splitVariable fun f le => ?_
  have padded : (f.addVariable 0).matrix = addColumn (addRow f.matrix 0) 0 := by
    have zero (i) : orZero (0 : Fin (τ.gain v) → F) i = 0 := by simp [orZero]
    ext i j
    cases τ <;> simp only [Form.matrix, of_apply, orZero_addVariable, zero] <;>
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [addColumn, addRow, Fin.le_last]
  have eq : (f.addVariable 0).bilinear = addColumn (addRow f.bilinear 0) 0 := by
    rw [bilinear, bilinear, padded]
    split_ifs
    · ext i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [addColumn, addRow]
    · rfl
  exact (congrArg rank eq).trans_le ((rank_addColumn_zero _).trans ((rank_addRow_zero _).trans le))

/-! ## Drop -/

/-- The basis vectors of `V_u = {x | x_u = 0, Bᵢ(x, e_u) = 0}` to which child `u` is restricted. -/
def subspaceBasis (f : Fin k → Form F τ v) (u : ℕ) : Mat F (v - (k + 1)) v :=
  orthogonalTo (vecCons (unitVector u) fun j => column (f j).bilinear u) _

/-- **Restriction lowers the rank,** for the same reason as Drop does for tensors. -/
theorem restrict_steers :
    (restrict : ListMove F k (Form F τ v) _ _).Steers (FormRankAtMost t) (FormRankAtMost (t - 1)) := by
  rintro f w ⟨⟩ live
  let sum : Form F τ v := ∑ i, w i • f i
  let u := firstNonzeroColumn sum.bilinear
  have killed : subspaceBasis f u *ᵥ column sum.bilinear u = 0 := by
    simp only [← bilinearₗ_apply, sum, map_sum, map_smul]
    exact mulVec_column_sum
      (fun i => orthogonalTo_mulVec (vecCons (unitVector u) fun j => column (f j).bilinear u) _ i.succ) w
  refine SumHas.map (P := (· = sum)) ⟨live.1, rfl⟩ (substₗ (subspaceBasis f u)) ?_
  rintro _ rfl
  rw [substₗ_apply, bilinear_subst]
  exact (rank_mul_le_left ..).trans ((rank_mul_le_pred killed).trans (Nat.sub_le_sub_right live.2 1))

/-- A right inverse of that basis whose row `u` is zero. Substituting it gives a form that does not involve `x_u`. -/
def extension (f : Fin k → Form F τ v) (u : ℕ) : Mat F v (v - (k + 1)) :=
  of fun i j => if i.val = u then 0 else genInverse (subspaceBasis f u) i j

theorem subspaceBasis_mul_extension (f : Fin k → Form F τ v) (u : ℕ) : subspaceBasis f u * extension f u = 1 := by
  have inverse : subspaceBasis f u * genInverse (subspaceBasis f u) = 1 := orthogonalTo_mul_genInverse _ le_rfl
  have zero : subspaceBasis f u *ᵥ unitVector u = 0 :=
    orthogonalTo_mulVec (vecCons (unitVector u) fun j => column (f j).bilinear u) _ 0
  rw [mulVec_unitVector] at zero
  ext a b
  rw [← inverse, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val = u
  · have : subspaceBasis f u a i = 0 := (orZero_val _ i).symm.trans ((congrArg _ h).trans (congrFun zero a))
    simp only [this, zero_mul]
  · simp only [extension, of_apply, ite_eq_right h]

/-- The space `V_u` depends only on the coefficients that involve `x_u`, and the restriction to it only on the others.
So the preimage sampler is exact. -/
theorem restrict_lifts (u : Position v) :
    Move.Lifts (fun f : Fin k → Form F τ v => restrict.child u f ()) fun f z i => (z i).subst (extension f u) := by
  have same (f : Fin k → Form F τ v) (z : Fin k → Form F τ _) :
      subspaceBasis (f + fun i => (z i).subst (extension f u)) u = subspaceBasis f u := by
    have avoids : (extension f u)ᵀ *ᵥ unitVector u = 0 := by
      rw [mulVec_unitVector]
      exact funext fun j => dite_eq_right_iff.2 fun _ => ite_eq_left rfl
    refine congrArg (fun c => orthogonalTo (vecCons (unitVector u) c) _) (funext fun j => ?_)
    rw [Pi.add_apply, ← bilinearₗ_apply, map_add]
    simp only [bilinearₗ_apply, bilinear_subst, ← mulVec_unitVector, add_mulVec, ← mulVec_mulVec, avoids,
      mulVec_zero, add_zero]
  refine ⟨fun f z => funext fun i => ?_, fun f z => funext fun i => ?_⟩
  · show substₗ (subspaceBasis (f + fun i => (z i).subst (extension f u)) u) (f i + (z i).subst (extension f u)) = _
    rw [same, map_add, substₗ_apply, substₗ_apply, subst_subst, subspaceBasis_mul_extension, subst_one]
    rfl
  · rw [extension, same]
    exact map_neg (substₗ (extension f u)) (z i)

/-! ## The test -/

/-- The bilinear forms of a uniform list are uniform above the diagonal, which is a space of dimension
`v (v - 1) / 2`. -/
theorem pr_bilinear_dependent_le (le : 2 * (k + n) ≤ v * (v - 1)) :
    ((unif (Fin k → Form F τ v)).pr fun f => ¬LinearIndependent F fun i => (f i).bilinear) ≤ 1 / F.q ^ n := by
  let above : Form F τ v →ₗ[F] Form F .alternating v := ofMatrixₗ .alternating ∘ₗ bilinearₗ
  have onto : Function.Surjective above := fun g => ⟨fun j i => orZero (g j) i, funext fun j => funext fun i => by
    have lt : i.val < j := i.2
    show ofMatrix .alternating (bilinear (τ := τ) fun j i => orZero (g j) i) j i = _
    rw [ofMatrix, orZero_of_lt _ (lt.trans j.2), ite_eq_right (by simp), bilinear_apply_of_lt _ (Fin.lt_def.2 lt)]
    exact (orZero_of_lt _ (lt.trans_le (τ.le_gain j))).trans (orZero_val _ i)⟩
  have dimension : Module.finrank F (Form F .alternating v) * 2 = v * (v - 1) := by
    rw [Module.finrank_pi_fintype, ← Finset.sum_range_id_mul_two, Finset.sum_range]
    exact congrArg (· * 2) (Finset.sum_congr rfl fun j _ => Module.finrank_fin_fun F)
  have uniform : (law fun (f : Fin k → Form F τ v) i => above (f i)) = unif _ :=
    law_of_surjective (above.toAddMonoidHom.compLeft (Fin k)) onto.comp_left
  refine le_trans ?_ (pr_dependent_le (F := F) (V := Form F .alternating v) (k := k) (by omega))
  rw [← pr_unif_comp uniform]
  exact Law.pr_mono _ fun _ => mt (.of_comp (ofMatrixₗ .alternating))

end TensorIsomorphism
