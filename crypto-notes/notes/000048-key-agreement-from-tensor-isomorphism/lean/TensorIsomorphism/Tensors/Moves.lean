import TensorIsomorphism.Moves.Cut
import TensorIsomorphism.Moves.Grow

/-!
# Steering a tensor (Section 4)

Bob watches the rank of his sum `E = ∑ wᵢ Mᵢ`. Masks, Row, Col and Cut do not raise it, and Drop lowers it.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix
open scoped Matrix.Module

variable {F : GF} {k l m n r t : ℕ}

/-- The pair `(M, w)` is live at rank `t`. -/
abbrev RankAtMost (t : ℕ) : (Fin k → Mat F m n) → (Fin k → F) → Prop := SumHas fun E : Mat F m n => E.rank ≤ t

/-- The linear map `E ↦ P E Q`. -/
def sandwich (P : Mat F l m) (Q : Mat F n r) : Mat F m n →ₗ[F] Mat F l r :=
  mulRightLinearMap _ F Q ∘ₗ mulLeftLinearMap _ F P

theorem sandwich_apply (P : Mat F l m) (Q : Mat F n r) (E : Mat F m n) : sandwich P Q E = P * E * Q := rfl

theorem rank_sandwich_le (P : Mat F l m) (Q : Mat F n r) (E : Mat F m n) : (P * E * Q).rank ≤ E.rank :=
  (rank_mul_le_left _ Q).trans (rank_mul_le_right P E)

/-! ## Masks -/

variable {f : Format} (g : GLn F f.n₁ × GLn F f.n₂ × GLn F f.n₃)

theorem maskTensor_eq (M : Tensor F f) :
    maskTensor g M = g.1.val • (sandwich g.2.1.val g.2.2.val).mapMatrixModule _ M := rfl

theorem maskTensor_maskTensor (h) (M : Tensor F f) :
    maskTensor g (maskTensor h M) = maskTensor (g.1 * h.1, g.2.1 * h.2.1, h.2.2 * g.2.2) M := by
  simp only [maskTensor_eq, map_smul, smul_smul, Units.val_mul]
  exact congrArg _ (funext fun i => by simp [sandwich_apply, Matrix.mul_assoc])

theorem maskTensor_erases (M : Tensor F f) : law (maskTensor · (maskTensor g M)) = law (maskTensor · M) :=
  erases_of_product (Prod.map (· * g.1) (Prod.map (· * g.2.1) (g.2.2 * ·)))
    ((mul_left_injective _).prodMap ((mul_left_injective _).prodMap (mul_right_injective _)))
      (maskTensor_maskTensor · g M)

theorem maskTensor_invariant : (unif (Tensor F f)).map (maskTensor g) = unif (Tensor F f) :=
  unif_map_of_injective (Function.LeftInverse.injective (g := maskTensor (g.1⁻¹, g.2.1⁻¹, g.2.2⁻¹)) fun M => by
    rw [maskTensor_maskTensor]
    exact funext fun i => by simp [maskTensor_eq, sandwich_apply, Matrix.one_apply])

/-- A mask replaces `w` by `w R⁻¹` and `E` by `P E Q`. -/
theorem maskTensor_live {M : Tensor F f} {w} (live : RankAtMost t M w) :
    RankAtMost t (maskTensor g M) (w ᵥ* g.1⁻¹.val) :=
  (live.map (P' := (·.rank ≤ t)) (sandwich g.2.1.val g.2.2.val) fun E => (rank_sandwich_le _ _ E).trans).mix g.1

/-! ## Drop -/

/-- The matrix that deletes column `u` when it is applied on the right. -/
def deletion (n u : ℕ) : Mat F n (n - 1) := of fun i j => unitVector (if j.val < u then j else j + 1) i

theorem mul_deletion (M : Mat F m n) (u : ℕ) : M * deletion n u = deleteColumn M u :=
  Matrix.ext fun i _ => dotProduct_unitVector (M i) _

theorem transpose_deletion_mul (u : ℕ) : (deletion (F := F) n u)ᵀ * deletion (F := F) n u = 1 := by
  rw [mul_deletion]
  ext i j
  refine (orZero_of_lt _ (by split_ifs <;> omega)).trans (if_congr ?_ rfl rfl)
  simp only [Fin.ext_iff]
  split_ifs <;> omega

theorem transpose_deletion_mulVec (u : ℕ) : (deletion (F := F) n u)ᵀ *ᵥ unitVector u = 0 := by
  rw [mulVec_unitVector]
  exact funext fun j => dite_eq_right_iff.2 fun _ => ite_eq_right (by dsimp only; split_ifs <;> omega)

/-- The projection `Π_u`, which sends the `u`-th column of every slice to zero. -/
def projection (M : Fin k → Mat F m n) (u : ℕ) : Mat F (m - k) m := orthogonalTo (fun j => column (M j) u) (m - k)

theorem drop_child (u : Position n) (M : Fin k → Mat F m n) :
    drop.child u M () = fun i => sandwich (projection M u) (deletion n u) (M i) :=
  funext fun i => by rw [sandwich_apply, Matrix.mul_assoc, mul_deletion]; rfl

/-- Alice does not know column `u` of Bob's sum, but it lies in the span that she projects away. -/
theorem mulVec_column_sum {P : Mat F l m} {M : Fin k → Mat F m n} {u : ℕ} (each : ∀ i, P *ᵥ column (M i) u = 0)
    (w : Fin k → F) : P *ᵥ column (∑ i, w i • M i) u = 0 := by
  simp only [← mulVec_unitVector] at each ⊢
  simp only [sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, each, smul_zero, Finset.sum_const_zero]

/-- **Drop lowers the rank.** -/
theorem drop_steers : (drop : ListMove F k (Mat F m n) _ _).Steers (RankAtMost t) (RankAtMost (t - 1)) := by
  rintro M w ⟨⟩ ⟨nonzero, rank⟩
  obtain ⟨u, chosen⟩ : ∃ u, firstNonzeroColumn (∑ i, w i • M i) = u := ⟨_, rfl⟩
  have killed : projection M u *ᵥ column (∑ i, w i • M i) u = 0 :=
    mulVec_column_sum (orthogonalTo_mulVec (fun j => column (M j) u) _) w
  show RankAtMost (t - 1) (drop.child (firstNonzeroColumn (∑ i, w i • M i)) M ()) w
  rw [chosen, drop_child]
  refine SumHas.map (P := (· = ∑ i, w i • M i)) ⟨nonzero, rfl⟩ _ fun E eq => ?_
  rw [eq, sandwich_apply]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_pred (by rwa [chosen])).trans (Nat.sub_le_sub_right rank 1))

/-- What must be added to a tensor in order to add `z` to its child `u`. The `u`-th columns stay as they are. -/
def Drop.lift (u : ℕ) (M : Fin k → Mat F m n) (z : Fin k → Mat F (m - k) (n - 1)) : Fin k → Mat F m n := fun i =>
  genInverse (projection M u) * z i * (deletion n u)ᵀ

/-- The projection is onto and depends only on the `u`-th columns, so the preimage sampler is exact. -/
theorem drop_lifts (u : Position n) : Move.Lifts (fun M : Fin k → Mat F m n => drop.child u M ()) (Drop.lift u) := by
  have same (M : Fin k → Mat F m n) (z) : projection (M + Drop.lift u M z) u = projection M u := by
    refine congrArg (orthogonalTo · _) (funext fun j => ?_)
    simp only [← mulVec_unitVector, Pi.add_apply, add_mulVec, Drop.lift, ← mulVec_mulVec,
      transpose_deletion_mulVec, mulVec_zero, add_zero]
  refine ⟨fun M z => funext fun i => ?_, fun M z => funext fun i => ?_⟩
  · have onto : projection M u * genInverse (projection M u) = 1 := orthogonalTo_mul_genInverse _ le_rfl
    simp only [drop_child, same, Pi.add_apply, map_add]
    simp only [Drop.lift, sandwich_apply, ← Matrix.mul_assoc, onto, Matrix.one_mul]
    rw [Matrix.mul_assoc (z i), transpose_deletion_mul, Matrix.mul_one]
  · rw [Drop.lift, same]
    simp [Drop.lift]

/-! ## Row and Col -/

def splitRow : Mat F (m + 1) n ≃ₗ[F] Mat F m n × (Fin n → F) where
  toFun M := (of fun i j => M i.castSucc j, fun j => M (Fin.last m) j)
  invFun p := addRow p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := congrArg of (Fin.snoc_init_self fun i => M i)
  right_inv _ := by ext <;> simp [addRow]

def splitColumn : Mat F m (n + 1) ≃ₗ[F] Mat F m n × (Fin m → F) where
  toFun M := (of fun i j => M i j.castSucc, fun i => M i (Fin.last n))
  invFun p := addColumn p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := congrArg transpose (splitRow.left_inv Mᵀ)
  right_inv _ := by ext <;> simp [addColumn, addRow]

theorem splitRow_apply (M : Mat F (m + 1) n) : splitRow M = (of fun i j => M i.castSucc j, fun j => M (Fin.last m) j) :=
  rfl

theorem splitColumn_apply (M : Mat F m (n + 1)) :
    splitColumn M = (of fun i j => M i j.castSucc, fun i => M i (Fin.last n)) := rfl

theorem rank_addRow_zero (E : Mat F m n) : (addRow E 0).rank ≤ E.rank := by
  have eq : addRow E 0 = addRow (1 : Mat F m m) 0 * E := by
    ext i j
    cases i using Fin.lastCases <;> simp [addRow, Matrix.mul_apply, Matrix.one_apply]
  exact eq ▸ rank_mul_le_right ..

theorem rank_addColumn_zero (E : Mat F m n) : (addColumn E 0).rank ≤ E.rank :=
  (rank_transpose _).trans_le ((rank_addRow_zero _).trans_eq (rank_transpose E))

theorem row_steers : (row : ListMove F k (Mat F m n) _ _).Steers (RankAtMost t) (RankAtMost t) :=
  Grow.steers splitRow fun E => (rank_addRow_zero E).trans

theorem col_steers : (col : ListMove F k (Mat F m n) _ _).Steers (RankAtMost t) (RankAtMost t) :=
  Grow.steers splitColumn fun E => (rank_addColumn_zero E).trans

end TensorIsomorphism
