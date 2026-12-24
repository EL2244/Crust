import PartitionRank.Multilinear.Maps

/-!
# Multilinear maps in coordinates

Once bases are chosen, a multilinear map has an array of coefficients, and it can be evaluated at vectors over any
commutative algebra: polynomials, nilpotents or a larger field. We give all the spaces the same coordinates `σ`, which
loses nothing because they can be padded (`Map.exists_tensor`).
-/

namespace PartitionRank

open Function Finset Matrix

variable {K : Type} [Field K] {d : ℕ} {σ W : Type} [AddCommGroup W] [Module K W]

variable (K d σ) in
/-- The `d`-linear maps from `K^σ × … × K^σ` to `K^σ`. -/
abbrev Tensor := MultilinearMap K (fun _ : Fin d => σ → K) (σ → K)

/-- Choosing bases and padding. Each of the two maps is a restriction of the other, so they have the same ranks. -/
theorem Map.exists_tensor {V : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.Finite K (V i)] [Module.Finite K W] (F : MultilinearMap K V W) :
    ∃ (n : ℕ) (G : Tensor K d (Fin n)), IsRestriction G F ∧ IsRestriction F G :=
  let b := (Module.finBasis K ((∀ i, V i) × W)).equivFun
  ⟨_, _, ⟨b.toLinearMap ∘ₗ .inr K _ _, fun i => .proj i ∘ₗ .fst K _ _ ∘ₗ b.symm.toLinearMap, rfl⟩,
    .snd K _ _ ∘ₗ b.symm.toLinearMap, fun i => b.toLinearMap ∘ₗ .inl K _ _ ∘ₗ .single K V i, by ext; simp⟩

variable [Fintype σ] [DecidableEq σ]

/-- Expanding every argument in the standard basis. -/
theorem apply_eq_sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (F : MultilinearMap K (fun _ : ι => σ → K) W)
    (x : ι → σ → K) : F x = ∑ j : ι → σ, (∏ i, x i (j i)) • F fun i => Pi.single (j i) 1 := by
  simp only [← F.map_smul_univ]
  exact (congrArg F (funext fun i => pi_eq_sum_univ' (x i))).trans (F.map_sum _)

namespace Tensor

variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (F : Tensor K d σ)

/-- The coefficients of `F` are its values on basis vectors. -/
def coeff (j : Fin d → σ) : σ → K := F fun i => Pi.single (j i) 1

/-- The value at vectors with entries in the algebra `A`. -/
def eval (x : Fin d → σ → A) : σ → A := fun w => ∑ j, F.coeff j w • ∏ i, x i (j i)

theorem eval_eq_apply (x : Fin d → σ → K) : F.eval x = F x := by
  ext w
  simp [apply_eq_sum_single F x, eval, coeff, mul_comm]

theorem map_eval (φ : A →ₐ[K] B) (x : Fin d → σ → A) (w : σ) : φ (F.eval x w) = F.eval (fun i a => φ (x i a)) w := by
  simp [eval]

/-- Extension of scalars to a larger field. -/
def baseChange (L : Type) [Field L] [Algebra K L] : Tensor L d σ :=
  .pi fun w => ∑ j, F.coeff j w • (MultilinearMap.mkPiAlgebra L (Fin d) L).compLinearMap fun i => .proj (j i)

theorem baseChange_apply {L : Type} [Field L] [Algebra K L] (x : Fin d → σ → L) : F.baseChange L x = F.eval x := by
  ext w
  simp [baseChange, eval]

/-- The matrix of `F` as a linear map of its `i`-th argument, when the others are those of `x`. -/
def slice (i : Fin d) (x : Fin d → σ → A) : Matrix σ σ A := of fun w a => F.eval (update x i (Pi.single a 1)) w

theorem eval_update (i : Fin d) (x : Fin d → σ → A) (v : σ → A) (w : σ) :
    F.eval (update x i v) w = ∑ j, (F.coeff j w • ∏ l ∈ univ.erase i, x l (j l)) * v (j i) := by
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, ← prod_erase_mul _ _ (mem_univ i), update_self,
    prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]]

theorem slice_mulVec (i : Fin d) (x : Fin d → σ → A) (v : σ → A) : F.slice i x *ᵥ v = F.eval (update x i v) := by
  ext w
  simp only [mulVec, dotProduct, slice, of_apply, eval_update, sum_mul]
  rw [sum_comm]
  simp [Pi.single_apply]

theorem slice_congr {i : Fin d} {x y : Fin d → σ → A} (h : ∀ j ≠ i, x j = y j) : F.slice i x = F.slice i y := by
  have (v : σ → A) : update x i v = update y i v := eq_update_iff.2 ⟨by simp, fun j hj => by simp [hj, h j hj]⟩
  simp only [slice, this]

theorem slice_map (φ : A →ₐ[K] B) (i : Fin d) (x : Fin d → σ → A) :
    (F.slice i x).map φ = F.slice i fun j a => φ (x j a) := by
  ext w a
  simp only [Matrix.map_apply, slice, of_apply, map_eval]
  congr 1
  exact eq_update_iff.2 ⟨by ext b; simp [Pi.single_apply, apply_ite φ], fun j hj => by simp [hj]⟩

end Tensor

end PartitionRank
