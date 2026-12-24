import RigidMatrices.SparseProgram.Computes

/-!
# Linear circuits for a matrix

A circuit of additions and scalings for `y ↦ E y` can be run on the elements of any vector space, and stays inside
any subspace that contains its inputs. Later the inputs will be sparse matrices.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset Matrix

variable {K l m n ε : Type} [Field K] [Fintype n] {size size' depth depth' : ℕ}

/-- Multiplication by a scalar. -/
def scalings (K V : Type) [SMul K V] : Set (V → V) := Set.range fun (c : K) (x : V) => c • x

theorem id_mem_scalings {V : Type} [AddCommGroup V] [Module K V] : id ∈ scalings K V := ⟨1, funext (one_smul K)⟩

/-- The map `y ↦ E y` has a linear circuit of the given size and depth. -/
def HasCircuit (E : Matrix m n K) (size depth : ℕ) : Prop :=
  ∀ ⦃V : Type⦄ [AddCommGroup V] [Module K V] (U : Submodule K V) (y : n → V), (∀ i, y i ∈ U) →
    Computes (scalings K V) U (Set.range y) (Set.range fun j => ∑ i, E j i • y i) size depth

namespace HasCircuit

theorem mono {E : Matrix m n K} (h : HasCircuit E size depth) (hsize : size ≤ size') (hdepth : depth ≤ depth') :
    HasCircuit E size' depth' := fun _ _ _ U y mem => (h U y mem).mono hsize hdepth

theorem one [DecidableEq n] : HasCircuit (1 : Matrix n n K) size depth := fun _ _ _ _ y _ =>
  .of_subset (Set.range_subset_iff.2 fun j => ⟨j, by simp [Matrix.one_apply, ite_smul]⟩)

theorem mul [Fintype m] {A : Matrix l m K} {B : Matrix m n K} (hA : HasCircuit A size' depth')
    (hB : HasCircuit B size depth) : HasCircuit (A * B) (size + size') (depth + depth') := by
  intro V _ _ U y mem
  refine ((hB U y mem).trans (hA U _ fun j => U.sum_mem fun i _ => U.smul_mem _ (mem i))).outputs
    (Set.range_subset_iff.2 fun j => ⟨j, ?_⟩)
  simp only [Matrix.mul_apply, smul_sum, sum_smul, mul_smul]
  exact sum_comm

/-- Adding a further input to each output. -/
theorem fromCols_one [Fintype m] [DecidableEq m] {A : Matrix m n K} (h : HasCircuit A size depth) :
    HasCircuit (fromCols (1 : Matrix m m K) A) (size + Fintype.card m) (depth + 1) := by
  intro V _ _ U y mem
  have both := ((h U (fun i => y (.inr i)) fun _ => mem _).relax subset_rfl subset_rfl
    (Set.range_subset_iff.2 fun i => Set.mem_range_self (f := y) (.inr i)) subset_rfl).union
    (.of_subset (size := 0) subset_rfl)
  refine (both.trans (.range (size := 1) (depth := 1) fun j => ?_)).mono (by simp) le_rfl
  have split : ∑ i, fromCols (1 : Matrix m m K) A j i • y i = id (y (.inl j)) + ∑ i, A j i • y (.inr i) := by
    simp [fromCols, Fintype.sum_sum_type, Matrix.one_apply, ite_smul]
  rw [split]
  exact .step id_mem_scalings (.inr ⟨_, rfl⟩) (.inl (.inl ⟨j, rfl⟩))
    (U.add_mem (mem _) (U.sum_mem fun i _ => U.smul_mem _ (mem _)))

end HasCircuit

variable [Fintype m] [Fintype ε] [DecidableEq m] [DecidableEq n]

/-- The matrix of a weighted bipartite graph. -/
def ofEdges (row : ε → m) (column : ε → n) (weight : ε → K) : Matrix m n K :=
  of fun j i => ∑ e with row e = j, if column e = i then weight e else 0

omit [Fintype n] in
theorem vecMul_ofEdges (row : ε → m) (column : ε → n) (weight : ε → K) (x : m → K) (i : n) :
    (x ᵥ* ofEdges row column weight) i = ∑ e, if column e = i then weight e * x (row e) else 0 := by
  simp only [vecMul, dotProduct, ofEdges, of_apply, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : column e = i <;> simp [h, mul_comm]

/-- A matrix with few nonzero entries has a small and shallow circuit. -/
theorem hasCircuit_ofEdges (row : ε → m) (column : ε → n) (weight : ε → K) {t : ℕ} (few : Fintype.card ε ≤ 2 ^ t) :
    HasCircuit (ofEdges row column weight) (2 * 2 ^ t) (t + 1) := by
  intro V _ _ U y mem
  have each (j : m) := Computes.sum (ops := scalings K V) (U := U) (A := Set.range y) id_mem_scalings
    (f := fun e x => weight e • x) (x := fun e => y (column e)) (fun e => ⟨_, rfl⟩) (fun e => ⟨_, rfl⟩)
    (fun I => U.sum_mem fun e _ => U.smul_mem _ (mem _)) t {e | row e = j} ((card_le_univ _).trans few)
  refine (Computes.parallel each ?_).mono ?_ le_rfl
  · rintro _ ⟨j, rfl⟩
    refine ⟨j, Set.mem_singleton_iff.2 ?_⟩
    simp only [ofEdges, of_apply, sum_smul]
    rw [sum_comm]
    simp [ite_smul]
  · calc _ ≤ ∑ j, 2 * #{e | row e = j} := sum_le_sum fun j _ => Nat.sub_le ..
      _ ≤ _ := by
        rw [← mul_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]
        exact Nat.mul_le_mul_left 2 few

end RigidMatrices.SparseProgram
