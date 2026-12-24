import PlainMinRank.Relations.Homogeneous
import Shared.LinearAlgebra.Rank

/-!
# Eliminating the public tensors (Step 4 of Lemma 11.2)

Every member of a decomposition is a combination of a few uniform matrices, plus noise. Plant a low-rank system in these matrices.
The planted solution is then orthogonal to all of them, so its inner products with the members see only the noise.
-/

noncomputable section
namespace PlainMinRank.Relations
open Complexity Matrix

variable {Ω M Q X X' κ R : Type} [Fintype Q] [Fintype X] [Fintype X'] [Fintype κ] [Fintype R]

/-- A thin matrix is annihilated by many independent rows. -/
theorem exists_annihilator (R : Type) [Fintype R] [DecidableEq R] (C : Matrix X κ F2)
    (room : Fintype.card R + Fintype.card κ ≤ Fintype.card X) :
    ∃ (u : Matrix R X F2) (u' : Matrix X R F2), u * C = 0 ∧ u * u' = 1 := by
  classical
  have nullity := C.vecMulLinear.finrank_range_add_finrank_ker
  have rank := (LinearMap.range C.vecMulLinear).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at nullity rank
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
    (show Fintype.card R ≤ Module.finrank F2 (LinearMap.ker C.vecMulLinear) by omega)
  let u : Matrix R X F2 := .of fun i => (f (Fintype.equivFin R i)).1
  have independent : LinearIndependent F2 u.row := (hf.map' _ (Submodule.ker_subtype _)).comp _ (Fintype.equivFin R).injective
  obtain ⟨u', inverse⟩ := rank_eq_card_height_iff_exists_right_inverse.1 independent.rank_matrix
  exact ⟨u, u', Matrix.ext fun i => congrFun (f (Fintype.equivFin R i)).2, inverse⟩

theorem innerProduct_eq_trace (A B : Matrix X X' F2) : innerProduct A B = trace (A * Bᵀ) := rfl

/-- The inner product with a fixed matrix, as a linear map. -/
def against (W : Matrix X X' F2) : Matrix X X' F2 →+ F2 :=
  .mk' (innerProduct · W) fun _ _ => by simp only [innerProduct_eq_trace, Matrix.add_mul, trace_add]

theorem against_mul_mul (f : Matrix X X F2) (u v : Matrix X' X F2) (W : Matrix X' X' F2) :
    against (uᵀ * W * v) f = innerProduct (u * f * vᵀ) W := by
  simp only [against, AddMonoidHom.mk'_apply, innerProduct_eq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm u]
  simp only [Matrix.mul_assoc]

/-- The contraction of two products pairs their inner indices. -/
theorem against_mul (L : Matrix X κ F2) (R' : Matrix κ X F2) (a b : Matrix R X F2) :
    against (aᵀ * b) (L * R') = ∑ i : R × κ, (a * L) i.1 i.2 * (b * R'ᵀ) i.1 i.2 := by
  rw [Fintype.sum_prod_type]
  change innerProduct _ _ = innerProduct (a * L) (b * R'ᵀ)
  simp only [innerProduct_eq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm a]
  simp only [Matrix.mul_assoc]

/-- The lists of equations that have a nonzero solution of rank at most `r`. -/
def solvable (Q : Type) (side r : ℕ) : Set (Q → Mat side side) :=
  {H | ∃ W, (∀ i, innerProduct (H i) W = 0) ∧ W ≠ 0 ∧ W.rank ≤ r}

variable {𝒟 : Tests} {ε ε' : ℝ} {n side k r : ℕ}

/-- Equations can be left out. -/
theorem fewer_equations {Q Q' : Type} [Finite Q] [Finite Q'] (system : 𝒟.PseudorandomIn ε (solvable Q' side r)) (pick : Q ↪ Q') :
    𝒟.PseudorandomIn ε (solvable Q side r) :=
  system.image (.mk' (fun H i => H (pick i)) fun _ _ => rfl) pick.injective.surjective_comp_right
    fun _ ⟨W, h, rest⟩ => ⟨W, fun _ => h _, rest⟩

/-- A system can be planted in larger matrices, so that its solution also annihilates a given thin matrix on each side. -/
theorem plant_avoiding (system : 𝒟.PseudorandomIn ε (solvable (Fin n) side r)) (equations : Fintype.card Q ≤ n)
    (room : side + k ≤ Fintype.card X) (L L' : Matrix X (Fin k) F2) :
    𝒟.PseudorandomIn ε {f : Q → Matrix X X F2 |
      ∃ a b : Matrix (Fin r) X F2, a * L = 0 ∧ b * L' = 0 ∧ aᵀ * b ≠ 0 ∧ ∀ i, against (aᵀ * b) (f i) = 0} := by
  obtain ⟨pick⟩ : Nonempty (Q ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using equations)
  obtain ⟨u, u', hu, inv⟩ := exists_annihilator (Fin side) L (by simpa using room)
  obtain ⟨v, v', hv, inv'⟩ := exists_annihilator (Fin side) L' (by simpa using room)
  have invT : v'ᵀ * vᵀ = 1 := by rw [← transpose_mul, inv', transpose_one]
  refine ((fewer_equations system pick).lift (W := Q → Matrix X X F2)
    (.mk' (fun f i => u * f i * vᵀ) fun _ _ => funext fun _ => by simp [Matrix.mul_add, Matrix.add_mul])
    fun H => ⟨fun i => u' * H i * v'ᵀ, funext fun i => ?_⟩).weaken ?_
  · calc u * (u' * H i * v'ᵀ) * vᵀ = u * u' * H i * (v'ᵀ * vᵀ) := by simp only [Matrix.mul_assoc]
      _ = H i := by rw [inv, invT, Matrix.one_mul, Matrix.mul_one]
  rintro f ⟨W, solves, ne, rank⟩
  obtain ⟨A, B, factors⟩ := rank_le_iff_exists_mul.1 rank
  refine ⟨Aᵀ * u, B * v, by simp [Matrix.mul_assoc, hu], by simp [Matrix.mul_assoc, hv], ?_⟩
  rw [show (Aᵀ * u)ᵀ * (B * v) = uᵀ * W * v by simp only [factors, transpose_mul, transpose_transpose, Matrix.mul_assoc]]
  refine ⟨fun zero => ne ?_, fun i => (against_mul_mul _ u v W).trans (solves i)⟩
  calc W = (u * u')ᵀ * W * (v * v') := by simp [inv, inv']
    _ = u'ᵀ * (uᵀ * W * v) * v' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = 0 := by simp [zero]

/-- Read a family of matrices as a list of vectors, one for each position. An inner product with `W` is then a combination. -/
theorem relation_of_against [Finite M] {noise : Set (M → F2)}
    (h : 𝒟.PseudorandomIn ε {T : M → Matrix X X F2 | ∃ W, W ≠ 0 ∧ (fun t => against W (T t)) ∈ noise}) :
    𝒟.HomogeneousRelation ε (Fintype.card X * Fintype.card X) noise := by
  refine ⟨X × X, inferInstance, by simp, h.image (.mk' (fun T x t => T t x.1 x.2) fun _ _ => rfl)
    (fun T => ⟨fun t => .of fun x y => T (x, y) t, rfl⟩) fun T ⟨W, ne, mem⟩ =>
    ⟨fun x => W x.1 x.2, fun zero => ne (Matrix.ext fun x y => congrFun zero (x, y)),
      Set.mem_of_eq_of_mem (funext fun t => ?_) mem⟩⟩
  change _ = ∑ x, ∑ y, T t x y * W x y
  rw [codeword, Finset.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm (W x y) (T t x y)

/-- **Step 4.** Put a planted system in the place of the uniform matrices `f` of a pseudorandom family. The solution cancels their
combinations, and it can be chosen with the noise in view, to annihilate one thin matrix on each side. -/
theorem plant [Finite M] {noise : Set (M → F2)} {μ : Law Ω} (Γ : Ω → M → Q → F2) (E : Ω → M → Matrix X X F2)
    (family : 𝒟.Near ε (μ.bind fun ω => law fun (f : Q → Matrix X X F2) t => codeword f (Γ ω t) + E ω t) (unif _))
    (system : 𝒟.PseudorandomIn ε' (solvable (Fin n) side r)) (equations : Fintype.card Q ≤ n) (room : side + k ≤ Fintype.card X)
    (contracts : ∀ ω ∈ μ.support, ∃ L L' : Matrix X (Fin k) F2, ∀ a b : Matrix (Fin r) X F2, a * L = 0 → b * L' = 0 →
      (fun t => against (aᵀ * b) (E ω t)) ∈ noise) :
    𝒟.HomogeneousRelation (ε' + ε) (Fintype.card X * Fintype.card X) noise := by
  refine relation_of_against ((Tests.Mimics.bind μ fun ω hω => ?_).trans family)
  obtain ⟨L, L', contracts⟩ := contracts ω hω
  refine (plant_avoiding system equations room L L').map _ fun f ⟨a, b, left, right, ne, solves⟩ => ⟨_, ne, ?_⟩
  simp only [map_add, map_codeword, solves]
  simpa [codeword] using contracts a b left right

end PlainMinRank.Relations
