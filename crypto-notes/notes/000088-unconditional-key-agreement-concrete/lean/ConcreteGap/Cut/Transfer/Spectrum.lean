import ConcreteGap.Cut.Transfer.Averages
import Shared.LinearAlgebra.Spectral

/-!
# The size of a moving average on a finite graph

The adjacency operator of a finite cubic graph is symmetric, with eigenvalues in `[-3, 3]`. So an inequality between polynomials
on this interval bounds a quadratic form in moving averages.
-/

noncomputable section
namespace ConcreteGap.CubicGraph
open Polynomial Finset Matrix

variable {V : Type} [Fintype V] (G : CubicGraph V)

theorem dot_adjacency (f g : V → ℝ) : f ⬝ᵥ G.adjacency g = ∑ h : V × Fin 3, f h.1 * g (G.mate h).1 := by
  simp only [dotProduct, adjacency_apply, Fintype.sum_prod_type, Finset.mul_sum]

theorem adjacency_symmetric (f g : V → ℝ) : f ⬝ᵥ G.adjacency g = g ⬝ᵥ G.adjacency f := by
  rw [dot_adjacency, dot_adjacency, ← G.sum_mate]
  simp only [G.mate_mate, mul_comm]

theorem sum_edge_squares (α β : ℝ) (y : V → ℝ) :
    ∑ h : V × Fin 3, (α * (y h.1 + y (G.mate h).1) ^ 2 + β * (y h.1 - y (G.mate h).1) ^ 2) =
      6 * (α + β) * (y ⬝ᵥ y) + 2 * (α - β) * (y ⬝ᵥ G.adjacency y) := by
  have tails : ∑ h : V × Fin 3, y h.1 ^ 2 = 3 * (y ⬝ᵥ y) := by simp [dotProduct, Fintype.sum_prod_type, Finset.mul_sum, sq]
  have expand (s s' : ℝ) : α * (s + s') ^ 2 + β * (s - s') ^ 2 = (α + β) * (s ^ 2 + s' ^ 2) + 2 * (α - β) * (s * s') := by ring
  simp only [expand, sum_add_distrib, ← Finset.mul_sum]
  rw [G.sum_mate fun h => y h.1 ^ 2, tails, dot_adjacency]
  ring

/-- The adjacency operator has an orthonormal basis of eigenvectors, with eigenvalues in `[-3, 3]`. -/
theorem exists_eigenbasis : ∃ (e : V → V → ℝ) (μ : V → ℝ), (∀ j, -3 ≤ μ j ∧ μ j ≤ 3) ∧
    (∀ j f, e j ⬝ᵥ G.adjacency f = μ j * (e j ⬝ᵥ f)) ∧ ∀ f g : V → ℝ, f ⬝ᵥ g = ∑ j, (e j ⬝ᵥ f) * (e j ⬝ᵥ g) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Matrix V V ℝ, ∀ f, A *ᵥ f = G.adjacency f := ⟨_, LinearMap.toMatrix'_mulVec G.adjacency⟩
  have hermitian : A.IsHermitian := by
    ext v w
    simpa [← hA] using G.adjacency_symmetric (Pi.single w 1) (Pi.single v 1)
  obtain ⟨U, μ, diagonal⟩ : ∃ U μ, A.IsDiagonalization U μ := ⟨_, _, hermitian.isDiagonalization⟩
  have eigen (j : V) (f : V → ℝ) : Uᵀ j ⬝ᵥ G.adjacency f = μ j * (Uᵀ j ⬝ᵥ f) := by
    rw [adjacency_symmetric, ← hA, diagonal.mulVec_col, dotProduct_smul, dotProduct_comm, smul_eq_mul]
  refine ⟨fun j => Uᵀ j, μ, fun j => ?_, eigen, fun f g => ?_⟩
  · have unit : Uᵀ j ⬝ᵥ Uᵀ j = 1 := diagonal.star_col_dotProduct_self j
    have nonneg (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) : 0 ≤ 6 * (α + β) + 2 * (α - β) * μ j := by
      have := G.sum_edge_squares α β (Uᵀ j)
      rw [eigen, unit, mul_one, mul_one] at this
      exact this ▸ sum_nonneg fun _ _ => by positivity
    constructor <;> linarith [nonneg 1 0 zero_le_one le_rfl, nonneg 0 1 le_rfl zero_le_one]
  · have complete : U * Uᵀ = 1 := diagonal.mul_conjTranspose_self
    show _ = (Uᵀ *ᵥ f) ⬝ᵥ (Uᵀ *ᵥ g)
    rw [mulVec_transpose U f, ← dotProduct_mulVec, mulVec_mulVec, complete, one_mulVec]

/-- **The spectral bound.** A quadratic form over the edges, applied to a sum `y` of moving averages, is bounded as it is at each
eigenvalue. -/
theorem sum_edge_squares_le {n : ℕ} {T : Fin n → ℝ[X]} {α β Λ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (bound : ∀ μ, -3 ≤ μ → μ ≤ 3 → (α * (3 + μ) + β * (3 - μ)) * ∑ a, (T a).eval μ ^ 2 ≤ Λ) (u : Fin n → V → ℝ) {y : V → ℝ}
    (hy : y = ∑ a, G.average (T a) (u a)) :
    ∑ h : V × Fin 3, (α * (y h.1 + y (G.mate h).1) ^ 2 + β * (y h.1 - y (G.mate h).1) ^ 2) ≤ 2 * Λ * ∑ a, u a ⬝ᵥ u a := by
  obtain ⟨e, μ, range, eigen, parseval⟩ := G.exists_eigenbasis
  have average (j : V) (p : ℝ[X]) (f : V → ℝ) : e j ⬝ᵥ G.average p f = p.eval (μ j) * (e j ⬝ᵥ f) := by
    induction p using Polynomial.induction_on generalizing f with
    | C a => simp [average, Module.algebraMap_end_apply]
    | add p q hp hq => rw [eval_add, add_mul, ← hp, ← hq]; simp [average]
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc, eval_mul, eval_X, mul_assoc (eval _ _), ← eigen, ← ih]
      simp only [average, map_mul _ (C a * X ^ k), aeval_X, Module.End.mul_apply]
  rw [sum_edge_squares, parseval y y, parseval y (G.adjacency y), sum_congr rfl fun a _ => parseval (u a) (u a), sum_comm,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have cauchy : (e j ⬝ᵥ y) ^ 2 ≤ (∑ a, (T a).eval (μ j) ^ 2) * ∑ a, (e j ⬝ᵥ u a) ^ 2 := by
    simp only [hy, dotProduct_sum, average]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have weight : 0 ≤ α * (3 + μ j) + β * (3 - μ j) :=
    add_nonneg (mul_nonneg hα (by linarith [(range j).1])) (mul_nonneg hβ (by linarith [(range j).2]))
  simp only [eigen, ← sq]
  linarith [mul_le_mul_of_nonneg_left cauchy weight,
    mul_le_mul_of_nonneg_right (bound _ (range j).1 (range j).2) (sum_nonneg fun a (_ : a ∈ univ) => sq_nonneg (e j ⬝ᵥ u a))]

end ConcreteGap.CubicGraph
