import AaronsonAmbainis.Basics.Uniform
import AaronsonAmbainis.Statements.Introduction
import Shared.Complexity.Boolean.DecisionTree
import Shared.Probability.Fourier.Cube
import Shared.Quantum.Queries.Basic
import Shared.Quantum.Queries.Indicators

/-! # Tests of the definitions of Part II -/

noncomputable section
namespace AaronsonAmbainis
open Finset Function Matrix Shared.Quantum
open scoped Kronecker
open ProductSpace (uniform)

/-- On the Boolean cube, `DegreeAtMost` is the degree of a polynomial. -/
theorem degreeAtMost_iff_polynomial {n d : ℕ} (f : (Fin n → Bool) → ℝ) :
    DegreeAtMost (Ω := uniform (Fin n) Bool) d f ↔ HasCubeDegreeLE f d :=
  ⟨DegreeIn.hasCubeDegreeLE, .of_polynomial⟩

/-- The hypotheses of Theorem 1.2 can be met: a single bit has degree one and variance `1 / 4`. -/
theorem exists_bounded_polynomial {n : ℕ} (i : Fin n) :
    ∃ f : (Fin n → Bool) → ℝ, HasCubeDegreeLE f 1 ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧ (unif (Fin n → Bool)).variance f = 1 / 4 := by
  refine ⟨fun x => if x i then 1 else 0, hasCubeDegreeLE_bit i, fun x => by cases h : x i <;> simp [h], ?_⟩
  have mean (φ : Bool → ℝ) : (unif (Fin n → Bool)).ex (fun x => φ (x i)) = (φ false + φ true) / 2 := by
    rw [unif_pi, Law.ex_pi_apply, ex_unif_bool]
  rw [Law.variance_eq, mean fun b => if b then 1 else 0, mean fun b => (if b then 1 else 0) ^ 2]
  norm_num

/-- The values must be bounded: a sum of `m²` signs, divided by `m`, has degree one, variance one and influences `4 / m²`. -/
theorem exists_unbounded_polynomial {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    HasCubeDegreeLE f 1 ∧ (unif (Fin n → Bool)).variance f = 1 ∧ ∀ i, bitInfluence f i < η := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / η + 1)
  have one : (1 : ℝ) < m := by linarith [div_pos four_pos hη]
  refine ⟨m * m, fun x => (m : ℝ)⁻¹ * ∑ i, Cube.chi {i} x, ?_, ?_, fun i => ?_⟩
  · refine HasDegreeLEIn.const_mul _ (.sum fun i _ => ?_)
    exact (hasCubeDegreeLE_comp_apply (fun b => bitSign b) i).congr fun x => (Cube.chi_singleton i x).symm
  · simp only [Law.variance_eq, mul_pow, sq (∑ i, Cube.chi {i} _), sum_mul_sum, Law.ex_const_mul, Law.ex_sum,
      Cube.ex_chi_mul_chi, Cube.ex_chi, singleton_inj, singleton_ne_empty]
    simp
    field_simp
  · have change (x : Fin (m * m) → Bool) : ((m : ℝ)⁻¹ * ∑ j, Cube.chi {j} x -
        (m : ℝ)⁻¹ * ∑ j, Cube.chi {j} (update x i (!x i))) ^ 2 = 4 / m ^ 2 := by
      rw [← mul_sub, ← sum_sub_distrib, Fintype.sum_eq_single i fun j hj => by simp [hj]]
      cases h : x i <;> simp [h, bitSign_bool] <;> ring
    simp only [bitInfluence, change, Law.ex_const]
    rw [div_add_one hη.ne', div_lt_iff₀ hη] at hm
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hη (sub_pos.2 one)]

/-- The hypotheses of Theorem 6.1 can be met with `ξ` as small as we like: the average of `n` bits has a certificate of
size one in which every weight is `1 / n`. -/
theorem isCertificate_average (n : ℕ) :
    IsCertificate (Ω := uniform (Fin n) Bool) (fun x => ∑ i, if x i then (n : ℝ)⁻¹ else 0) (fun _ _ => (n : ℝ)⁻¹) 1 where
  nonneg _ _ := by positivity
  sum_le _ := by simpa using mul_inv_le_one (a := (n : ℝ))
  change_le x z := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    cases x i <;> cases z i <;> simp

/-- A function with a certificate of size zero is constant. -/
theorem IsCertificate.eq_of_size_zero {Ω : ProductSpace} {f : Ω → ℝ} {W : Ω → Ω.Coord → ℝ} (h : IsCertificate f W 0)
    (x z : Ω) : f z = f x := by
  have none : changedWeight (W x) x z ≤ 0 :=
    (sum_le_sum fun i _ => by split_ifs; exacts [h.nonneg x i, le_rfl]).trans (h.sum_le x)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 ((h.change_le x z).trans none))

/-- Quantum queries interfere as they should: Deutsch's algorithm finds the parity of two bits with one query. -/
theorem exists_deutsch : ∃ A : QueryAlgorithm (Fin 2 × Bool) Bool,
    A.queries = 1 ∧ ∀ x, A.acceptance (phaseOracle x) = if x 0 = x 1 then 0 else 1 := by
  -- Any number of absolute value `1 / √2` will do as the amplitude.
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ‖c‖ ^ 2 = 1 / 2 := ⟨⟨1 / 2, 1 / 2⟩, by norm_num [Complex.sq_norm]⟩
  have conj_mul : starRingEnd ℂ c * c = 1 / 2 := by rw [Complex.conj_mul', ← Complex.ofReal_pow, hc]; norm_num
  let hadamard : Op (Fin 2) := of fun i j => if i = 1 ∧ j = 1 then -c else c
  have unitary : IsUnitary hadamard := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_two, conj_mul]
  refine ⟨{
    Work := Unit
    queries := 1
    start := fun r => if r.1.2 then c else 0
    start_isState := by simp [IsState, normSq, Fintype.sum_prod_type, hc]
    step := fun _ => hadamard ⊗ₖ (1 : Op Bool) ⊗ₖ (1 : Op Unit)
    step_isUnitary := fun _ => (unitary.kronecker isUnitary_one).kronecker isUnitary_one
    output := fun r => r.1.1 = 1 }, rfl, fun x => ?_⟩
  have full : ‖c * c + c * c‖ = 1 := by rw [← two_mul, ← sq, norm_mul, norm_pow, hc]; norm_num
  simp only [QueryAlgorithm.acceptance, QueryAlgorithm.prob, QueryAlgorithm.state_succ, QueryAlgorithm.state_zero,
    outcomeProb_eq, Fintype.sum_prod_type, kronecker_one_mulVec, phaseOracle, mulVec_diagonal]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hadamard, h0, h1, full, -neg_add_rev, ← neg_add]

/-- The conclusion of Theorem 1.1 demands what it should: to simulate Deutsch's algorithm, with `ε` and `δ` below `1 / 2`,
a tree needs both bits. -/
theorem deutsch_forces_queries : ∃ A : QueryAlgorithm (Fin 2 × Bool) Bool, A.queries = 1 ∧
    ∀ (g : Complexity.DecisionTree (Fin 2) ℝ) (ε δ : ℝ), ε < 1 / 2 → δ < 1 / 2 →
      (unif (Fin 2 → Bool)).pr (fun x => ε < |A.acceptance (phaseOracle x) - g.eval x|) ≤ δ → 2 ≤ g.depth := by
  obtain ⟨A, one, parity⟩ := exists_deutsch
  refine ⟨A, one, fun g ε δ hε hδ accurate => le_of_not_gt fun shallow => ?_⟩
  -- A tree of depth at most one ignores some bit `j`.
  obtain ⟨j, ignores⟩ : ∃ j, ∀ x, g.eval (update x j (!x j)) = g.eval x := by
    obtain b | ⟨i, next⟩ := g
    · exact ⟨0, fun _ => rfl⟩
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨j, fun x => ?_⟩
    have leaf := (Complexity.DecisionTree.depth_next_lt i next (x i)).trans_le (Nat.le_of_lt_succ shallow)
    rw [Complexity.DecisionTree.eval, Complexity.DecisionTree.eval, update_of_ne hj.symm]
    cases h : next (x i)
    · rfl
    · simp [h, Complexity.DecisionTree.depth] at leaf
  -- Flipping it changes the parity, so the tree errs on one input of each pair.
  let flip (x : Fin 2 → Bool) := update x j (!x j)
  have involutive : Involutive flip := fun x => by simp [flip]
  have same := pr_unif_equiv involutive.toPerm fun x => ε < |A.acceptance (phaseOracle x) - g.eval x|
  have either := Law.pr_le_add (unif (Fin 2 → Bool)) (E := fun _ => True)
    (F := fun x => ε < |A.acceptance (phaseOracle x) - g.eval x|)
    (G := fun x => ε < |A.acceptance (phaseOracle (flip x)) - g.eval (flip x)|) fun x _ => by
      have differ : flip x 0 = flip x 1 ↔ ¬x 0 = x 1 := by
        fin_cases j <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [flip, h0, h1]
      simp only [parity, differ, flip, ignores, lt_abs]
      by_contra! both
      by_cases h : x 0 = x 1 <;> simp [h] at both <;> linarith [both.1.1, both.1.2, both.2.1, both.2.2]
  rw [Law.pr_true] at either
  exact absurd (either.trans (add_le_add accurate (same.trans_le accurate))) (by linarith)

end AaronsonAmbainis
