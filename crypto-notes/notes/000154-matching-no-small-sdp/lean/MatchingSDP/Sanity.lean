import MatchingSDP.Formulations.FreeVariables
import MatchingSDP.Formulations.Linear
import MatchingSDP.Matching
import MatchingSDP.MaxCSP.Instances
import Shared.LinearAlgebra.PositiveMatrices
import Shared.Probability.Part

/-!
# Tests of the definitions

A lower bound is cheap if the model is too weak. The theorems here show that formulations, psd factorizations and
relaxations can do what they should, and that the main theorem covers the other usual ways to write a program. Nothing
else depends on this file.
-/

namespace MatchingSDP.Sanity

open Matrix Filter
open SimpleGraph (completeGraph)

/-! ## Formulations can be small -/

/-- The polytope of all subsets is the solid cube. -/
theorem polytope_univ (ι : Type) [Fintype ι] : polytope (ι := ι) Set.univ = {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  classical
  have vertices : incidence '' Set.univ = Set.univ.pi fun _ : ι => {0, 1} := by
    refine subset_antisymm (Set.image_subset_iff.2 fun S _ i _ => Set.indicator_eq_zero_or_self S 1 i) fun x hx => ?_
    refine ⟨{i | x i = 1}, trivial, funext fun i => ?_⟩
    obtain h | (h : x i = 1) := hx i trivial <;> simp [incidence_apply, h]
  ext x
  simp [polytope, vertices, Pi.le_def, forall_and, -Set.image_univ]

private theorem polytope_bounded {ι : Type} (family : Set (Set ι)) (i : ι) : ∃ b, ∀ x ∈ polytope family, x i ≤ b :=
  ⟨1, polytope_subset (convex_halfSpace_le (LinearMap.proj i).isLinear 1) fun S _ => incidence_le_one S i⟩

/-- The cube has `2^n` vertices and a formulation of size `2n`. -/
theorem cube_hasFormulation (n : ℕ) : HasFormulation (polytope (ι := Fin n) Set.univ) (2 * n) := by
  let x (i : Fin n) : (Fin n → ℝ) →ᵃ[ℝ] ℝ := .proj i
  rw [two_mul]
  refine hasFormulation_of_linearInequalities ⊤ (.pi (Fin.append x fun i => .const ℝ _ 1 - x i)) (.id ℝ _)
    (polytope_bounded _) ?_
  simp only [Fin.forall_fin_add, AffineMap.pi_apply, Fin.append_left, Fin.append_right]
  simp [polytope_univ, forall_and, x]

/-- The disc, which has no linear formulation at all, has a semidefinite one of size 2. -/
theorem disc_hasFormulation : HasFormulation {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} 2 := by
  have psd (a b : ℝ) : (!![1 + a, b; b, 1 - a]).PosSemidef ↔ a ^ 2 + b ^ 2 ≤ 1 := by
    refine ⟨fun h => ?_, fun h => posSemidef_iff_sum_nonneg.2 ⟨by simp [Fin.forall_fin_two], fun x => ?_⟩⟩
    · have : b ^ 2 ≤ (1 + a) * (1 - a) := by simpa using h.norm_apply_sq_le 0 1
      linarith
    · suffices 0 ≤ (1 + a) * x 0 ^ 2 + 2 * b * x 0 * x 1 + (1 - a) * x 1 ^ 2 from this.trans_eq (by simp; ring)
      linarith [sq_nonneg ((1 + a) * x 0 + b * x 1), sq_nonneg (b * x 0 + (1 - a) * x 1),
        mul_nonneg (sub_nonneg.2 h) (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]
  let A : (Fin 2 → ℝ) →ᵃ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    .const ℝ _ 1 + (Fintype.linearCombination ℝ ![!![1, 0; 0, -1], !![0, 1; 1, 0]]).toAffineMap
  have entries (x) : A x = !![1 + x 0, x 1; x 1, 1 - x 0] := by
    simp [A, Fintype.linearCombination_apply, one_fin_two, sub_eq_add_neg]
  refine hasFormulation_of_matrixInequality ⊤ A (.id ℝ _) (fun i => ⟨1, fun x hx => ?_⟩) (by simp [entries, psd])
  have : x i ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by fin_cases i <;> simp [sq_nonneg]
  linarith [sq_nonneg (x i - 1), hx.out]

/-- The matrix `(i - j)²`, of any order, has a psd factorization of size 2. (Its nonnegative rank is unbounded.) -/
theorem distanceMatrix_hasPsdFactorization : HasPsdFactorization (of fun i j : ℕ => ((i : ℝ) - j) ^ 2) 2 := by
  have psd (v : Fin 2 → ℝ) : (vecMulVec v v).PosSemidef := by simpa using posSemidef_vecMulVec_self_star v
  refine ⟨_, _, fun i => psd ![i, 1], fun j => psd ![1, -j], fun i j => ?_⟩
  simp [trace, Matrix.mul_apply, vecMulVec]
  ring

/-- Bipartite matching has a linear formulation with one variable for each edge, by the theorem of Birkhoff and von
Neumann. So the lower bound is a property of the graph. -/
theorem bipartite_hasLinearFormulation (n : ℕ) :
    HasLinearFormulation (perfectMatchingPolytope (completeBipartiteGraph (Fin n) (Fin n))) (n * n) := by
  classical
  let edges : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Sym2 (Fin n ⊕ Fin n) → ℝ :=
    { toFun X := Sym2.lift ⟨fun
        | .inl i, .inr j | .inr j, .inl i => X i j
        | _, _ => 0, by rintro (_ | _) (_ | _) <;> rfl⟩
      map_add' X Y := funext (Sym2.ind (by rintro (_ | _) (_ | _) <;> simp))
      map_smul' c X := funext (Sym2.ind (by rintro (_ | _) (_ | _) <;> simp)) }
  let partner (σ : Equiv.Perm (Fin n)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.elim (.inr ∘ σ) (.inl ∘ σ.symm)
  have pairing (σ) : IsPairing (completeBipartiteGraph (Fin n) (Fin n)) (partner σ) :=
    ⟨by rintro (_ | _) <;> simp [partner], by rintro (_ | _) <;> simp [partner]⟩
  have vertex (σ : Equiv.Perm (Fin n)) : edges (σ.permMatrix ℝ) = incidence (pairs (partner σ)) :=
    funext <| Sym2.ind <| by
      rintro (_ | _) (_ | _) <;> simp [edges, incidence_apply, (pairing σ).mem_pairs, partner, PEquiv.toMatrix_apply,
        Equiv.eq_symm_apply, eq_comm]
  have all (m) (h : IsPairing (completeBipartiteGraph (Fin n) (Fin n)) m) : ∃ σ, m = partner σ := by
    choose f hf using fun i => Sum.isRight_iff.1 (show (m (.inl i)).isRight by simpa using h.adj (.inl i))
    choose g hg using fun j => Sum.isLeft_iff.1 (show (m (.inr j)).isLeft by simpa using h.adj (.inr j))
    exact ⟨⟨f, g, fun i => by simpa [hf, hg] using h.involutive (.inl i),
      fun j => by simpa [hf, hg] using h.involutive (.inr j)⟩, funext (Sum.rec hf hg)⟩
  have vertices : incidence '' {M | (completeBipartiteGraph (Fin n) (Fin n)).IsPerfectMatching M} =
      edges '' {x | ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ = x} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨M, hM, rfl⟩
      obtain ⟨m, hm, rfl⟩ := exists_pairing hM
      obtain ⟨σ, rfl⟩ := all m hm
      exact ⟨_, ⟨σ, rfl⟩, vertex σ⟩
    · rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨_, (pairing σ).isPerfectMatching, (vertex σ).symm⟩
  let matrix : (Fin n × Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := .pi fun i => .pi fun j => .proj (i, j)
  have nonneg : matrix '' {y | ∀ a, 0 ≤ y a} = {X | ∀ i j, 0 ≤ X i j} := by
    refine subset_antisymm ?_ fun X hX => ⟨fun a => X a.1 a.2, fun a => hX _ _, rfl⟩
    rintro _ ⟨y, hy, rfl⟩ i j
    exact hy (i, j)
  let ones : Fin n → ℝ := 1
  rw [perfectMatchingPolytope, polytope, vertices, ← edges.image_convexHull,
    ← doublyStochastic_eq_convexHull_permMatrix]
  have orthant := (hasLinearFormulation_nonneg (A := Fin n × Fin n) (r := n * n) (by simp)).image matrix
  convert ((nonneg ▸ orthant).slice (.pi fun i => ∑ j, entryLinearMap ℝ ℝ i j) ones).slice
    (.pi fun j => ∑ i, entryLinearMap ℝ ℝ i j) ones |>.image edges
  ext X
  simp [mem_doublyStochastic_iff_sum, funext_iff, ones, and_assoc]

/-- A graph without perfect matchings has a formulation of size 0. So the graphs of Theorem 1.1 have perfect
matchings. -/
theorem hasFormulation_zero {V : Type} {Γ : SimpleGraph V} (h : ∀ M, ¬Γ.IsPerfectMatching M) :
    HasFormulation (perfectMatchingPolytope Γ) 0 :=
  ⟨∅, 0, ⟨⊥, (Set.eq_empty_of_forall_notMem fun _ h => h.1).symm⟩, by simp [perfectMatchingPolytope, polytope, h]⟩

open scoped Pointwise in
/-- The matching polytope is within every factor `1 + ε` of itself and has a formulation. So the hypotheses of Corollary
6.1(e) can be met. -/
theorem matchingPolytope_approximates {V : Type} [Fintype V] (Γ : SimpleGraph V) {ε : ℝ} (hε : 0 ≤ ε) :
    matchingPolytope Γ ⊆ (1 + ε) • matchingPolytope Γ ∧ ∃ r, HasFormulation (matchingPolytope Γ) r := by
  classical
  have empty : (0 : Sym2 V → ℝ) ∈ matchingPolytope Γ := by
    simpa [incidence, matchingPolytope, Pi.zero_def] using
      incidence_mem_polytope (family := {M | Γ.IsMatching M}) (S := ∅)
        ⟨⊥, fun _ h => h.elim, SimpleGraph.Subgraph.edgeSet_bot⟩
  refine ⟨fun x hx => ⟨(1 + ε)⁻¹ • x, (convex_convexHull ..).smul_mem_of_zero_mem empty hx
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, smul_inv_smul₀ (by positivity) x⟩, ?_⟩
  rw [matchingPolytope, polytope, Set.image_eq_range]
  exact ⟨_, (hasLinearFormulation_convexHull_range _ le_rfl).hasFormulation⟩

/-- A nonnegative matrix has a psd factorization whose size is the number of rows. -/
theorem hasPsdFactorization_of_nonneg {ι κ : Type} [Fintype ι] {S : Matrix ι κ ℝ} (h : ∀ i j, 0 ≤ S i j) :
    HasPsdFactorization S (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨fun i => diagonal fun k => if k = e i then 1 else 0, fun j => diagonal fun k => S (e.symm k) j,
    fun i => posSemidef_diagonal_iff.2 fun k => by split_ifs <;> simp,
    fun j => posSemidef_diagonal_iff.2 fun k => h _ _, fun i j => by simp [trace]⟩

/-- The slack matrix of a graph on `n` vertices has psd rank at most `2^n`. So Theorems 5.3 and 5.4 bound a finite rank,
and Theorem 5.3(a) is tight up to the constant in the exponent. -/
theorem slackMatrix_hasPsdFactorization {V : Type} [Fintype V] (Γ : SimpleGraph V) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ r ≤ 2 ^ Fintype.card V, HasPsdFactorization (slackMatrix Γ ε) r := by
  classical
  refine ⟨_, (Fintype.card_subtype_le _).trans_eq Fintype.card_finset, hasPsdFactorization_of_nonneg fun U M => ?_⟩
  rw [slackMatrix_apply]
  linarith [one_le_sum_cut M.2 U.2]

/-! ## Other ways to write a program -/

/-- **Theorem 1.1 for linear matrix inequalities.** The program may have any number of free variables and equations
beside the condition that an `r × r` matrix of affine functions be psd. -/
theorem matrixInequality_bound : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n →
    ∀ (m r : ℕ) (L : AffineSubspace ℝ (Fin m → ℝ)) (A : (Fin m → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ)
      (ψ : (Fin m → ℝ) →ᵃ[ℝ] Sym2 (Fin n) → ℝ),
      perfectMatchingPolytope (completeGraph (Fin n)) = ψ '' {w ∈ L | (A w).PosSemidef} → (2 : ℝ) ^ (c * n) ≤ r := by
  obtain ⟨c, hc, bound⟩ := perfectMatching_bound
  exact ⟨c, hc, bound.mono fun n bound even m r L A ψ hK =>
    bound even r (hasFormulation_of_matrixInequality L A ψ (polytope_bounded _) hK)⟩

/-- **Rothvoss's theorem.** A linear program that projects onto the perfect matching polytope has `2^Ω(n)`
inequalities. -/
theorem rothvoss : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n →
    ∀ (m r : ℕ) (L : AffineSubspace ℝ (Fin m → ℝ)) (A : Matrix (Fin r) (Fin m) ℝ) (b : Fin r → ℝ)
      (ψ : (Fin m → ℝ) →ᵃ[ℝ] Sym2 (Fin n) → ℝ),
      perfectMatchingPolytope (completeGraph (Fin n)) = ψ '' {w ∈ L | A *ᵥ w ≤ b} → (2 : ℝ) ^ (c * n) ≤ r := by
  obtain ⟨c, hc, bound⟩ := perfectMatching_bound
  refine ⟨c, hc, bound.mono fun n bound even m r L A b ψ hK => bound even r ?_⟩
  exact hasFormulation_of_linearInequalities L (.const ℝ _ b - A.mulVecLin.toAffineMap) ψ
    (polytope_bounded _) (by simpa [Pi.le_def] using hK)

/-- **The costs may enter through any affine objective**, and the program may lose a constant factor. It has a point for
each perfect matching, at which the objective is the cost of the matching. If its value is always at least `ρ` times the
least cost, then it has size `2^Ω(n)`. -/
theorem objective_bound {ρ : ℝ} (ρ₀ : 0 < ρ) (ρ₁ : ρ ≤ 1) : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n →
    ∀ (r : ℕ) (S : Set (Matrix (Fin r) (Fin r) ℝ)) (point : Set (Sym2 (Fin n)) → Matrix (Fin r) (Fin r) ℝ)
      (objective : (Sym2 (Fin n) → ℝ) → Matrix (Fin r) (Fin r) ℝ →ᵃ[ℝ] ℝ), IsSpectrahedron S →
      (∀ M, (completeGraph (Fin n)).IsPerfectMatching M →
        point M ∈ S ∧ ∀ cost, objective cost (point M) = cost ⬝ᵥ incidence M) →
      (∀ cost ≥ 0, ∀ Y ∈ S, ∃ M, (completeGraph (Fin n)).IsPerfectMatching M ∧
        ρ * (cost ⬝ᵥ incidence M) ≤ objective cost Y) →
      (2 : ℝ) ^ (c * n) ≤ r := by
  classical
  obtain ⟨Γ, -, -, c, hc, bound⟩ := oddSet_bound
  have absorb : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (c / 2 * n) + 1 ≤ ρ * 2 ^ (c * n) := by growth
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [bound, absorb] with n bound absorb even r S point objective spectrahedron exact close
  -- The edges that leave an odd set cost 1, and the others are free.
  let cost (U : Finset (Fin n)) : Sym2 (Fin n) → ℝ := fun e => if e ∈ cut U then 1 else 0
  have leaving (U M) : cost U ⬝ᵥ incidence M = ∑ e ∈ cut U, incidence M e := by simp [cost, dotProduct]
  have size := (bound even (1 - ρ) (by linarith) (by linarith)).1.needsSize (K := S)
    (fun U => objective (cost U.1) - .const ℝ _ ρ) (fun M => point M.1)
    (fun U Y hY => by
      obtain ⟨M, hM, le⟩ := close (cost U.1) (fun e => by simp only [cost]; positivity) Y hY
      rw [leaving] at le
      exact sub_nonneg.2 ((le_mul_of_one_le_right ρ₀.le (one_le_sum_cut hM U.2)).trans le))
    (fun M => (exact _ (isPerfectMatching_mono M.2 le_top)).1)
    (fun U M => by
      simp only [AffineMap.coe_sub, Pi.sub_apply, (exact _ (isPerfectMatching_mono M.2 le_top)).2, leaving,
        slackMatrix_apply, AffineMap.coe_const, Function.const_apply]
      ring)
    r ⟨_, .id ℝ _, spectrahedron, (Set.image_id _).symm⟩
  rw [sub_sub_cancel] at size
  linarith

/-- **The optimum need not be attained.** It is enough that, for every cost, the program and the polytope have the same
infimum. -/
theorem infimum_bound : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n → ∀ K : Set (Sym2 (Fin n) → ℝ),
    (∀ cost, lowerBounds ((cost ⬝ᵥ ·) '' K) =
      lowerBounds ((cost ⬝ᵥ ·) '' perfectMatchingPolytope (completeGraph (Fin n)))) → NeedsSize K (2 ^ (c * n)) := by
  classical
  obtain ⟨Γ, -, -, c, hc, bound⟩ := oddSet_bound
  have absorb : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (c / 2 * n) + (n ^ 2 + 2) ≤ 1 / 2 * 2 ^ (c * n) := by growth
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [bound, absorb, eventually_gt_atTop 0] with n bound absorb pos even K same r hK
  have valid (cost b) (h : ∀ M, (completeGraph (Fin n)).IsPerfectMatching M → b ≤ cost ⬝ᵥ incidence M) :
      ∀ x ∈ K, b ≤ cost ⬝ᵥ x := fun x hx => (same cost).ge (Set.forall_mem_image.2 fun _ hy =>
    polytope_subset (convex_halfSpace_ge (dotProductBilin ℝ ℝ cost).isLinear b) h hy) ⟨x, hx, rfl⟩
  let η : ℝ := 1 / (2 * n ^ 2)
  -- Each perfect matching is nearly above a point of `K`.
  have near (M : {M // (Γ n).IsPerfectMatching M}) : ∃ x ∈ K, ∀ e, x e ≤ incidence M.1 e + η := by
    let cost (e) := 1 - 2 * incidence M.1 e
    have : cost ⬝ᵥ incidence M.1 + η ∉ lowerBounds ((cost ⬝ᵥ ·) '' K) := fun h =>
      not_le.2 (lt_add_of_pos_right _ (by positivity))
        ((same cost).le h ⟨_, incidence_mem_polytope (isPerfectMatching_mono M.2 le_top), rfl⟩)
    simp only [lowerBounds, Set.mem_ofPred, Set.forall_mem_image, not_forall, not_le] at this
    obtain ⟨x, hx, lt⟩ := this
    have range (e) : 0 ≤ x e ∧ x e ≤ 1 :=
      ⟨by simpa using valid (Pi.single e 1) 0 (by simp [incidence_nonneg]) x hx,
        by simpa using valid (Pi.single e (-1)) (-1) (by simp [incidence_le_one]) x hx⟩
    have term (e) : |x e - incidence M.1 e| = cost e * x e - cost e * incidence M.1 e := by
      by_cases h : e ∈ M.1 <;> simp [cost, incidence_apply, h, abs_of_nonneg, abs_of_nonpos, range] <;> ring
    refine ⟨x, hx, fun e => ?_⟩
    have := Finset.single_le_sum (fun e _ => abs_nonneg (x e - incidence M.1 e)) (Finset.mem_univ e)
    simp only [term, Finset.sum_sub_distrib] at this
    rw [← term] at this
    linarith [le_abs_self (x e - incidence M.1 e), show cost ⬝ᵥ x = ∑ e, cost e * x e from rfl,
      show cost ⬝ᵥ incidence M.1 = ∑ e, cost e * incidence M.1 e from rfl]
  choose x hx near using near
  -- The slack at the matching, plus `1/2`, is the slack at that point plus a slack matrix of the nonnegative vectors.
  let leaves (U : Finset (Fin n)) (e) : ℝ := if e ∈ cut U then 1 else 0
  have sum (U) (y : _ → ℝ) : leaves U ⬝ᵥ y = ∑ e ∈ cut U, y e := by simp [leaves, dotProduct]
  have slack := hK.hasPsdFactorization
    (fun U : {U : Finset (Fin n) // Odd U.card} => (total (cut U.1)).toAffineMap - .const ℝ _ 1) x
    (fun U y hy => by simpa [sum] using valid (leaves U.1) 1 (fun M hM => sum .. ▸ one_le_sum_cut hM U.2) y hy) hx
  have edges : Fintype.card (Sym2 (Fin n)) ≤ n * n :=
    (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans_eq (by simp)
  have rest := (hasLinearFormulation_nonneg edges).hasFormulation.hasPsdFactorization
    (fun U : {U : Finset (Fin n) // Odd U.card} =>
      (total (cut U.1)).toAffineMap + .const ℝ _ (1 / 2 - (cut U.1).card * η))
    (fun M e => incidence M.1 e + η - x M e) (fun U y hy => ?_) fun M e => sub_nonneg.2 (near M e)
  · have := (bound even (1 / 2) (by norm_num) (by norm_num)).1 _ (by
      convert slack.add rest using 1
      ext U M
      simp [slackMatrix_apply, Finset.sum_add_distrib]
      ring)
    push_cast at this
    linarith
  · have : ((cut U.1).card : ℝ) ≤ n ^ 2 := by exact_mod_cast (Finset.card_le_univ _).trans (edges.trans_eq (sq n).symm)
    have : (cut U.1).card * η ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    exact add_nonneg (by simpa using Finset.sum_nonneg fun e _ => hy e) (sub_nonneg.2 this)

/-! ## Relaxations can be exact, or small -/

/-- Every Max-`P` has an exact relaxation of size `2^n`, whose diagonal is a distribution on the assignments. So the
hypotheses of Corollary 7.2 can be met, and its bound is tight up to the constant in the exponent. -/
theorem exists_exact_relaxation (P : Predicate) (n : ℕ) :
    ∃ R : Relaxation P n (2 ^ n), (∀ c s, s ≤ c → R.Achieves .univ c s) ∧ R.HasRatio .univ 1 := by
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
  let R : Relaxation P n (2 ^ n) :=
    { feasible := {Y | Y.trace = 1 ∧ Y.PosSemidef}
      point x := diagonal fun k => if k = e x then 1 else 0
      objective I := (∑ x, value P I x • entryLinearMap ℝ ℝ (e x) (e x)).toAffineMap
      isSpectrahedron := ⟨levelSet (traceLinearMap _ ℝ ℝ) 1, by simp⟩
      point_mem x := ⟨by simp [trace], posSemidef_diagonal_iff.2 fun k => by split_ifs <;> simp⟩
      objective_point I x := by simp }
  have exact (c s : ℝ) (le : s ≤ c) : R.Achieves .univ c s := fun I _ optimum Y ⟨total, psd⟩ =>
    calc R.objective I Y = ∑ x, value P I x * Y (e x) (e x) := by simp [R]
      _ ≤ ∑ x, c * Y (e x) (e x) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ((optimum x).trans le) psd.diag_nonneg
      _ = c * Y.trace := by rw [← Finset.mul_sum, e.sum_comp fun k => Y k k]; rfl
      _ = c := by rw [total, mul_one]
  refine ⟨R, exact, fun I _ Y hY => ?_⟩
  obtain ⟨x, best⟩ := Finite.exists_max (value P I)
  exact ⟨x, (one_mul _).trans_le (exact _ _ le_rfl I trivial best Y hY)⟩

/-- A random assignment satisfies `7/8` of the clauses on average, so some assignment satisfies that many. -/
theorem exists_seven_eighths {n : ℕ} (I : Instance n) :
    ∃ x : Fin n → Bool, 7 / 8 * (I.length : ℝ) ≤ I.countP fun C => or3 fun i => x (C.var i) == C.sign i := by
  have clause (C : Constraint n) :
      ((unif (Fin n → Bool)).ex fun x => if or3 fun i => x (C.var i) == C.sign i then 1 else 0) = 7 / 8 := by
    have seven : ∀ sign : Fin 3 → Bool, Finset.card {b : Fin 3 → Bool | or3 fun i => b i == sign i} = 7 := by decide
    rw [ex_unif_comp (law_restrict C.var.injective) fun b => if or3 fun i => b i == C.sign i then 1 else 0, ex_unif]
    norm_num [seven]
  refine ((unif (Fin n → Bool)).exists_ex_le fun x => I.countP fun C => or3 fun i => x (C.var i) == C.sign i).imp
    fun x => le_of_eq_of_le ?_
  induction I with
  | nil => simp
  | cons C I ih => simp [List.countP_cons, Law.ex_add, clause, ← ih, mul_add]

/-- Max-3SAT has a relaxation of polynomial size with the ratio `7/8`, so that threshold is sharp. It has a variable in
`[0, 1]` for each possible clause, and no other constraints. -/
theorem exists_small_relaxation (n : ℕ) : ∃ R : Relaxation or3 n (16 * n ^ 3), R.HasRatio .univ (7 / 8) := by
  let e : Fin (16 * n ^ 3) ≃ (Fin 3 → Fin n) × (Fin 3 → Bool) × Bool := Fintype.equivOfCardEq (by simp [mul_comm])
  -- The extent to which the clause `C` has the truth value `b` is a diagonal entry.
  let extent (b : Bool) (C : Constraint n) :=
    entryLinearMap ℝ ℝ (e.symm (C.var, C.sign, b)) (e.symm (C.var, C.sign, b))
  let feasible := {Y | (fun C => extent true C Y + extent false C Y) = 1 ∧ Y.PosSemidef}
  let point (x : Fin n → Bool) :=
    diagonal fun k => if (or3 fun i => x ((e k).1 i) == (e k).2.1 i) = (e k).2.2 then (1 : ℝ) else 0
  have mem (x) : point x ∈ feasible := by
    refine ⟨funext fun C => ?_, posSemidef_diagonal_iff.2 fun k => by split_ifs <;> simp⟩
    cases h : or3 fun i => x (C.var i) == C.sign i <;> simp [extent, point, h]
  have counts (I : Instance n) (x) :
      (I.map (extent true)).sum (point x) = I.countP fun C => or3 fun i => x (C.var i) == C.sign i := by
    induction I with
    | nil => simp
    | cons C I ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
      simp [extent, point, List.countP_cons, add_comm]
  have atMost (I : Instance n) (Y) (hY : Y ∈ feasible) : (I.map (extent true)).sum Y ≤ I.length := by
    induction I with
    | nil => simp
    | cons C I ih =>
      have total : extent true C Y + extent false C Y = 1 := congrFun hY.1 C
      have nonneg : 0 ≤ extent false C Y := hY.2.diag_nonneg
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, List.length_cons, Nat.cast_succ]
      linarith
  let R : Relaxation or3 n (16 * n ^ 3) :=
    { feasible, point
      objective I := ((I.length : ℝ)⁻¹ • (I.map (extent true)).sum).toAffineMap
      isSpectrahedron := ⟨levelSet (.pi fun C => extent true C + extent false C) 1, by simp only [mem_levelSet]; rfl⟩
      point_mem := mem
      objective_point I x := by rw [value, ← inv_mul_eq_div, ← counts]; rfl }
  refine ⟨R, fun I _ Y hY => (exists_seven_eighths I).imp fun x many => ?_⟩
  simp only [R, value, LinearMap.coe_toAffineMap, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div, ← mul_div_assoc]
  gcongr
  linarith [atMost I Y hY]

open Finset Cube in
/-- **The sum-of-squares hierarchy is a relaxation.** At level `k ≥ 2` its matrix has a row for each set of at most `k`
variables, and its values are those that the pseudo-expectations give the instance. -/
theorem exists_sumOfSquares_relaxation (P : Predicate) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ R : Relaxation P n #{S : Finset (Fin n) | #S ≤ k},
      ∀ I, R.objective I '' R.feasible = (· (value P I)) '' {pE | IsPseudoExpectation pE k} := by
  let e := ({S : Finset (Fin n) | #S ≤ k} : Finset _).equivFin.symm
  let χ (i) : (Fin n → Bool) → ℝ := chi (e i).1
  have low (i) : DegreeLE (χ i) k := (degreeLE_chi _).mono (mem_filter.1 (e i).2).2
  let moments : (((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] Matrix _ _ ℝ :=
    .pi fun i => .pi fun j => LinearMap.applyₗ (χ i * χ j)
  have form (pE) (c : _ → ℝ) : ∑ i, ∑ j, c i * moments pE i j * c j = pE ((∑ i, c i • χ i) ^ 2) := by
    simp only [sq, sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, mul_right_comm]
    rfl
  have psd (pE) : (moments pE).PosSemidef ↔ ∀ g, DegreeLE g k → 0 ≤ pE (g ^ 2) := by
    refine ⟨fun h g hg => ?_, fun h => posSemidef_iff_sum_nonneg.2 ⟨fun i j => congrArg pE (mul_comm ..), fun c => ?_⟩⟩
    · obtain ⟨c, hc⟩ := degreeLE_iff_exists_sum.1 hg
      have : g = ∑ i, c (e i) • χ i := funext fun x => by
        rw [hc, ← sum_coe_sort, ← e.sum_comp]
        simp [χ]
      rw [this, ← form]
      exact (posSemidef_iff_sum_nonneg.1 h).2 _
    · rw [form]
      exact h _ ((DegreeLE.sum (s := univ) fun i _ => (low i).const_mul (c i)).congr fun x => by simp)
  -- A character of degree at most `2k` is a product of two characters of degree at most `k`.
  have split (S : Finset (Fin n)) : ∃ i j, #S ≤ 2 * k → χ i * χ j = chi S := by
    obtain ⟨A, sub, card⟩ := S.exists_subset_card_eq (min_le_left #S k)
    by_cases small : #S ≤ 2 * k
    · refine ⟨e.symm ⟨S \ A, by simp [card_sdiff_of_subset sub]; omega⟩, e.symm ⟨A, by simp [card]⟩, fun _ => ?_⟩
      simp only [χ, e.apply_symm_apply]
      exact funext fun x => prod_sdiff sub
    · exact ⟨e.symm ⟨∅, by simp⟩, e.symm ⟨∅, by simp⟩, fun h => absurd h small⟩
  choose row col split using split
  let objective (I : Instance n) := ∑ S, coeff (value P I) S • entryLinearMap ℝ ℝ (row S) (col S)
  have reads (I pE) : objective I (moments pE) = pE (value P I) := by
    have expand : value P I = ∑ S, coeff (value P I) S • chi S := funext fun x => by simp [sum_coeff_mul_chi]
    conv_rhs => rw [expand, map_sum]
    refine (LinearMap.sum_apply ..).trans (sum_congr rfl fun S _ => ?_)
    by_cases small : #S ≤ 2 * k
    · rw [map_smul, ← split S small]
      rfl
    · simp [degreeLE_value P I S (by omega)]
  let normalized := levelSet (LinearMap.applyₗ (1 : (Fin n → Bool) → ℝ) : (_ →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) 1
  refine ⟨⟨_, fun x => moments (.proj x), fun I => (objective I).toAffineMap, ⟨normalized.map moments.toAffineMap, rfl⟩,
    fun x => ⟨⟨.proj x, mem_levelSet.2 rfl, rfl⟩, (psd _).2 fun g _ => sq_nonneg (g x)⟩, fun I x => reads I _⟩,
    fun I => subset_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨⟨pE, one, rfl⟩, h⟩, rfl⟩
    exact ⟨pE, ⟨mem_levelSet.1 one, (psd pE).1 h⟩, (reads I pE).symm⟩
  · rintro _ ⟨pE, h, rfl⟩
    exact ⟨_, ⟨⟨pE, mem_levelSet.2 h.map_one, rfl⟩, (psd pE).2 h.sq_nonneg⟩, reads I pE⟩

end MatchingSDP.Sanity
