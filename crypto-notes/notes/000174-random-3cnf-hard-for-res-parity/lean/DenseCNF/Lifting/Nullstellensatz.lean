import DenseCNF.Lifting.Majority
import Shared.ProofSystems.Algebraic
import Shared.ProofSystems.Tseitin.Basic
import Shared.Algebra.MvPolynomial.Multilinear
/-!
# Lifted Tseitin formulas are easy for Nullstellensatz (Corollary 11.6)

A function of few variables that vanishes wherever the clauses on those variables hold is a combination of these
clauses, of low degree. For a Tseitin formula, there is such a function at each vertex, and their sum is `1`.
-/
noncomputable section
namespace DenseCNF.Blocks
open ProofSystems Finset MvPolynomial

section
variable {V K : Type} [DecidableEq V] [Field K] {S a : Finset V}

/-- The polynomial that says that the true variables in `S` are exactly those of `a`. -/
def indicator (S a : Finset V) : MvPolynomial V K := ∏ v ∈ S, if v ∈ a then X v else 1 - X v

theorem isMultilinear_indicator : (indicator S a : MvPolynomial V K).IsMultilinear := by
  convert! isMultilinear_prod_affine (R := K) S (fun v => if v ∈ a then 1 else -1) fun v => if v ∈ a then 0 else 1
  exact prod_congr rfl fun v _ => by split_ifs <;> simp [neg_add_eq_sub]

theorem totalDegree_indicator_le : (indicator S a : MvPolynomial V K).totalDegree ≤ #S := by
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun v _ => ?_).trans (card_eq_sum_ones S).ge)
  split_ifs
  exacts [totalDegree_X_le v, totalDegree_sub_le (by simp) (totalDegree_X_le v)]

theorem eval_indicator (x : V → Bool) (h : a ⊆ S) :
    eval (cubePoint x) (indicator S a : MvPolynomial V K) = if {v ∈ S | x v} = a then 1 else 0 := by
  rw [indicator, map_prod]
  split_ifs with same
  · subst same
    exact prod_eq_one fun v hv => by cases hx : x v <;> simp [hv, hx, cubePoint]
  · obtain ⟨v, hv, differs⟩ : ∃ v ∈ S, ¬(v ∈ a ↔ x v) := by
      by_contra! agree
      exact same (by ext v; have := @h v; grind)
    exact prod_eq_zero hv (by cases hx : x v <;> simp_all [cubePoint])

/-- The indicator of an assignment is a multiple of any clause that the assignment falsifies. -/
theorem polynomial_dvd_indicator {A : Clause V} (within : ∀ l ∈ A, l.1 ∈ S) (fails : ¬A.Holds (· ∈ a)) :
    A.polynomial K ∣ indicator S a := by
  have sign (l) (hl : l ∈ A.toFinset) : l.2 = !decide (l.1 ∈ a) :=
    Bool.eq_not_of_ne fun true_literal => fails ⟨l, List.mem_toFinset.1 hl, true_literal.symm⟩
  have : A.polynomial K = indicator (A.toFinset.image Prod.fst) a := by
    rw [indicator, prod_image fun l hl l' hl' same => Prod.ext same (by rw [sign l hl, sign l' hl', same])]
    exact prod_congr rfl fun l hl => by simp [sign l hl]
  exact this ▸ prod_dvd_prod_of_subset _ _ _ (image_subset_iff.2 fun l hl => within l (List.mem_toFinset.1 hl))

/-- Suppose that `1` is a sum of functions `f u`, each of at most `d` variables `S u`, and each zero wherever the
clauses within `S u` hold. Then there is a Nullstellensatz refutation of degree `d`. -/
theorem refutableInDegree_of_local {ι : Type} [Fintype ι] {Φ : CNF V} {d : ℕ} (S : ι → Finset V)
    (f : ι → (V → Bool) → K) (small : ∀ u, #(S u) ≤ d) (depends : ∀ u, DependsOn (f u) (S u))
    (vanishes : ∀ u x, (∀ A ∈ Φ, (∀ l ∈ A, l.1 ∈ S u) → A.Holds x) → f u x = 0) (total : ∀ x, ∑ u, f u x = 1) :
    Nullstellensatz.RefutableInDegree (Φ.equations K) d := by
  classical
  -- Interpolate each function. A nonzero term belongs to an assignment that falsifies a clause.
  let term (p : Σ _ : ι, Finset V) : MvPolynomial V K := C (f p.1 (· ∈ p.2)) * indicator (S p.1) p.2
  let used := {p ∈ univ.sigma fun u => (S u).powerset | f p.1 (· ∈ p.2) ≠ 0}
  have identity : ∑ p ∈ used, term p = 1 := by
    refine (sum_filter_of_ne fun p _ => mt fun zero => ?_).trans ?_
    · simp only [term, zero, map_zero, zero_mul]
    refine IsMultilinear.ext (.sum fun _ _ => isMultilinear_indicator.C_mul _) (isMultilinear_C 1) fun x => ?_
    rw [map_one, map_sum, sum_sigma, ← total x]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl fun a ha => by rw [map_mul, eval_C, eval_indicator x (mem_powerset.1 ha)]]
    simpa using depends u (y := x) (by simp +contextual)
  have multiple (p) (hp : p ∈ used) : ∃ t : _ × _, Φ.equations K t.2 ∧ t.1 * t.2 = term p := by
    have falsified := mt (vanishes p.1 _) (mem_filter.1 hp).2
    simp only [not_forall] at falsified
    obtain ⟨A, hA, within, fails⟩ := falsified
    obtain ⟨q, hq⟩ := (polynomial_dvd_indicator (K := K) within fails).mul_left (C (f p.1 (· ∈ p.2)))
    exact ⟨(q, _), .clause hA, (mul_comm _ _).trans hq.symm⟩
  choose! t is_axiom product using multiple
  refine ⟨used.toList.map t, List.forall_mem_map.2 fun p hp => ⟨is_axiom p (mem_toList.1 hp), ?_⟩, ?_⟩
  · rw [product p (mem_toList.1 hp)]
    exact (totalDegree_C_mul_le _ _).trans (totalDegree_indicator_le.trans (small _))
  · rw [List.map_map, sum_map_toList, ← identity]
    exact sum_congr rfl product

end

/-- At the vertex `u`, the function is the charge plus the majorities of the edges there. -/
theorem refutableInDegree_tseitin {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}
    {charge : V → 𝔽₂} {d : ℕ} (degree : ∀ u, 5 * G.degree u ≤ d) (odd : ∑ u, charge u = 1) :
    Nullstellensatz.RefutableInDegree ((lift (Tseitin.formula G charge)).equations 𝔽₂) d := by
  refine refutableInDegree_of_local (fun u => G.cut {u} ×ˢ univ)
    (fun u x => charge u - ∑ e ∈ G.cut {u}, bit (majority fun i => x (e, i))) (fun u => ?_) (fun u x y same => ?_)
    (fun u x holds => ?_) fun x => ?_
  · simpa [mul_comm] using (Nat.mul_le_mul_left 5 (Tseitin.card_cut_singleton_le u)).trans (degree u)
  · exact congrArg _ (sum_congr rfl fun e he => by simp only [fun i => same (e, i) (by simpa using he)])
  · have at_vertex : Tseitin.HoldsAt G charge u fun e => majority fun i => x (e, i) :=
      Tseitin.holds_clausesAt.1 fun A hA => (holds_liftClause A x).1 fun D hD =>
        holds D (List.mem_flatMap.2 ⟨A, Tseitin.mem_formula.2 ⟨u, hA⟩, hD⟩) fun l hl => by
          simpa [Tseitin.map_fst_of_mem_clausesAt hA] using (liftClause_within A D hD).2 l hl
    rw [← at_vertex]; simp [bit]
  · rw [sum_sub_distrib, Tseitin.sum_sum_cut, odd, sub_zero]

end DenseCNF.Blocks
