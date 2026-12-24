import PolyMultipliers.SumcheckComposition
import RowLevels.FoldedStepDefinitions
/-! The next-table test. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep.FoldedRowProofs
open PolyMultLevels
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
  [Module F Rd] {ν μ : ℕ} {Dom : Finset B} {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin 3) B F)
  (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : End F Rd ν} {n t N As : ℕ}
  {Rn : Type} [AddCommGroup Rn] [Module F Rn]

theorem stepFixedWord (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, #S < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) (T : (Fin n → Bool) → B[X])
    (hT : (∑ b, x.cell b (T b)).degree < N) :
    (x.test θ τ Xs V pts (εq + (t + 7 : ℕ) / Fintype.card F)).RBR fun e =>
      e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B F), ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
      o.Valid σ θ τ Xs V p N As (∑ b, x.cell b (T b)) ∧
        x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v := by
  set G := ∑ b, x.cell b (T b) with hG
  set ψ := psi σ θ τ Xs o.ζ o.Z
  by_cases hv : o.Valid σ θ τ Xs V p N As G ∧ x.val (G.map (algebraMap B F)) = x.v
  · exact Proto.rbr_of_forall (fun _ _ => hv) _
  let d0 := o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) - o.out.2.2
  let d1 := x.val (G.map (algebraMap B F)) - x.v
  let d2 := fun j => aeval (o.χ j) G - ∑ a, aeval (o.χ j) (ψ a) * o.π a j
  let d3 := fun y : Dom => algebraMap B F (ev G y - ∑ a, ev (ψ a) y * θ.repr (V y) a)
  let d4 := ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) - o.h.eval o.ζ
  let P : Q → F[X] := fun q => C d0 + monomial 1 d1 + ∑ j : Fin 5, monomial (2 + j : ℕ) (d2 j) +
    ∑ s : Fin t, monomial (7 + s : ℕ) (d3 (pts q s)) + monomial (7 + t) d4
  have dP : ∀ q, (P q).natDegree ≤ t + 7 := fun q => by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (by simp) ?_) (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_))
      (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)) ?_ <;> exact (natDegree_monomial_le _).trans (by omega)
  refine ⟨fun a => (P a.1).eval a.2 = 0, (Pr_prod_le (E := fun a : Q × F => (P a.1).eval a.2 = 0)
    (Bad := fun q => P q = 0) (q := (t + 7 : ℕ) / Fintype.card F) zero_le_one (by positivity)
    (fun _ _ => Pr_le_one _) fun q hq => Pr_zero hq (dP q)).trans ?_, fun a ha => (cube_sound _ _ _
      (fun b => ((T b).map (algebraMap B F), x.rp b)) fun e => ha ?_).mono fun e he h => (he ?_).elim⟩
  · rw [mul_one]
    push_cast
    refine add_le_add ?_ le_rfl
    have co : ∀ q, P q = 0 → ∀ m : ℕ, (if m = 0 then d0 else 0) + (if 1 = m then d1 else 0) +
        ∑ j : Fin 5, (if 2 + j = m then d2 j else 0) + ∑ s : Fin t, (if 7 + s = m then d3 (pts q s) else 0) +
        (if 7 + t = m then d4 else 0) = 0 := fun q hq m => by
      simpa only [P, coeff_add, finsetSum_coeff, coeff_monomial, coeff_C, coeff_zero] using congrArg (coeff · m) hq
    by_cases hA : As ≤ #(passing univ (fun a x => θ.repr (V x) a) ψ G)
    · refine (Pr_false fun q hq => hv ⟨⟨⟨hT, fun j => sub_eq_zero.1 ?_, hA⟩, sub_eq_zero.1 ?_, sub_eq_zero.1 ?_⟩,
        sub_eq_zero.1 ?_⟩).trans_le εq.2
      · have := co q hq (2 + j)
        rwa [if_neg (by omega), if_neg (by omega), sum_eq_single j (fun _ _ h => if_neg (by omega)) (by simp),
          if_pos rfl, sum_eq_zero fun _ _ => if_neg (by omega), if_neg (by omega), add_zero, add_zero, add_zero,
          zero_add] at this
      · have := co q hq (7 + t)
        rwa [if_neg (by omega), if_neg (by omega), sum_eq_zero fun _ _ => if_neg (by omega),
          sum_eq_zero fun _ _ => if_neg (by omega), if_pos rfl, add_zero, add_zero, add_zero, zero_add] at this
      · have := co q hq 0
        rwa [if_pos rfl, if_neg (by omega), sum_eq_zero fun _ _ => if_neg (by omega),
          sum_eq_zero fun _ _ => if_neg (by omega), if_neg (by omega), add_zero, add_zero, add_zero, add_zero] at this
      · have := co q hq 1
        rwa [if_neg (by omega), if_pos rfl, sum_eq_zero fun _ _ => if_neg (by omega),
          sum_eq_zero fun _ _ => if_neg (by omega), if_neg (by omega), add_zero, add_zero, add_zero, zero_add] at this
    · refine (Pr_mono fun q hq s => ?_).trans (cov _ (not_le.1 hA))
      rw [passing, mem_filter]
      refine ⟨mem_univ _, sub_eq_zero.1 ((map_eq_zero (algebraMap B F)).1 ?_)⟩
      have := co q hq (7 + s)
      rwa [if_neg (by omega), if_neg (by omega), sum_eq_zero fun _ _ => if_neg (by omega),
        sum_eq_single s (fun _ _ h => if_neg (by omega)) (by simp), if_pos rfl, if_neg (by omega), add_zero,
        add_zero, add_zero, zero_add] at this
  · simp only [LinearMap.coprod_apply, LinearMap.comp_apply, x.cell_map, sum_add_distrib, ← map_sum,
      ← Polynomial.map_sum, ← hG, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, x.ride] at e
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, leval_apply,
      eval_map_algebraMap, x.Φ_map, aeval_algebraMap_apply_eq_algebraMap_eval] at e
    simp only [P, d0, d1, d2, d3, d4, eval_add, eval_finsetSum, eval_monomial, eval_C, map_sub (algebraMap B F),
      mul_comm _ (a.2 ^ _), mul_sub, sum_sub_distrib, pow_one, show ∀ y : Dom, ev G y = G.eval y.1 from fun _ => rfl]
    linear_combination e
  · rw [← h]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
end FoldedRowStep.FoldedRowProofs
