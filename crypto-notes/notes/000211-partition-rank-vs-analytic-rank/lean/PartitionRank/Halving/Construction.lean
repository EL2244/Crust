import PartitionRank.Halving.Family
import PartitionRank.Halving.Degrees
import PartitionRank.Solutions.BoundedDegree

/-!
# Setting the arguments in motion, one at a time (Section 6.1)

Draw a uniform zero `u`. From the last argument to the first, draw `f_i` uniformly from the polynomial solutions of
`F(u_{<i}, f_i, f_{>i}) = 0` that have degree less than `B_i`. Then evaluate at `α + e` for a uniform `α`.
-/

noncomputable section

namespace PartitionRank

open Function Matrix Fintype MvPolynomial Module

variable {K : Type} [Field K] {d : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (F : Tensor K d σ)

/-- The entries of `L_i` have degree at most `∑_{j>i} B_j`. -/
theorem Tensor.degreeOf_system_le {f : Fin d → σ → MvPolynomial (Fin d) K} {B : Fin d → ℕ}
    (degree : ∀ j a t, (f j a).degreeOf t ≤ B j) (i : Fin d) (u : Fin d → σ → K) (w a : σ) (t : Fin d) :
    (F.system i u f w a).degreeOf t ≤ ∑ j, if i < j then B j else 0 := by
  refine degreeOf_finsetSum_le fun b _ =>
    (degreeOf_smul_le _ _ _).trans <| (degreeOf_prod_le _ _ _).trans <| Finset.sum_le_sum fun j _ => ?_
  obtain h | rfl | h := lt_trichotomy j i
  · simp [h.ne, splice, h, MvPolynomial.algebraMap_eq]
  · by_cases h : b j = a <;> simp [h]
  · simpa [h.ne', splice, h, h.not_gt] using degree j (b j) t

variable [Fintype K] [NeZero d]

instance : Nonempty {u // F u = 0} := ⟨0, F.map_zero⟩

/-- `ν` is the joint law of `u` and the polynomials `f`. -/
structure IsSweep (ν : Law ((Fin d → σ → K) × (Fin d → σ → MvPolynomial (Fin d) K))) : Prop where
  start : ν.map Prod.fst = law (Subtype.val : {u // F u = 0} → _)
  step (i : Fin d) : HasCondLaw ν (·.2 i) (fun ω => (ω.1, tailFrom (i + 1) ω.2)) fun y =>
    law (Subtype.val : solutions (F.system i y.1 y.2) (degreeBound d i) → _)

theorem exists_isSweep : ∃ ν, IsSweep F ν := (exists_sequential _ _).imp fun _ h => ⟨h.1, h.2⟩

/-- The law of `(u, f(α + e))`, for an independent uniform `α`. -/
def atRandomPoint (ν : Law ((Fin d → σ → K) × (Fin d → σ → MvPolynomial (Fin d) K))) : Law (Sample K d σ) :=
  (ν.prod (unif (Fin d → K))).map fun ω => ⟨ω.1.1, fun j a => jetAt ω.2 (ω.1.2 j a)⟩

namespace IsSweep

variable {F} {ν : Law ((Fin d → σ → K) × (Fin d → σ → MvPolynomial (Fin d) K))}

omit [Fintype K] [NeZero d] in
private theorem system_tailFrom (i : Fin d) (u) (f : Fin d → σ → MvPolynomial (Fin d) K) :
    F.system i u (tailFrom (i + 1) f) = F.system i u f :=
  F.system_congr (fun _ _ => rfl) fun _ hj => ite_eq_left hj

theorem mem_solutions (h : IsSweep F ν) {ω} (hω : ω ∈ ν.support) (i : Fin d) :
    ω.2 i ∈ solutions (F.system i ω.1 ω.2) (degreeBound d i) := by
  obtain ⟨v, hv⟩ := mem_support_law.1 ((h.step i).mem_support hω)
  rw [← hv, ← system_tailFrom]
  exact v.2

/-- (6.2), identically in the parameters. -/
theorem stages (h : IsSweep F ν) {ω} (hω : ω ∈ ν.support) {i : ℕ} (hi : i ≤ d) : F.eval (splice i ω.1 ω.2) = 0 := by
  obtain hi | rfl := hi.lt_or_eq
  · exact (F.system_mulVec_new ⟨i, hi⟩ _ _).symm.trans (h.mem_solutions hω ⟨i, hi⟩).2
  · obtain ⟨u, hu⟩ := mem_support_law.1 (h.start ▸ Law.mem_support_map.2 ⟨ω, hω, rfl⟩)
    refine _root_.funext fun w => ?_
    unfold splice
    simpa [← hu, F.eval_eq_apply, u.2] using (F.map_eval (Algebra.ofId K (MvPolynomial (Fin i) K)) u.1 w).symm

/-- Given `u`, `α` and the later arguments, the new argument is uniform in `N_i`, so its value is uniform in the space
of values. Conditioning on less can only raise its entropy. -/
theorem ex_finrank_le_condEntropy {A : Type} [CommRing A] [Algebra K A] [Finite A] (h : IsSweep F ν)
    (ψ : Jet (Fin d) K →ₐ[K] A) (i : Fin d) :
    (ν.ex fun ω => (unif _).ex fun α =>
        finrank K (values (ψ.comp (jetAt α)) (solutions (F.system i ω.1 ω.2) (degreeBound d i)))) ≤
      condEntropy K (atRandomPoint ν) (fun ω a => ψ (ω.jet i a)) fun ω => (ω.u, tailFrom (i + 1) ω.jet) := by
  have step := (h.step i).prod (unif (Fin d → K))
  have uniform := step.condEntropy_eq (K := K) fun y => (ψ.comp (jetAt y.2)).toLinearMap.compLeft σ
  rw [atRandomPoint, condEntropy_map]
  refine le_of_eq_of_le (Eq.trans ?_ uniform.symm) (condEntropy_le_of_determines K _ _ _ _ ?_)
  · rw [Law.ex_prod]
    exact Law.ex_congr ν fun ω => by rw [← system_tailFrom i ω.1 ω.2]
  · simp +contextual only [Prod.mk.injEq, tailFrom_eq_iff, implies_true, and_self]

/-- At a random point, the polynomials have all the properties that were promised. -/
theorem isFamily (h : IsSweep F ν) (large : 4 ^ (d + 1) ^ 2 ≤ card K) : IsFamily F (tolerance d) (atRandomPoint ν) := by
  have rank (i) : F.stepRank (atRandomPoint ν) i = ν.ex fun ω => meanRank (F.system i ω.1 ω.2) := by
    simp only [meanRank, Tensor.system_map, ← const_jetAt]
    rfl
  -- Lemma 5.2 applies to every value of `L_i`.
  have fill (i : Fin d) (ω) (hω : ω ∈ ν.support) :=
    solutions_nearly_fill (tolerance_le_one (d := d)) (degreeBound_pos (d := d) i) (dvd_mul_right 2 _)
      ((degreeBound_le i).trans large)
      (F.degreeOf_system_le (fun j a t => ((mem_degreeLT (degreeBound_pos j)).1 (h.mem_solutions hω j).1 a t).le) i ω.1)
      (by rw [card_fin]; exact sum_degreeBound_le i)
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
  · have zeros : (0 : ℝ) < Nat.card {u // F u = 0} := mod_cast Nat.card_pos
    have all : (0 : ℝ) < Nat.card (Fin d → σ → K) := mod_cast Nat.card_pos
    have marginal : (atRandomPoint ν).map (·.u) = ν.map Prod.fst :=
      Law.ext' fun φ => by simp [atRandomPoint, Law.ex_prod]
    rw [entropy, marginal, h.start, Map.arank, pr_unif', Real.logb_div zeros.ne' all.ne', logb_card K (Fin d → σ → K)]
    exact (entropy_unif K Subtype.val_injective).trans (by simp [finrank_pi_fintype])
  · intro _ hω i hi
    obtain ⟨⟨ω, α⟩, mem, rfl⟩ := Law.mem_support_map.1 hω
    refine _root_.funext fun w => ?_
    rw [← map_splice, ← F.map_eval, h.stages (Law.mem_support_prod.1 mem).1 hi]
    exact map_zero _
  · have lower := ν.ex_mono_support fun ω hω => (fill i ω hω).1
    have value (α : Fin d → K) : Jet.const.comp (jetAt α) = aeval α := AlgHom.ext (const_jetAt α)
    simp only [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← rank] at lower
    refine lower.trans (le_trans (le_of_eq ?_) (h.ex_finrank_le_condEntropy Jet.const i))
    exact Law.ex_congr _ fun ω => Law.ex_congr _ fun α => by rw [value]
  · have lower := ν.ex_mono_support fun ω hω => (fill i ω hω).2
    simp only [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← rank] at lower
    rw [card_fin] at lower
    exact lower.trans (h.ex_finrank_le_condEntropy (AlgHom.id K _) i)

end IsSweep

/-- Over a field with `4^(k²)` elements, every multilinear map has a random family of zeros. -/
theorem exists_isFamily (large : 4 ^ (d + 1) ^ 2 ≤ card K) : ∃ μ, IsFamily F (tolerance d) μ :=
  (exists_isSweep F).elim fun _ h => ⟨_, h.isFamily large⟩

end PartitionRank
