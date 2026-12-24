import AnyHardCode.LargeField.Averaging.Step
import AnyHardCode.LargeField.MarksTime

/-! # The staircase of a code

The first line says that no projector is preserved by the symmetries of the code. Each averaging step adds one mark, and
says the same of the symmetries that keep the marks. With all the marks in place only the identity is left, and the line
says that there is no projector at all. This refutes the first line. -/

set_option synthInstance.maxSize 1024

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset Gate Marked

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Coded F] {n : ℕ}

/-- The projectors onto `x`, as the solutions of linear equations. These say that `P` comes from a matrix, that its rows are
codewords, and that it fixes the codewords. -/
@[efficient] def projectors (x : Code F n) : Gate F (Pair F n) :=
  ofEquations (fun _ P (γ : Pair F n) => γ.2.2 * P γ - γ.1.2 * P ((γ.1.1, 1), (γ.2.1, 1))) (fun _ _ _ _ _ _ => by ring) ⊓
  ofEquations (fun _ P (k : Fin n × Fin n) => ∑ j, P ((k.1, 1), (j, 1)) * x.rows j k.2 - P ((k.1, 1), (k.2, 1)))
    (fun _ _ _ _ _ _ => by simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]; ring) ⊓
  ofEquations (fun t P (k : Fin n × Fin n) => ∑ j, P ((j, 1), (k.2, 1)) * x.rows k.1 j - t * x.rows k.1 k.2)
    fun _ _ _ _ _ _ => by simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]; ring

theorem shares_projectors {x : Code F n} {t : F} {P : Pair F n → F} : (projectors x).Shares t P ↔ IsProjector x t P := by
  simp only [projectors, shares_inf, shares_ofEquations, sub_eq_zero]
  refine ⟨fun ⟨⟨scalars, rows⟩, fixes⟩ =>
      ⟨scalars, fun i => x.mem_iff_project.2 (funext fun k => rows (i, k)), fun v mem k => ?_⟩,
    fun h => ⟨⟨h.scalars, fun k => congrFun (Submodule.project_of_mem (h.rows k.1)) k.2⟩,
      fun k => (sum_congr rfl fun _ _ => mul_comm ..).trans (h.fixes _ (x.rows_mem k.1) k.2)⟩⟩
  rw [← Submodule.project_of_mem mem]
  simp only [Submodule.project_apply, sum_mul, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
  rw [mul_left_comm, ← fixes (i, k), mul_sum]
  exact sum_congr rfl fun _ _ => by rw [entry]; ring

/-- Anybody can compute the projectors of a masked copy, and the mask takes the projectors of `x` to them. -/
theorem projectors_covariant : IsCovariant (Mask F n) fun y : Marked F n => projectors y.code :=
  fun _ _ _ _ => shares_projectors.trans (isProjector_smul_iff.trans shares_projectors.symm)

/-- The line with `j` numbers and `k` points. -/
@[efficient] def stair (x : Code F n) (j k : ℕ) : Line F := noneFits (⊤ : Masking (Mask F n)) (projectors x) (stage x j k)

/-- Averaging over the places to which column `r` can go. -/
@[efficient] def fixColumn (large : n < ringChar F) (x : Code F n) (r : Fin n) : stair x r 0 ⊢ stair x (r + 1) 0 :=
  (averagingStep (⊤ : Masking (Mask F n)) (fun y : Marked F n => projectors y.code) projectors_covariant (stage x r 0)
    (fun y i => withNumber r y i) (fun g i => g.perm i)
    ⟨fun g => g.perm.injective, fun g => smul_withNumber g _ r, by rwa [Fintype.card_fin]⟩ (fun _ => rfl) r).cast rfl
    (congrArg (noneFits _ _) (withNumber_stage x r))

/-- Averaging over the scalars by which column `r` can be multiplied. -/
@[efficient] def fixScalar (prime : Fintype.card Fˣ < ringChar F) (x : Code F n) (r : Fin n) :
    stair x n r ⊢ stair x n (r + 1) :=
  (averagingStep (⊤ : Masking (Mask F n)) (fun y : Marked F n => projectors y.code) projectors_covariant (stage x n r)
    (fun y c => withPoint r y c) (fun g c => g.scale r * c)
    ⟨fun _ => mul_right_injective _, fun g => smul_withPoint g x r r, prime⟩ (fun _ => rfl) 1).cast rfl
    (congrArg (noneFits _ _) (withPoint_stage x r))

/-- At the bottom anybody can tell which pair is marked, and so can add up the shares. -/
@[efficient] def readLast (x : Code F n) : stair x n n ⊢ .clear F :=
  escape (chains (projectors x)) (fun e => literal F (⊤ : Masking (Mask F n)) (stage x n n, e.1) (stage x n n, e.2))
    (univ.filter fun e => e.1 ≠ e.2) (fun e => readLiteral F _ _ _
      (fun y => y.1.origin y.2.1 = (stage x n n).origin e.1.1.1 ∧ y.1.origin y.2.2 = (stage x n n).origin e.1.1.2)
      (fun _ _ => ⟨origin_smul .., origin_smul ..⟩) fun g _ same => (mem_filter.1 e.2).2 <| Prod.ext
        (origin_injective x (same.1.symm.trans (origin_smul g ..)))
        (origin_injective x (same.2.symm.trans (origin_smul g ..)))) ≫
  either (absent _ _ _ fun s c h => by
    obtain ⟨chain, zero⟩ := shares_without.1 h
    rw [← mul_one s, ← shares_chains.1 chain _ _ (shares_projectors.2 (isProjector_projector x))]
    refine sum_eq_zero fun e _ => ?_
    by_cases loop : e.1 = e.2
    · rw [loop, sub_self, mul_zero]
    · rw [zero e (mem_filter.2 ⟨mem_univ e, loop⟩), zero_mul]) (.refl _)

/-- **The staircase**: a refutation of the first line, for every code over a field in which one can take the averages. -/
@[efficient] def staircase (large : n < ringChar F) (prime : Fintype.card Fˣ < ringChar F) (x : Code F n) :
    stair x 0 0 ⊢ .clear F :=
  .iterate (fun j => stair x j 0) n (fun r => fixColumn large x r) ≫
  .iterate (fun k => stair x n k) n (fun r => fixScalar prime x r) ≫ readLast x

end AnyHardCode.LargeField
