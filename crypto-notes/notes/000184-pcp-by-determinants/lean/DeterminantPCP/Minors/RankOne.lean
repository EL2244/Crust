import DeterminantPCP.Minors.Space
import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# All the directions of rank one

If we may use all the directions of rank one, no curve is needed to make them evade (Section 2.2). But the spaces that they
span are too large for the PCP, and so the rest of the proof does not use this file.
-/

noncomputable section

namespace DeterminantPCP

open Matrix

/-- The value `β (u vᵀ)` is linear in each of `u` and `v`. -/
theorem rankOneEvades : RankOneEvades := by
  intro F _ _ s β hβ b
  let form : (Fin s → F) →ₗ[F] (Fin s → F) →ₗ[F] F := (vecMulVecBilin F F).compr₂ β
  obtain ⟨v, hv⟩ : ∃ v, form.flip v ≠ 0 := not_forall.1 fun zero => hβ <| LinearMap.ext fun M => by
    have rows : M = ∑ i, vecMulVec (Pi.single i 1) fun j => M i j := by
      ext i j
      simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
    rw [rows, map_sum]
    exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (zero _) _
  have first : (unif _).pr (fun u => form u v = 0) ≤ 1 / Fintype.card F := evading_unif _ hv 0
  rw [pr_law, pr_unif_prod]
  refine (Law.ex_le_add_pr _ (bad := fun u => form u v = 0) (c := 1 / Fintype.card F) (by simp) (fun _ => Law.pr_le_one _ _)
    fun u hu => evading_unif (form u) (fun zero => hu (LinearMap.congr_fun zero v)) b).trans ?_
  linear_combination first

/-- The matrices `u uᵀ` span the symmetric matrices, also in characteristic 2. -/
theorem mem_span_vecMulVec_self {F : Type} [Field F] {s : ℕ} (M : Matrix (Fin s) (Fin s) F) :
    M ∈ Submodule.span F (Set.range fun u : Fin s → F => vecMulVec u u) ↔ M.IsSymm := by
  refine ⟨Submodule.span_induction (p := fun M _ => Matrix.IsSymm M)
    (Set.forall_mem_range.2 fun u => transpose_vecMulVec u u) isSymm_zero (fun _ _ _ _ => .add) fun c _ _ h => h.smul c,
    fun symmetric => ?_⟩
  set V := Submodule.span F (Set.range fun u : Fin s → F => vecMulVec u u)
  have square (u : Fin s → F) : vecMulVec u u ∈ V := Submodule.subset_span ⟨u, rfl⟩
  have polar (u v : Fin s → F) : vecMulVec u v + vecMulVec v u ∈ V := by
    convert sub_mem (sub_mem (square (u + v)) (square u)) (square v) using 1
    simp only [add_vecMulVec, vecMulVec_add]
    abel
  let above (i j : Fin s) : F := if i < j then M i j else 0
  convert V.sum_mem (t := Finset.univ) fun i _ =>
    add_mem (V.smul_mem (M i i) (square (Pi.single i 1))) (polar (Pi.single i 1) (above i)) using 1
  ext i j
  suffices M i j = (if i = j then M j j else 0) + (above i j + above j i) by
    simpa [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Finset.sum_add_distrib]
  grind [symmetric.apply i j]

/-- A linear equation in the entries of `u uᵀ` is a quadratic equation in `u`, so the Schwartz–Zippel lemma applies. -/
theorem symmetricRankOneEvades : SymmetricRankOneEvades := by
  intro F _ _ s
  classical
  refine ⟨.span F (Set.range fun u => vecMulVec u u), fun u => ⟨vecMulVec u u, Submodule.subset_span ⟨u, rfl⟩⟩,
    mem_span_vecMulVec_self, fun _ => rfl, fun β hβ b => ?_⟩
  obtain ⟨Q, same, u, nonzero⟩ := exists_quadraticForm_of_ne_zero (fun u : Fin s → F => u) hβ
  obtain ⟨Λ, hΛ⟩ := (exists_quadraticForm_iff Q).1 ⟨Q, rfl⟩
  have degree : HasDegreeLE Q 2 := HasDegreeLEIn.congr
    (.sum fun i _ => .sum fun i' _ => ((HasDegreeLEIn.coord i).mul (.coord i')).const_mul (Λ i i')) fun v => (hΛ v).symm
  have few := degree.card_eq_mul_card_le (HasDegreeLEIn.const b) fun constant =>
    nonzero (by rw [← Q.map_zero, constant])
  simp only [pr_law, same]
  rw [pr_unif, div_le_div_iff₀ (by positivity) (by positivity), Fintype.card_fun]
  exact_mod_cast few

end DeterminantPCP
