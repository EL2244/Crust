import Lueck.Matrix

/-!
# The grid itself

Its solutions are the restrictions of the polynomials of degree at most `d` in each of `x` and `y`.
-/

noncomputable section

open Module

namespace Lueck.Setting

theorem nullity_top (S : Setting) : nullity S.M ⊤ = (S.d + 1) ^ 2 := by
  have := QuotientGroup.subsingleton_quotient_top (G := S.H)
  have injective : Function.Injective (ofCoeffs (F := S.F) (d := S.d)) :=
    (injective_iff_map_eq_zero _).2 fun c h => eq_zero_of_ofCoeffs d_lt_card fun t _ => congrFun h t
  -- The restrictions of `∑ c i j xⁱ yʲ` to the rows and to the columns.
  let lines (c : Fin (S.d + 1) → Fin (S.d + 1) → S.F) : S.Unknown → S.H ⧸ (⊤ : Subgroup S.H) → S.F
    | (.inl b, i), _ => ofCoeffs (c i) b
    | (.inr a, j), _ => ofCoeffs (c · j) a
  let restrict : (Fin (S.d + 1) → Fin (S.d + 1) → S.F) →ₗ[S.F] kernel S.M ⊤ :=
    { toFun c := ⟨lines c, mem_kernel_M.2 fun a b g => by
        simp only [lines, ofCoeffs_apply, Finset.mul_sum, mul_left_comm (a ^ _)]
        exact Finset.sum_comm⟩
      map_add' _ _ := by ext ⟨_ | _, _⟩ <;> exact congrFun (ofCoeffs.map_add _ _) _
      map_smul' _ _ := by ext ⟨_ | _, _⟩ <;> exact congrFun (ofCoeffs.map_smul _ _) _ }
  suffices h : Function.Bijective restrict by
    simp [nullity, ← (LinearEquiv.ofBijective restrict h).finrank_eq, finrank_pi_fintype, sq]
  refine ⟨fun c c' e => funext₂ fun i j => ?_, fun Z => ?_⟩
  · exact congrFun (injective (funext fun a => congrFun₂ (congrArg Subtype.val e) (.inr a, j) 1)) i
  obtain ⟨interpolate, inverse⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 injective)
  let c (i : Fin (S.d + 1)) := interpolate fun b => Z.1 (.inl b, i) 1
  have columns (a : S.F) (g) : (fun j => lines c (.inr a, j) g) = fun j => Z.1 (.inr a, j) g := by
    have values : line Z.1 (.inr a) g =
        ∑ i : Fin (S.d + 1), a ^ i.val • fun b => Z.1 (.inl b, i) 1 := funext fun b => by
      rw [mem_kernel_M.1 Z.2, Subsingleton.elim (g * _) 1, Finset.sum_apply]; rfl
    refine .trans ?_ ((congrArg interpolate values).symm.trans (LinearMap.congr_fun inverse _))
    ext j
    simp [lines, ofCoeffs_apply, c]
  have rows (b : S.F) (g) : (fun i => lines c (.inl b, i) g) =
      fun i => Z.1 (.inl b, i) g := injective <| funext fun a => by
    rw [Subsingleton.elim g (1 * S.γ a b)]
    exact (mem_kernel_M.1 (restrict c).2 a b 1).symm.trans
      ((congrArg (ofCoeffs · b) (columns a 1)).trans (mem_kernel_M.1 Z.2 a b 1))
  refine ⟨c, ?_⟩
  ext ⟨b | a, k⟩ g
  exacts [congrFun (rows b g) k, congrFun (columns a g) k]

end Lueck.Setting
