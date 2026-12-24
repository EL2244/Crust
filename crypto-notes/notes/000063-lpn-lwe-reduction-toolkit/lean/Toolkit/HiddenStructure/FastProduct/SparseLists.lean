import Toolkit.Background
import Toolkit.Statements.HiddenStructure
/-!
# Sparse vectors as lists

The key stores a sparse vector as a list of positions and values. A uniform list stands for a uniform vector of that
weight, because permuting the positions and scaling the values carries any such vector to any other.
-/
namespace Toolkit.FastProduct
noncomputable section
open Classical Law
variable {F : Type} [Field F] {N t : ℕ}

/-- The vector that a list stands for. -/
def expand (l : Fin t → Fin N × F) (i : Fin N) : F := ∑ a, if (l a).1 = i then (l a).2 else 0

/-- The positions are distinct and the values are not zero. -/
def Proper (l : Fin t → Fin N × F) : Prop := Function.Injective (fun a => (l a).1) ∧ ∀ a, (l a).2 ≠ 0

theorem Proper.hammingNorm_expand {l : Fin t → Fin N × F} (proper : Proper l) : hammingNorm (expand l) = t := by
  have support (i : Fin N) : expand l i ≠ 0 ↔ ∃ a, (l a).1 = i := by
    refine ⟨fun nonzero => by_contra fun none => nonzero (Finset.sum_eq_zero fun a _ => ite_eq_right fun e => none ⟨a, e⟩), ?_⟩
    rintro ⟨a, rfl⟩
    rw [expand, Finset.sum_eq_single a (fun b _ other => ite_eq_right fun e => other (proper.1 e)) (by simp), ite_eq_left rfl]
    exact proper.2 a
  calc hammingNorm (expand l) = (Finset.univ.image fun a => (l a).1).card := congrArg Finset.card (by ext i; simp [support])
    _ = t := by simp [Finset.card_image_of_injective _ proper.1]

/-- A uniform list stands for a uniform vector of weight `t`. -/
theorem expand_sparseList [Finite F] [NeZero N] (fits : t ≤ N) :
    (sparseList F N t).map expand = exactWeight F (Fin N) t := by
  have example_list : Proper fun a : Fin t => (Fin.castLE fits a, (1 : F)) :=
    ⟨Fin.castLE_injective fits, fun _ => one_ne_zero⟩
  refine map_eq_uniform_cond (κ := (unif _).cond Proper) (E := fun e : Fin N → F => hammingNorm e = t)
    (fun l drawn => ((mem_support_unif_cond _ example_list).1 drawn).hammingNorm_expand) fun x y hx hy => ?_
  -- `y` is `x` permuted by `π` and scaled entry by entry.
  obtain ⟨π, zeros⟩ := exists_perm_of_hammingNorm_eq (hy.trans hx.symm)
  have scaling (i) : ∃ s : F, s ≠ 0 ∧ s * x (π i) = y i := by
    by_cases zero : y i = 0
    · exact ⟨1, one_ne_zero, by rw [zero, (zeros i).2 zero, mul_zero]⟩
    · exact ⟨_, div_ne_zero zero (mt (zeros i).1 zero), div_mul_cancel₀ _ (mt (zeros i).1 zero)⟩
  choose s nonzero scales using scaling
  -- The same change is a symmetry of the lists.
  let move (l : Fin t → Fin N × F) (a : Fin t) := (π.symm (l a).1, s (π.symm (l a).1) * (l a).2)
  have bijective : Function.Bijective move := Finite.injective_iff_bijective.1 fun l l' same => funext fun a => by
    obtain ⟨position, value⟩ := Prod.ext_iff.1 (congrFun same a)
    exact Prod.ext (π.symm.injective position)
      (mul_left_cancel₀ (nonzero _) (value.trans (congrArg (s · * _) position.symm)))
  have proper (l) : Proper (move l) ↔ Proper l :=
    and_congr (π.symm.injective.of_comp_iff fun a => (l a).1) (by simp [move, nonzero])
  refine ⟨move, map_uniform_cond bijective proper, fun l stands => funext fun i => ?_⟩
  rw [← scales, ← stands, expand, expand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by by_cases here : (l a).1 = π i <;> simp [move, here, Equiv.symm_apply_eq]

end
end Toolkit.FastProduct
