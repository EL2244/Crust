import Superlinear.Networks.Subgroup
import Superlinear.Networks.Loops
import Shared.Probability.RandomLinear

/-! # A coloring that is the same at all sites (Step 1 of Proposition 11.2)

We want to color the nodes so that almost all wires join two different colors. But a wire may join two translates of
one node, and then no invariant coloring separates its ends. So we pass to a random subgroup, in which most differences
of offsets do not lie, and give the copies of each node different colors.

Whether a wire is monochromatic then comes down to one linear equation in the random choices, and this equation is not
trivial unless the wire is a loop. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-- The wires whose two ends have the same color. -/
def Network.monochromatic {G Δ C : Type} [DecidableEq C] (N : Network G Δ) (color : N.Node → C) : Finset N.Wire :=
  {e | color (N.node (e, true)) = color (N.node (e, false))}

namespace Coloring
open Fintype (linearCombination)
variable {E J : Type} [Fintype E] [Fintype J] [DecidableEq J] {k a : ℕ}

/-! ## Random linear maps

The map with the columns `θ` is `linearCombination F2 θ`. -/

/-- A linear equation other than `0 = 0` holds for at most one map in `2 ^ a`. -/
theorem few_solutions {x : J → F2} {value : Word a} (nontrivial : x = 0 → value ≠ 0) :
    2 ^ a * #{θ : J → Word a | linearCombination F2 θ x = value} ≤ Fintype.card (J → Word a) := by
  by_cases zero : x = 0
  · simp [zero, (nontrivial zero).symm]
  have uniform : (unif (J → Word a)).pr (linearCombination F2 · x = value) = (unif (Word a)).pr (· = value) :=
    congrArg (·.pr (· = value)) (law_sum_smul (V := Word a) zero)
  rw [pr_unif_eq, pr_unif, card_word, div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm] at uniform
  exact_mod_cast uniform.le

/-- So some map satisfies at most one in `2 ^ a` of a family of such equations. -/
theorem exists_solving_few (x : E → J → F2) (value : E → Word a) (nontrivial : ∀ e, x e = 0 → value e ≠ 0) :
    ∃ θ : J → Word a, 2 ^ a * #{e | linearCombination F2 θ (x e) = value e} ≤ Fintype.card E := by
  refine (exists_le_of_sum_le univ_nonempty (g := fun _ : J → Word a => Fintype.card E) ?_).imp fun _ h => h.2
  calc _ = ∑ e, 2 ^ a * #{θ : J → Word a | linearCombination F2 θ (x e) = value e} := by
        simp only [card_filter, mul_sum]
        exact sum_comm
    _ ≤ ∑ _e : E, Fintype.card (J → Word a) := sum_le_sum fun e _ => few_solutions (nontrivial e)
    _ = _ := by simp only [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]

/-- The change of coordinates `(f, b) ↦ (f + Λ b, b)`. It takes the subgroup `f = 0` to the graph of `Λ`. -/
def shear (Λ : Word k →ₗ[F2] Word a) : Word a × Word k ≃+ Word a × Word k :=
  AddEquiv.prodComm.trans ((LinearEquiv.skewProd (.refl _ _) (.refl _ _) Λ).toAddEquiv.trans .prodComm)

/-! ## The coloring

The random choices `θ` are a word for each node, the paper's `ψ`, and the columns of `Λ`. -/

variable {Δ : Type} [Bits Δ] (N : Network (Word (k + a)) Δ) (A : Translations (Word (k + a)) Δ)
  (θ : N.Node ⊕ Fin k → Word a)

/-- The random way to split the sites. -/
def splitting : Word a × Word k ≃+ Word (k + a) := (shear (linearCombination F2 (θ ∘ .inr))).trans (joinSites k a)

/-- The color of a copy of a node. -/
def color (u : N.Node × Word a) : Word a := θ (.inl u.1) + u.2

/-- The two parts of the offset of a wire end. -/
def coordinates (i : N.Wire × Bool) : Word a × Word k := (joinSites k a).symm (N.offset i)

/-- The random choices that enter the color at a wire end. -/
def features (i : N.Wire × Bool) : N.Node ⊕ Fin k → F2 := Sum.elim (Pi.single (N.node i) 1) (coordinates N i).2

/-- The color at an end of the copy `f` of a wire is an affine function of the random choices. -/
theorem color_at_end (e : N.Wire) (f : Word a) (side : Bool) :
    color N θ ((N.restrict A (splitting N θ)).node ((e, f), side)) =
      f + (linearCombination F2 θ (features N (e, side)) - (coordinates N (e, side)).1) := by
  let Λ := linearCombination F2 (θ ∘ .inr)
  have parts : linearCombination F2 θ (features N (e, side)) =
      θ (.inl (N.node (e, side))) + Λ (coordinates N (e, side)).2 := by
    simp [Λ, Fintype.linearCombination_apply, features, Pi.single_apply]
  rw [parts]
  show θ _ + (f - ((coordinates N (e, side)).1 - Λ (coordinates N (e, side)).2)) = _
  abel

/-- If this function is the same at both ends of a wire, then the wire is a loop. -/
theorem isLoop_of_same {e : N.Wire} (linear : features N (e, true) = features N (e, false))
    (constant : (coordinates N (e, true)).1 = (coordinates N (e, false)).1) : N.IsLoop e := by
  refine ⟨?_, (joinSites k a).symm.injective (Prod.ext constant (funext fun j => congrFun linear (.inr j)))⟩
  by_contra different
  simpa [features, different] using congrFun linear (.inl (N.node (e, true)))

end Coloring

open Coloring in
/-- **Step 1.** Over some subgroup of index `2 ^ a`, a network without loops has a coloring with `2 ^ a` colors in which
at most one wire in `2 ^ a` is monochromatic. (Each old wire has `2 ^ a` copies.) -/
theorem Network.exists_coloring {Δ : Type} [Bits Δ] {k a : ℕ} (N : Network (Word (k + a)) Δ)
    (A : Translations (Word (k + a)) Δ) (noLoops : ∀ e, ¬N.IsLoop e) :
    ∃ (φ : Word a × Word k ≃+ Word (k + a)) (color : N.Node × Word a → Word a),
      #((N.restrict A φ).monochromatic color) ≤ Fintype.card N.Wire := by
  obtain ⟨θ, few⟩ := exists_solving_few (fun e => features N (e, true) - features N (e, false))
    (fun e => (coordinates N (e, true)).1 - (coordinates N (e, false)).1)
    fun e linear constant => noLoops e (isLoop_of_same N (sub_eq_zero.1 linear) (sub_eq_zero.1 constant))
  refine ⟨splitting N θ, color N θ, le_trans ?_ few⟩
  -- A monochromatic wire is a copy of a wire whose equation holds.
  rw [← @card_word a inferInstance, ← card_univ, Nat.mul_comm, ← card_product]
  refine card_le_card fun (e, f) member => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩
  have same := ((color_at_end N A θ e f true).symm.trans (mem_filter.1 member).2).trans (color_at_end N A θ e f false)
  rw [map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 (add_left_cancel same)

end Superlinear
