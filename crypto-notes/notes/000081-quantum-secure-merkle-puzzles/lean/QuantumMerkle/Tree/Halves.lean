import QuantumMerkle.Definitions.Construction
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # A subtree and its two halves

Every argument about the tree is an induction on the height. This file has what such a step needs: a tuple is a pair of
half tuples, a list is merged from the two lists below it, and the two halves of a uniform table are independent. -/

noncomputable section
namespace QuantumMerkle
variable {ℓ h : ℕ} {α : Type}

@[simp] theorem leafOf_eq_leafOf {side side' : Bool} {j j' : Fin (2 ^ h)} :
    leafOf side j = leafOf side' j' ↔ side = side' ∧ j = j' := by
  have := j.2
  have := j'.2
  cases side <;> cases side' <;> simp [leafOf, Fin.ext_iff] <;> omega

theorem exists_eq_leafOf (i : Fin (2 ^ (h + 1))) : ∃ side j, i = leafOf side j := by
  have := i.2
  by_cases lt : i.val < 2 ^ h
  · exact ⟨false, ⟨i, lt⟩, rfl⟩
  · exact ⟨true, ⟨i - 2 ^ h, by omega⟩, Fin.ext (by simp only [leafOf, ite_true]; omega)⟩

theorem forall_leaves {P : Fin (2 ^ (h + 1)) → Prop} : (∀ i, P i) ↔ ∀ side j, P (leafOf side j) :=
  ⟨fun all _ _ => all _, fun all i => by obtain ⟨side, j, rfl⟩ := exists_eq_leafOf i; exact all side j⟩

/-- A function on the leaves is given by its two halves, taken in either order. -/
def halves (side : Bool) : (Fin (2 ^ (h + 1)) → α) ≃ (Fin (2 ^ h) → α) × (Fin (2 ^ h) → α) :=
  .ofBijective (fun z => (z ∘ leafOf side, z ∘ leafOf (!side))) <| by
    refine ⟨fun z z' eq => funext (forall_leaves.2 ((Bool.forall_bool' side).2 ?_)), fun z => ?_⟩
    · exact ⟨congrFun (congrArg Prod.fst eq), congrFun (congrArg Prod.snd eq)⟩
    · choose b j eq using exists_eq_leafOf (h := h)
      have back (side' j') := leafOf_eq_leafOf.1 (eq (leafOf side' j')).symm
      exact ⟨fun i => if b i = side then z.1 (j i) else z.2 (j i), by simp [Function.comp_def, back]⟩

@[simp] theorem halves_apply (side : Bool) (z : Fin (2 ^ (h + 1)) → α) :
    halves side z = (z ∘ leafOf side, z ∘ leafOf (!side)) := rfl

namespace Setup
variable (S : Setup ℓ)

theorem mem_list {F : S.Table h} {s : Targets S.Label h} {z : S.Tuple h} :
    z ∈ S.list F s ↔ S.targetsOf (S.restrict F z) = s := by
  simp [list]

theorem list_leaf (F : S.Table 0) : S.list F .leaf = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => S.mem_list.2 rfl

/-- The label of one half of a tuple. -/
def halfLabel (F : S.Table (h + 1)) (z : S.Tuple (h + 1)) (side : Bool) : S.Label :=
  S.label (S.restrict (S.below side F) (z ∘ leafOf side))

/-- **Definition 3.1(c).** A list consists of the pairs from the two lists below it whose labels add up to the target. -/
theorem mem_list_node {F : S.Table (h + 1)} {a : S.Label} {child : Bool → Targets S.Label h} {z : S.Tuple (h + 1)} :
    z ∈ S.list F (.node a child) ↔ S.halfLabel F z false + S.halfLabel F z true = a ∧
      ∀ side, z ∘ leafOf side ∈ S.list (S.below side F) (child side) := by
  simp only [mem_list, targetsOf, Targets.node.injEq, funext_iff]
  rfl

theorem halfLabel_add (F : S.Table (h + 1)) (z : S.Tuple (h + 1)) (side : Bool) :
    S.halfLabel F z false + S.halfLabel F z true = S.halfLabel F z side + S.halfLabel F z (!side) := by
  cases side
  exacts [rfl, add_comm _ _]

theorem below_update (F : S.Position (h + 1) → α) (side : Bool) (j : Fin (2 ^ h)) (x : S.Label) (σ : α) :
    S.below side (Function.update F (leafOf side j, x) σ) = Function.update (S.below side F) (j, x) σ :=
  funext fun ⟨_, _⟩ => by simp [below, Function.update_apply]

theorem below_not_update (F : S.Position (h + 1) → α) (side : Bool) (j : Fin (2 ^ h)) (x : S.Label) (σ : α) :
    S.below (!side) (Function.update F (leafOf side j, x) σ) = S.below (!side) F :=
  funext fun _ => by simp [below]

/-- The two halves of a uniform table are uniform and independent. -/
theorem law_below_below :
    (law fun F : S.Table (h + 1) => (S.below false F, S.below true F)) = unif (S.Table h × S.Table h) :=
  law_bijective ((Equiv.curry _ _ _).trans ((halves false).trans
    ((Equiv.curry _ _ _).symm.prodCongr (Equiv.curry _ _ _).symm))).bijective

theorem law_below (side : Bool) : (law fun F : S.Table (h + 1) => S.below side F) = unif (S.Table h) :=
  law_restrict (e := fun p : S.Position h => (leafOf side p.1, p.2)) fun _ _ => by simp [Prod.ext_iff]

theorem ex_below_mul_below (φ ψ : S.Table h → ℝ) :
    ((unif (S.Table (h + 1))).ex fun F => φ (S.below false F) * ψ (S.below true F)) =
      (unif (S.Table h)).ex φ * (unif (S.Table h)).ex ψ := by
  rw [← Law.ex_prod_mul, unif_prod_unif, ← S.law_below_below]
  rfl

end Setup
end QuantumMerkle
