import AnyHardCode.Codes.Matrices

/-! # Sets of columns, and the words and masks on them -/

noncomputable section
namespace AnyHardCode
open Finset
open scoped Pointwise

variable {F : Type} [Field F] {n : ℕ} {U V : Finset (Fin n)} {v : Fin n → F} {i : Fin n}

/-- The paper's `F^U`: the words that vanish outside the columns `U`. -/
def wordsOn (U : Finset (Fin n)) : Code F n := Pi.spanSubset F U

theorem mem_wordsOn : v ∈ wordsOn U ↔ ∀ i ∉ U, v i = 0 := Pi.mem_spanSubset_iff

theorem mem_wordsOn_compl : v ∈ wordsOn Uᶜ ↔ ∀ i ∈ U, v i = 0 := by simp [mem_wordsOn]

theorem wordsOn_mono (h : U ⊆ V) : (wordsOn U : Code F n) ≤ wordsOn V := Submodule.span_mono (Set.image_mono h)

@[simp] theorem wordsOn_empty : (wordsOn ∅ : Code F n) = ⊥ := by simp [wordsOn, Pi.spanSubset]

@[simp] theorem wordsOn_univ : (wordsOn univ : Code F n) = ⊤ := Submodule.ext fun v => by simp [mem_wordsOn]

namespace Mask
variable (g : Mask F n) (x y : Code F n)

theorem smul_wordsOn : g • (wordsOn U : Code F n) = wordsOn (g.perm • U) := Submodule.ext fun v => by
  rw [mem_smul, mem_wordsOn, mem_wordsOn, g.perm.surjective.forall (p := fun i => i ∉ g.perm • U → v i = 0)]
  simp [onWords_apply, mem_smul_finset]

theorem smul_inf_code : g • (x ⊓ y) = g • x ⊓ g • y := Submodule.map_inf _ (MulAction.injective g)

/-! ## Masks on a set of columns -/

variable {g} {h : Mask F n} {s t u : Point F n}

theorem on_le_on (le : U ⊆ V) : (on U : Subgroup (Mask F n)) ≤ on V := fixingSubgroup_antitone _ _ fun _ => mt (le ·)

theorem perm_outside (hg : g ∈ on U) (hi : i ∉ U) : g.perm i = i := congrArg Prod.fst (mem_on.1 hg (i, 1) hi)

theorem perm_inside (hg : g ∈ on U) (hi : i ∈ U) : g.perm i ∈ U :=
  by_contra fun out => out (by rwa [g.perm.injective (perm_outside hg out)])

theorem onWords_outside (hg : g ∈ on U) (v : Fin n → F) (hi : i ∉ U) : g.onWords v i = v i := by
  have scale : g.scale i = 1 := by simpa using congrArg Prod.snd (mem_on.1 hg (i, 1) hi)
  simpa [perm_outside hg hi, scale] using g.onWords_perm v i

theorem onWords_eq_self (hg : g ∈ on U) (zero : ∀ i ∈ U, v i = 0) : g.onWords v = v := funext fun i => by
  by_cases hi : i ∈ U
  · rw [onWords_apply, zero i hi, zero (g.perm.symm i) (perm_inside (inv_mem hg) hi), mul_zero]
  · exact onWords_outside hg v hi

/-- Masks on disjoint sets of columns commute. -/
theorem commute_of_on (hg : g ∈ on U) (hh : h ∈ on V) (apart : ∀ i ∈ U, i ∉ V) : Commute g h := by
  refine eq_of_smul_eq_smul fun u : Point F n => ?_
  rw [mul_smul, mul_smul]
  by_cases inU : u.1 ∈ U
  · rw [mem_on.1 hh u (apart _ inU), mem_on.1 hh _ (apart _ (perm_inside hg inU))]
  by_cases inV : u.1 ∈ V
  · rw [mem_on.1 hg u inU, mem_on.1 hg _ fun h' => apart _ h' (perm_inside hh inV)]
  · simp only [mem_on.1 hh u inV, mem_on.1 hg u inU]

/-- A mask on two columns that takes the point `s` to `t`. -/
def movePoint (s t : Point F n) : Mask F n := ⟨Equiv.swap s.1 t.1, fun i => if i = s.1 then t.2 * s.2⁻¹ else 1⟩

@[simp] theorem movePoint_smul_left : movePoint s t • s = t := by ext <;> simp [movePoint]

theorem movePoint_smul (hs : u.1 ≠ s.1) (ht : u.1 ≠ t.1) : movePoint s t • u = u :=
  Prod.ext (Equiv.swap_apply_of_ne_of_ne hs ht) (by simp [movePoint, hs])

theorem movePoint_fixes (fixed : g • u = u) : movePoint s (g • s) • u = u := by
  obtain ⟨column, scalar⟩ : g.perm u.1 = u.1 ∧ g.scale u.1 = 1 := by simpa [Prod.ext_iff] using fixed
  by_cases same : u.1 = s.1
  · exact Prod.ext (by simp [movePoint, ← same, column]) (by simp [movePoint, ← same, scalar])
  · exact movePoint_smul same fun h' => same (g.perm.injective (column.trans h'))

end Mask
end AnyHardCode
