import Foundations.Math.F2
import Foundations.Extra

/-! # Tables, and tables that are blind to a window

Definition 12.44 and the facts of Lemma 12.45(a), (b) that the proof uses. A table is a Boolean function on the cube,
and `Bl W` is the space of the tables that do not depend on the coordinates in the window W. A product of two blind
tables is blind to the intersection of their windows (`Bl_mul_le`), and fixing coordinates makes a table blind to
them. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

variable {X : Type} {W W' : Finset X} {f g : (X → F2) → F2}

/-- A table: a function from the points of the cube with coordinates X to F₂. Tables are added and multiplied point by
point. -/
abbrev Table (X : Type) : Type := (X → F2) → F2

/-- The space of the tables that are blind to the window W: they do not depend on the coordinates in W. -/
def Bl (W : Finset X) : Submodule F2 (Table X) where
  carrier := {f | ∀ x x', (∀ c ∉ W, x c = x' c) → f x = f x'}
  add_mem' hf hg x x' h := by rw [Pi.add_apply, Pi.add_apply, hf x x' h, hg x x' h]
  zero_mem' _ _ _ := rfl
  smul_mem' a _ hf x x' h := by rw [Pi.smul_apply, Pi.smul_apply, hf x x' h]

/-- A larger window gives a smaller space. -/
theorem Bl_antitone : Antitone (Bl : Finset X → Submodule F2 (Table X)) :=
  fun _ _ h _ hf x x' e => hf x x' fun c hc => e c fun hc' => hc (h hc')

theorem Bl.mono (hf : f ∈ Bl W') (h : W ⊆ W') : f ∈ Bl W := Bl_antitone h hf

@[simp] theorem Bl_empty : Bl (∅ : Finset X) = ⊤ :=
  eq_top_iff.2 fun f _ _ _ e => congrArg f (funext fun c => e c (Finset.notMem_empty c))

theorem const_mem_Bl (a : F2) : (fun _ => a) ∈ Bl W := fun _ _ _ => rfl

theorem one_mem_Bl : (1 : Table X) ∈ Bl W := const_mem_Bl 1

/-- The tables that are blind to one window are closed under products. -/
theorem Bl.mul (hf : f ∈ Bl W) (hg : g ∈ Bl W) : f * g ∈ Bl W :=
  fun x x' h => by rw [Pi.mul_apply, Pi.mul_apply, hf x x' h, hg x x' h]

theorem Bl.prod {ι : Type} {s : Finset ι} {φ : ι → Table X} (h : ∀ i ∈ s, φ i ∈ Bl W) : ∏ i ∈ s, φ i ∈ Bl W :=
  Finset.prod_induction φ (· ∈ Bl W) (fun _ _ => Bl.mul) one_mem_Bl h

variable [DecidableEq X]

/-- The product rule for two tables: their product is blind to the intersection of their windows. -/
theorem Bl.mul_inter (hf : f ∈ Bl W) (hg : g ∈ Bl W') : f * g ∈ Bl (W ∩ W') :=
  Bl.mul (Bl.mono hf Finset.inter_subset_left) (Bl.mono hg Finset.inter_subset_right)

/-- The product rule for spaces, one inclusion of Lemma 12.45(a). -/
theorem Bl_mul_le : Bl W * Bl W' ≤ Bl (W ∩ W') := Submodule.mul_le.2 fun _ hf _ hg => Bl.mul_inter hf hg

/-- The point obtained from `x` by setting the coordinates in `D` to zero. -/
def zeroOn (D : Finset X) (x : X → F2) : X → F2 := D.piecewise 0 x

/-- A table no longer depends on `D` once the coordinates in `D` are overwritten by fixed values. -/
theorem Bl.comp_piecewise (hf : f ∈ Bl W) (D : Finset X) (z : X → F2) :
    (fun x => f (D.piecewise z x)) ∈ Bl (D ∪ W) := fun x x' h =>
  hf _ _ fun c hc => by
    by_cases hD : c ∈ D
    · simp [hD]
    · simpa [hD] using h c (by simp [hD, hc])

/-- Setting the coordinates in D to zero adds D to the window of a table. -/
theorem Bl.comp_zeroOn (hf : f ∈ Bl W) (D : Finset X) : (fun x => f (zeroOn D x)) ∈ Bl (D ∪ W) :=
  Bl.comp_piecewise hf D 0

/-- Overwriting the coordinates in its window does not change the value of a blind table. -/
theorem Bl.apply_piecewise (hf : f ∈ Bl W) (z x : X → F2) : f (W.piecewise z x) = f x :=
  hf _ _ fun _ hc => W.piecewise_eq_of_notMem _ _ hc

theorem Bl.apply_zeroOn (hf : f ∈ Bl W) (x : X → F2) : f (zeroOn W x) = f x := Bl.apply_piecewise hf 0 x

end Pke.Keys
