import Mathlib
import ThreeXors.Pads.Tree.ShapeOfTree
import Foundations.Circuit.ClassW
import Foundations.Math.Span
import Foundations.PolyTime.Calculus.Finset

/-! # Listing the nodes of the tree

A step of Proposition 29.9(a). A node is a short list of steps that satisfies a simple condition (`Shape.valid_iff`),
and such lists can be enumerated in polynomial time by trying all candidates (`Listed.lists`). -/

open scoped Classical

noncomputable section

namespace Pke.Unif

variable {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)]

@[ptime] theorem PDec.suffix {l l' : ∀ a, List (β a)} (hl : PTime e l) (hl' : PTime e l') :
    PDec e fun a => l a <:+ l' a :=
  PDec.congr (p := fun a => l a = (l' a).drop ((l' a).length - (l a).length)) (by ptime) fun _ =>
    List.suffix_iff_eq_drop

/-- The lists with a decidable property can be enumerated in polynomial time, if they all have length at most d and
there are only polynomially many lists that short. -/
theorem Listed.lists [∀ a, Fintype (β a)] {p : ∀ a, List (β a) → Prop} [∀ a, Finite (Subtype (p a))] {d : α → ℕ}
    (h : Listed e β) (hp : PDec (ext e fun a => List (β a)) fun x => p x.1 x.2) (hd : PTime e d)
    (bd : PBound e fun a => (Fintype.card (β a) + 1) ^ d a) (le : ∀ a l, p a l → l.length ≤ d a) :
    Listed e fun a => Subtype (p a) := by
  classical
  -- Enumerate the tuples of d entries or blanks, drop the blanks, and keep the lists with the property.
  have tuples : Listed e fun a => Fin (d a) → Option (β a) :=
    .pi (.fin hd) (by ptime) (bd.of_le fun a => by simp)
  refine .of_range (φ := fun _ => Subtype.val) (l := fun a => ((allOf (Fin (d a) → Option (β a))).map fun f =>
    (List.ofFn f).filterMap fun o => o).filter fun l => decide (p a l)) (fun _ _ => rfl) (by ptime) fun a l => ?_
  simp only [List.mem_filter, List.mem_map, mem_allOf, true_and, decide_eq_true_eq, Subtype.exists, exists_prop,
    exists_eq_right, and_iff_right_iff_imp]
  -- Every short list arises in this way, by padding it with blanks.
  refine fun hl => ⟨fun i => l[i.1]?, ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le a l hl)
  have : (List.ofFn fun i : Fin (d a) => l[i.1]?) = l.map some ++ List.replicate k none :=
    List.ext_getElem (by simp [hk]) fun i _ _ => by
      simp only [List.getElem_ofFn, List.getElem_append, List.length_map]
      split_ifs <;> simp_all
  simp only [this, List.filterMap_append, List.filterMap_map]
  simp [Function.comp_def]

end Pke.Unif

/-- A list of steps is a node exactly if each step is on a segment that no earlier step has used, and in the tier that
its position prescribes. -/
theorem Pke.Keys.Shape.valid_iff {τ : Shape} {l : List τ.Step} : τ.Valid l ↔ ∀ i : Fin l.length,
    l[i.1].1 ∉ (l.drop (i + 1)).map Sigma.fst ∧ l[i.1].1.1 + (l.drop (i + 1)).length / τ.steps + 1 = 2 * τ.half := by
  induction l with
  | nil => exact iff_of_true .nil (·.elim0)
  | cons s l ih =>
    exact ⟨fun | .cons h hs hb => Fin.cases ⟨hs, hb⟩ (ih.1 h), fun h => .cons (ih.2 fun i => h i.succ) (h 0).1 (h 0).2⟩

namespace Pke.IndependentFactors

open Finset Pke.Keys Unif

instance (τ : Shape) : Coded τ.Node := inferInstanceAs (Coded {l : List τ.Step // τ.Valid l})

end Pke.IndependentFactors
