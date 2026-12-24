import RangeAvoidance.Tree

/-!
# Labelings and local views (Sections 8.1 and 8.2)

A labeling is a guess at all the labels of a tree. We write it as a table with an entry for each leaf, which holds
the labels of all the nodes above that leaf. So every row of the tree has the same length, and the top row repeats the
root label. Rows are numbered by depth, where the paper uses height.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {N B h : ℕ}

/-- For each leaf and each depth, a label for the node above the leaf at that depth. -/
abbrev Labeling (N h : ℕ) : Type := Str h → Fin (h + 1) → Str N

/-- The labels at the depth `d`. Below the leaves they are zero. -/
def Labeling.row (c : Labeling N h) (d : ℕ) (a : Str h) : Str N := orZero (c a) d

/-- A label, and the labels of the two children. -/
abbrev View (N : ℕ) : Type := Str N × (F2 → Str N)

/-- The local views at the depth `d`. -/
def Labeling.view (c : Labeling N h) (d : ℕ) (a : Str h) : View N := (c.row d a, fun b => c.row (d + 1) (setBit a d b))

/-- The path to the node at the depth `d` above the leaf `a`. -/
def pathTo (a : Str h) (d : ℕ) : List F2 := (List.ofFn a).take d

/-- The labeling to which a root label expands. -/
def expansion (G : Str N → Str B) (h : ℕ) (τ : Str N) : Labeling N h := fun a d => expand G τ (pathTo a d.val)

/-- Every label is the first preimage of its target. -/
def IsCanonical (G : Str N → Str B) (Y : Word B) (c : Labeling N h) : Prop :=
  ∀ d ≤ h, ∀ a, IsFirst (G · = target h Y (pathTo a d) (c.view d a).2) (c.row d a)

theorem Labeling.view_below (c c' : Labeling N h) : c.view (h + 1) = c'.view (h + 1) := by
  funext a
  simp only [view, row, orZero, dite_eq_right (lt_irrefl _), dite_eq_right (show ¬h + 1 + 1 < h + 1 by omega)]

theorem Labeling.children_eq {c c' : Labeling N h} {d : ℕ} (eq : c.view (d + 1) = c'.view (d + 1)) (a : Str h) :
    (c.view d a).2 = (c'.view d a).2 := funext fun b => congrArg Prod.fst (congrFun eq (setBit a d b))

theorem Labeling.view_eq_iff {c c' : Labeling N h} {d : ℕ} (eq : c.view (d + 1) = c'.view (d + 1)) (a : Str h) :
    c.view d a = c'.view d a ↔ c.row d a = c'.row d a := ⟨congrArg Prod.fst, fun top => Prod.ext top (children_eq eq a)⟩

theorem IsCanonical.unique {G : Str N → Str B} {Y : Word B} {c c' : Labeling N h} (hc : IsCanonical G Y c)
    (hc' : IsCanonical G Y c') : c = c' := by
  have views (i : ℕ) : ∀ d, d + i = h + 1 → c.view d = c'.view d := by
    induction i with
    | zero => rintro _ rfl; exact c.view_below c'
    | succ i ih =>
      intro d sum
      have below := ih (d + 1) (by omega)
      refine funext fun a => (Labeling.view_eq_iff below a).2 ((hc d (by omega) a).unique ?_)
      rw [Labeling.children_eq below]
      exact hc' d (by omega) a
  funext a d
  simpa [Labeling.view, Labeling.row, orZero, Nat.le_of_lt_succ d.2] using
    congrArg Prod.fst (congrFun (views (h + 1 - d) d (by omega)) a)

theorem length_pathTo (a : Str h) {d : ℕ} (le : d ≤ h) : (pathTo a d).length = d := by simp [pathTo, le]

theorem pathTo_setBit (a : Str h) {d : ℕ} (lt : d < h) (b : F2) : pathTo (setBit a d b) (d + 1) = pathTo a d ++ [b] := by
  rw [pathTo, List.take_succ_eq_append_getElem (by simpa using lt)]
  congr 1
  · refine List.ext_getElem (by simp [pathTo]) fun i hi _ => ?_
    have : i ≠ d := by simp at hi; omega
    simp [pathTo, setBit, this]
  · simp [setBit]

theorem row_expansion (G : Str N → Str B) (τ : Str N) {d : ℕ} (le : d ≤ h) (a : Str h) :
    (expansion G h τ).row d a = expand G τ (pathTo a d) := dite_eq_left (Nat.lt_succ_of_le le)

/-- The root label expands to the canonical labeling. -/
theorem IsRoot.isCanonical {G : Str N → Str B} {Y : Word B} {τ : Str N} (r : IsRoot G h Y τ) (room : N * 2 ≤ B) :
    IsCanonical G Y (expansion G h τ) := fun d le a => by
  have node := (isRoot_iff room).1 r (pathTo a d) ((length_pathTo a le).trans_le le)
  rw [row_expansion G τ le]
  simp only [target, length_pathTo a le] at node ⊢
  rcases le.lt_or_eq with lt | rfl
  · have children : ((expansion G h τ).view d a).2 = child G (expand G τ (pathTo a d)) := funext fun b =>
      (row_expansion G τ lt _).trans (by rw [pathTo_setBit a lt, expand, List.foldl_append]; rfl)
    rwa [children]
  · simpa only [ite_true] using node

end RangeAvoidance
