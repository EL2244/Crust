import ConcreteGap.Extraction.Code.Degree

/-!
# What flipping a stored bit does to a codeword

Flipping the bit on a wire adds to the codeword the product of everything that the wire meets on its way to the root.
Up to terms of lower degree, this is the product of the linear forms at the leaves outside the wire's subtree, whatever the
other stored bits are. The next degree depends only on the bits at those leaves.
-/

namespace ConcreteGap.AndTree

/-- The tree `a ∧ (b ∧ (c ∧ …))`. -/
def comb : List ℕ → AndTree
  | [] => leaf 0
  | [a] => leaf a
  | a :: rest => and (leaf a) (comb rest)

/-- All formulas of our codes have this shape. -/
def twoCombs (left right : List ℕ) : AndTree := and (comb left) (comb right)

end ConcreteGap.AndTree

namespace ConcreteGap.Code
open Complexity Finset

/-- A leaf, given by the number of its linear form and the index of its stored bit. -/
abbrev Leaf : Type := ℕ × ℕ

/-- A wire, given by the index of its stored bit and the leaves of its formula that are outside its subtree. -/
structure Wire where
  index : ℕ
  outside : List Leaf
deriving DecidableEq

/-- The degree of the change that flipping the wire causes. -/
def Wire.level (w : Wire) : ℕ := w.outside.length

/-- The leaves of a tree whose stored bits begin at `base`, and whose output carries the bit `own`. -/
def leaves : AndTree → (own base : ℕ) → List Leaf
  | .leaf a, own, _ => [(a, own)]
  | .and l r, _, base => leaves l base (base + 2) ++ leaves r (base + 1) (base + 2 + 2 * l.ands)

/-- The wires of a subtree, given the leaves outside it. -/
def wiresOfTree : AndTree → (base : ℕ) → List Leaf → List Wire
  | .leaf _, _, _ => []
  | .and l r, base, outside =>
    let left := leaves l base (base + 2) ++ outside
    let right := leaves r (base + 1) (base + 2 + 2 * l.ands) ++ outside
    ⟨base, right⟩ :: ⟨base + 1, left⟩ :: (wiresOfTree l (base + 2) right ++ wiresOfTree r (base + 2 + 2 * l.ands) left)

/-- The wires of a sum of formulas. The last one is the output. -/
def wiresOfSum : List AndTree → (base : ℕ) → List Wire
  | [], base => [⟨base, []⟩]
  | t :: ts, base => wiresOfTree t base [] ++ wiresOfSum ts (base + 2 * t.ands)

theorem length_leaves (T : AndTree) (own base : ℕ) : (leaves T own base).length = T.ands + 1 := by
  induction T generalizing own base with
  | leaf a => rfl
  | and l r hl hr => rw [leaves, List.length_append, hl, hr, AndTree.ands]; omega

theorem map_index_wiresOfTree (T : AndTree) (base : ℕ) (outside : List Leaf) :
    (wiresOfTree T base outside).map Wire.index = List.range' base (2 * T.ands) := by
  induction T generalizing base outside with
  | leaf a => rfl
  | and l r hl hr =>
    rw [AndTree.ands, show 2 * (l.ands + r.ands + 1) = 2 * l.ands + 2 * r.ands + 1 + 1 by omega]
    simp only [wiresOfTree, List.map_cons, List.map_append, hl, hr, List.range'_succ, List.range'_append_1]

theorem map_index_wiresOfSum (ts : List AndTree) (base : ℕ) :
    (wiresOfSum ts base).map Wire.index = List.range' base (2 * (ts.map AndTree.ands).sum + 1) := by
  induction ts generalizing base with
  | nil => rfl
  | cons t ts ih =>
    rw [wiresOfSum, List.map_append, map_index_wiresOfTree, ih, List.range'_append_1, List.map_cons, List.sum_cons, mul_add,
      add_assoc]

theorem index_bounds {T : AndTree} {base : ℕ} {outside : List Leaf} {w : Wire} (mem : w ∈ wiresOfTree T base outside) :
    base ≤ w.index ∧ w.index < base + 2 * T.ands :=
  List.mem_range'_1.1 (map_index_wiresOfTree T base outside ▸ List.mem_map_of_mem mem)

/-! ## Products of leaves -/

variable {r : ℕ} (y : ℕ → Word r)

/-- The product of the values of some leaves, if the linear forms are `y` and the stored bits are `x`. -/
def product (x : ℕ → F2) : List Leaf → Word r
  | [] => 1
  | p :: c => (y p.1 + x p.2 • 1) * product x c

/-- The leading part of the change in such a product when `e` is added to the stored bits. -/
def tilt (e : ℕ → F2) : List Leaf → Word r
  | [] => 0
  | p :: c => y p.1 * tilt e c + e p.2 • product y 0 c

/-- `f` agrees with the product of the leaves `c` in the two highest degrees. -/
def Near (x : ℕ → F2) (c : List Leaf) (f : Word r) : Prop := f - product y x c ∈ below r (c.length - 1)

/-- The word of a tree whose stored bits begin at `base`. -/
def treeWord (T : AndTree) (base : ℕ) (x : ℕ → F2) : Word r := fun z => T.eval (y · z) (skip base x)

/-- The word of a sum of formulas whose stored bits begin at `base`. -/
def sumWord (ts : List AndTree) (base : ℕ) (x : ℕ → F2) : Word r := fun z => AndTree.evalSum (y · z) ts (skip base x)

/-- The string `x` with its bit `i` flipped. -/
def flipped (i : ℕ) (x : ℕ → F2) (j : ℕ) : F2 := if j = i then x j + 1 else x j

theorem skip_skip (a b : ℕ) (x : ℕ → F2) : skip b (skip a x) = skip (a + b) x := funext fun i => by simp [skip, add_assoc]

theorem treeWord_and (l r' : AndTree) (base : ℕ) (x : ℕ → F2) : treeWord y (.and l r') base x =
    (treeWord y l (base + 2) x + x base • 1) * (treeWord y r' (base + 2 + 2 * l.ands) x + x (base + 1) • 1) := by
  funext z
  simp [treeWord, AndTree.eval, skip_skip, skip, add_assoc]

theorem sumWord_cons (t : AndTree) (ts : List AndTree) (base : ℕ) (x : ℕ → F2) :
    sumWord y (t :: ts) base x = treeWord y t base x + sumWord y ts (base + 2 * t.ands) x := by
  funext z
  simp [sumWord, treeWord, AndTree.evalSum, skip_skip]

theorem treeWord_flipped {T : AndTree} {base i : ℕ} (elsewhere : i < base ∨ base + 2 * T.ands ≤ i) (x : ℕ → F2) :
    treeWord y T base (flipped i x) = treeWord y T base x := by
  induction T generalizing base with
  | leaf a => rfl
  | and l r hl hr =>
    rw [AndTree.ands] at elsewhere
    rw [treeWord_and, treeWord_and, hl (by omega), hr (by omega), flipped, flipped, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem sumWord_flipped {ts : List AndTree} {base i : ℕ} (earlier : i < base) (x : ℕ → F2) :
    sumWord y ts base (flipped i x) = sumWord y ts base x := by
  induction ts generalizing base with
  | nil => exact funext fun _ => ite_eq_right earlier.ne'
  | cons t ts ih => rw [sumWord_cons, sumWord_cons, ih (by omega), treeWord_flipped y (.inl earlier)]

theorem product_append (x : ℕ → F2) (c c' : List Leaf) : product y x (c ++ c') = product y x c * product y x c' := by
  induction c with
  | nil => exact (one_mul _).symm
  | cons p c ih => rw [List.cons_append, product, product, ih, mul_assoc]

theorem tilt_add (e e' : ℕ → F2) (c : List Leaf) : tilt y (e + e') c = tilt y e c + tilt y e' c := by
  induction c with
  | nil => exact (add_zero 0).symm
  | cons p c ih => simp only [tilt, ih, Pi.add_apply, add_smul]; ring

theorem tilt_congr {e e' : ℕ → F2} {c : List Leaf} (same : ∀ p ∈ c, e p.2 = e' p.2) : tilt y e c = tilt y e' c := by
  induction c with
  | nil => rfl
  | cons p c ih => rw [tilt, tilt, same p List.mem_cons_self, ih fun q mem => same q (List.mem_cons_of_mem _ mem)]

variable {y} (linear : ∀ a, y a ∈ below r 2)
include linear

theorem product_mem (x : ℕ → F2) (c : List Leaf) : product y x c ∈ below r (c.length + 1) := by
  induction c with
  | nil => exact monomial_mem (S := ∅) Nat.one_pos
  | cons p c ih =>
    exact mul_mem_below (add_mem (linear _) (const_mem_below _ Nat.two_pos)) ih (by rw [List.length_cons]; omega)

theorem product_sub_mem (x : ℕ → F2) (c : List Leaf) : product y x c - product y 0 c ∈ below r c.length := by
  induction c with
  | nil => simp [product]
  | cons p c ih =>
    have expand : product y x (p :: c) - product y 0 (p :: c) =
        y p.1 * (product y x c - product y 0 c) + x p.2 • product y x c := by
      simp only [product, Pi.zero_apply, zero_smul, add_zero, add_mul, smul_one_mul]
      ring
    rw [expand, List.length_cons]
    exact add_mem (mul_mem_below (linear p.1) ih (by omega)) (Submodule.smul_mem _ _ (product_mem linear x c))

theorem product_add_sub_mem (x e : ℕ → F2) (c : List Leaf) :
    product y (x + e) c - product y x c - tilt y e c ∈ below r (c.length - 1) := by
  induction c with
  | nil => simp [product, tilt]
  | cons p c ih =>
    have expand : product y (x + e) (p :: c) - product y x (p :: c) - tilt y e (p :: c) =
        y p.1 * (product y (x + e) c - product y x c - tilt y e c) +
          ((x p.2 + e p.2) • (product y (x + e) c - product y 0 c) - x p.2 • (product y x c - product y 0 c)) := by
      simp only [product, tilt, Pi.add_apply, add_mul, smul_one_mul, add_smul, smul_sub]
      ring
    rw [expand, List.length_cons, Nat.add_sub_cancel]
    exact add_mem (mul_mem_below (linear p.1) ih (by omega))
      (sub_mem (Submodule.smul_mem _ _ (product_sub_mem linear _ c)) (Submodule.smul_mem _ _ (product_sub_mem linear _ c)))

/-! ## Trees -/

variable {x : ℕ → F2}

theorem Near.mul {c c' : List Leaf} {f g : Word r} (hf : Near y x c f) (hg : Near y x c' g) : Near y x (c ++ c') (f * g) := by
  have degree : g ∈ below r (c'.length + 1) := by simpa using add_mem (below_mono (by omega) hg) (product_mem linear x c')
  rw [Near, product_append, List.length_append,
    show f * g - product y x c * product y x c' = (f - product y x c) * g + product y x c * (g - product y x c') by ring]
  exact add_mem (mul_mem_below hf degree (by omega)) (mul_mem_below (product_mem linear x c) hg (by omega))

/-- The value of a wire is near the product of its leaves. -/
theorem near_leaves (T : AndTree) (own base : ℕ) : Near y x (leaves T own base) (treeWord y T base x + x own • 1) := by
  induction T generalizing own base with
  | leaf a => simp [Near, leaves, product, show treeWord y (.leaf a) base x = y a from rfl]
  | and l r hl hr =>
    rw [Near, add_sub_right_comm, treeWord_and]
    exact add_mem (Near.mul linear (hl _ _) (hr _ _)) (const_mem_below _ (by rw [length_leaves]; exact Nat.succ_pos _))

theorem near_treeWord_flipped {T : AndTree} {base : ℕ} {outside : List Leaf} {w : Wire} {o : Word r}
    (mem : w ∈ wiresOfTree T base outside) (near : Near y x outside o) :
    Near y x w.outside ((treeWord y T base (flipped w.index x) - treeWord y T base x) * o) := by
  induction T generalizing base outside o with
  | leaf a => cases mem
  | and l r hl hr =>
    have left := Near.mul linear (near_leaves linear l base (base + 2)) near
    have right := Near.mul linear (near_leaves linear r (base + 1) (base + 2 + 2 * l.ands)) near
    simp only [wiresOfTree, List.mem_cons, List.mem_append] at mem
    rw [treeWord_and, treeWord_and, flipped, flipped]
    rcases mem with rfl | rfl | mem | mem
    · dsimp only
      rw [treeWord_flipped y (by omega), treeWord_flipped y (by omega), ite_eq_left rfl, ite_eq_right (by omega), add_smul, one_smul]
      convert right using 1
      ring
    · dsimp only
      rw [treeWord_flipped y (by omega), treeWord_flipped y (by omega), ite_eq_right (by omega), ite_eq_left rfl, add_smul, one_smul]
      convert left using 1
      ring
    · have := index_bounds mem
      rw [treeWord_flipped y (T := r) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      convert hl mem right using 1
      ring
    · have := index_bounds mem
      rw [treeWord_flipped y (T := l) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      convert hr mem left using 1
      ring

/-- **Flipping a wire adds nearly the product of the leaves outside it.** -/
theorem near_sumWord_flipped {ts : List AndTree} {base : ℕ} {w : Wire} (mem : w ∈ wiresOfSum ts base) :
    Near y x w.outside (sumWord y ts base (flipped w.index x) - sumWord y ts base x) := by
  have one : Near y x [] 1 := by simp [Near, product]
  induction ts generalizing base with
  | nil =>
    obtain rfl := List.mem_singleton.1 mem
    convert one using 1
    funext z
    simp [sumWord, AndTree.evalSum, skip, flipped]
  | cons t ts ih =>
    rw [sumWord_cons, sumWord_cons]
    rcases List.mem_append.1 mem with mem | mem
    · rw [sumWord_flipped y (index_bounds mem).2]
      simpa using near_treeWord_flipped linear mem one
    · rw [treeWord_flipped y (.inr (List.mem_range'_1.1 (map_index_wiresOfSum _ _ ▸ List.mem_map_of_mem mem)).1)]
      simpa using ih mem

end ConcreteGap.Code
