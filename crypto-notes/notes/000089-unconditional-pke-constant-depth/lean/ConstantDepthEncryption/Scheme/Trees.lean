import ConstantDepthEncryption.Scheme.Rules

/-!
# The key tree and the guess tree (Sections 6.2 and 6.4)

Both trees are given by a list of levels, the first being that of the root.

A node of the key tree has a value and a polynomial of that value, and child `x` has as its value the polynomial at `x`. So the
whole tree is determined by the value of the root and the mask of each inner node.

A *claim* says that a node has a certain value. Below a claim, the guess tree has a *guess* for each admissible polynomial of the
claimed value, that is, for each mask. Below a guess, it has the claims that the guess makes about the children.
-/

noncomputable section

namespace ConstantDepthEncryption

/-- A level of the two trees. -/
structure Level (F : Type) [Field F] extends Rule F where
  /-- A node of this level has one child for each of these points. -/
  points : Finset F
  /-- Bob's sharings at this level misfire with a probability of the order of `α`. -/
  α : ℝ

variable {F : Type} [Field F]

/-- The value of child `x` of a node with the value `a` and the mask `τ`. -/
def Level.child (l : Level F) (a : F) (τ : l.Mask) (x : l.points) : F := (l.poly a τ).eval x.1

/-! ## The key tree -/

/-- A key tree, apart from the value of its root, is a mask for the root and a key tree below each child. -/
abbrev KeyTree : List (Level F) → Type
  | [] => Unit
  | l :: L => l.Mask × (l.points → KeyTree L)

/-- A leaf of the key tree is named by a point of each level. -/
abbrev Leaf : List (Level F) → Type
  | [] => Unit
  | l :: L => l.points × Leaf L

/-- The values of the leaves of a key tree whose root has the value `a`. -/
def leaves : (L : List (Level F)) → (a : F) → KeyTree L → Leaf L → F
  | [], a, _, _ => a
  | l :: L, a, (τ, T), (x, w) => leaves L (l.child a τ x) (T x) w

/-! ## The guess tree -/

/-- A path from the root of the guess tree to a leaf has a guess and a point at each level. -/
abbrev Path : List (Level F) → Type
  | [] => Unit
  | l :: L => l.Mask × l.points × Path L

/-- The leaf of the key tree that the last claim on a path is about. -/
def leafOf : (L : List (Level F)) → Path L → Leaf L
  | [], _ => ()
  | _ :: L, (_, x, u) => (x, leafOf L u)

/-- The value that a path claims for its leaf, when it starts from the claim that the root has the value `a`. -/
def claimed : (L : List (Level F)) → (a : F) → Path L → F
  | [], a, _ => a
  | l :: L, a, (h, x, u) => claimed L (l.child a h x) u

/-- A key tree *selects* the paths on which every guess is right. -/
def Selects : (L : List (Level F)) → KeyTree L → Path L → Prop
  | [], _, _ => True
  | _ :: L, (τ, T), (h, x, u) => τ = h ∧ Selects L (T x) u

/-- A selected path that starts from a true claim ends in a true claim. -/
theorem Selects.claimed_eq {L : List (Level F)} {T : KeyTree L} {u : Path L} (selected : Selects L T u) (a : F) :
    claimed L a u = leaves L a T (leafOf L u) := by
  induction L generalizing a with
  | nil => rfl
  | cons l L ih =>
    obtain ⟨τ, T⟩ := T
    obtain ⟨h, x, u⟩ := u
    obtain ⟨rfl, below⟩ := selected
    exact ih below _

/-- The selected paths form a copy of the key tree: one of them leads to each leaf. -/
theorem exists_selects : ∀ (L : List (Level F)) (T : KeyTree L) (w : Leaf L), ∃ u, Selects L T u ∧ leafOf L u = w
  | [], _, _ => ⟨(), trivial, rfl⟩
  | _ :: L, (τ, T), (x, w) =>
    let ⟨u, selected, eq⟩ := exists_selects L (T x) w
    ⟨(τ, x, u), ⟨rfl, selected⟩, congrArg (x, ·) eq⟩

/-- Any `length` children determine the value and the mask of a node. -/
theorem Level.eq_of_agree (l : Level F) {a a' : F} {τ τ' : l.Mask} {S : Finset l.points} (many : l.length ≤ S.card)
    (agree : ∀ x ∈ S, l.child a τ x = l.child a' τ' x) : a = a' ∧ τ = τ' :=
  l.toRule.eq_of_agree (S := S.map (.subtype _)) (by simpa using many) (Finset.forall_mem_map.2 agree)

instance KeyTree.nonempty : ∀ L : List (Level F), Nonempty (KeyTree L)
  | [] => ⟨()⟩
  | l :: L => have := nonempty L; inferInstanceAs (Nonempty (l.Mask × (l.points → KeyTree L)))

instance Leaf.finite : ∀ L : List (Level F), Finite (Leaf L)
  | [] => inferInstanceAs (Finite Unit)
  | l :: L => have := finite L; inferInstanceAs (Finite (l.points × Leaf L))

instance KeyTree.finite [Fintype F] : ∀ L : List (Level F), Finite (KeyTree L)
  | [] => inferInstanceAs (Finite Unit)
  | l :: L => have := finite L; inferInstanceAs (Finite (l.Mask × (l.points → KeyTree L)))

instance Path.finite [Fintype F] : ∀ L : List (Level F), Finite (Path L)
  | [] => inferInstanceAs (Finite Unit)
  | l :: L => have := finite L; inferInstanceAs (Finite (l.Mask × l.points × Path L))

end ConstantDepthEncryption
