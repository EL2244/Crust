import Theorems.Rfc9420.Syntax
import Theorems.Rfc9420.Tree

/-! A tree hash fixes the subtree, or two of the strings that are hashed collide. -/
namespace Standards.Rfc9420

variable (C : Suite) {d k : Nat}

/-- 7.8: the string that is hashed for a node. -/
def hashInput (t : Tree d) : AnyPlace d → Option Bytes
  | @AnyPlace.mk _ 0 L => TreeHashInput .leaf (LeafNodeHashInput L.index (t.leafNode L))
  | @AnyPlace.mk _ (_ + 1) P => do
    TreeHashInput .parent (ParentNodeHashInput (t.parentNode P) (← treeHash C t P.left) (← treeHash C t P.right))

private theorem struct_cons {a : Option Bytes} {l X} :
    struct (a :: l) = some X ↔ ∃ A L, a = some A ∧ struct l = some L ∧ X = A ++ L := by
  cases a <;> simp [struct, Option.bind_eq_some_iff]
  grind

private theorem eta (t : Tree d) (P : Place d (k + 1)) :
    t.subtree P = .parent (t.parentNode P) (t.subtree P.left) (t.subtree P.right) := by
  unfold Tree.parentNode; split; simp [Tree.subtree, *, Tree.left, Tree.right]

/-- 7.8: the tree hash summarizes the subtree below the node. -/
theorem subtree_eq_of_treeHash {t t' : Tree d} {x : Place d k} {h} (a : treeHash C t x = some h)
    (b : treeHash C t' x = some h) : t.subtree x = t'.subtree x ∨ ∃ y ∈ x.subtree, ∃ X Y,
      hashInput C t y = some X ∧ hashInput C t' y = some Y ∧ X ≠ Y ∧ C.Hash X = C.Hash Y := by
  induction k generalizing h with
  | zero =>
    simp only [treeHash, Option.bind_eq_bind, Option.bind_eq_some_iff] at a b
    obtain ⟨X, a, hX⟩ := a
    obtain ⟨Y, b, hY⟩ := b
    refine (Classical.em (X = Y)).imp (fun e => ?_) fun ne =>
      ⟨_, x.self_mem_subtree, X, Y, a, b, ne, hX.trans hY.symm⟩
    simp only [TreeHashInput, LeafNodeHashInput, struct_cons] at a b
    obtain ⟨_, _, a₁, ⟨_, _, ⟨_, _, a₂, ⟨_, _, a₃, a₄, rfl⟩, rfl⟩, a₅, rfl⟩, rfl⟩ := a
    obtain ⟨_, _, b₁, ⟨_, _, ⟨_, _, b₂, ⟨_, _, b₃, b₄, rfl⟩, rfl⟩, b₅, rfl⟩, rfl⟩ := b
    cases a₁.symm.trans b₁; cases a₂.symm.trans b₂
    simp only [List.append_assoc, List.append_cancel_left_eq] at e
    exact Tree.subtree_ext (fun L hL => by
      obtain rfl : L = x := by simpa [Place.subtree] using hL
      exact (write_append_injective a₃ b₃ e).1) fun _ _ hP => by simp [Place.subtree] at hP
  | succ k ih =>
    simp only [treeHash, Option.bind_eq_bind, Option.bind_eq_some_iff] at a b
    obtain ⟨l, hl, r, hr, X, a, hX⟩ := a
    obtain ⟨l', hl', r', hr', Y, b, hY⟩ := b
    by_cases e : X = Y
    · simp only [TreeHashInput, ParentNodeHashInput, struct_cons] at a b
      obtain ⟨_, _, a₁, ⟨_, _, ⟨_, _, a₂, ⟨_, _, a₃, ⟨_, _, a₄, -, rfl⟩, rfl⟩, rfl⟩, -, rfl⟩, rfl⟩ := a
      obtain ⟨_, _, b₁, ⟨_, _, ⟨_, _, b₂, ⟨_, _, b₃, ⟨_, _, b₄, -, rfl⟩, rfl⟩, rfl⟩, -, rfl⟩, rfl⟩ := b
      cases a₁.symm.trans b₁
      simp only [List.append_assoc, List.append_cancel_left_eq] at e
      obtain ⟨node, e⟩ := write_append_injective a₂ b₂ e
      obtain ⟨left, e⟩ := write_append_injective a₃ b₃ e
      obtain ⟨right, -⟩ := write_append_injective a₄ b₄ e
      cases Vector.toList_inj.1 left; cases Vector.toList_inj.1 right
      rcases ih hl hl' with left | ⟨y, hy, c⟩
      · exact (ih hr hr').imp (fun right => by rw [eta, eta t', node, left, right])
          fun ⟨y, hy, c⟩ => ⟨y, by simp [Place.subtree, hy], c⟩
      · exact .inr ⟨y, by simp [Place.subtree, hy], c⟩
    · exact .inr ⟨_, x.self_mem_subtree, X, Y, by simp [hashInput, hl, hr, a], by simp [hashInput, hl', hr', b], e,
        hX.trans hY.symm⟩

end Standards.Rfc9420
