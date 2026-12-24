import Shared.Complexity.PolyTime.Calculus.List

/-! Parsing a string into the trees of whose preorder words it is composed. -/

noncomputable section

namespace Complexity

universe u

/-- The trees of whose preorder words a string is composed, listed along the right spine. -/
def Tree.parse : List Bool → Tree
  | [] => .nil
  | false :: s => .node .nil (parse s)
  | true :: s => .node (.node (parse s).fst (parse s).snd.fst) (parse s).snd.snd

theorem Tree.parse_word_append (x : Tree) (s : List Bool) : parse (x.word ++ s) = .node x (parse s) := by
  induction x generalizing s with
  | nil => rfl
  | node l r hl hr => simp [word, parse, hl, hr, fst, snd]

theorem Tree.size_parse_le (s : List Bool) : (parse s).size ≤ 4 * s.length + 1 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · simp only [parse, size, List.length_cons]
      omega
    · rw [parse]
      generalize parse s = x at ih
      rcases x with _ | ⟨l, _ | ⟨m, r⟩⟩ <;> simp only [fst, snd, size, List.length_cons] at ih ⊢ <;> omega

variable {α : Type u} {e : α → Tree}

theorem PTree.parse {s : α → List Bool} (hs : PTime e s) : PTree e fun a => .parse (s a) := by
  have stack : PTree (ext (ext e fun _ => Tree) fun _ => Bool) fun p => p.1.2 := PTime.var.weaken
  refine PTime.listRec (σ := fun _ => Tree.parse)
    (f := fun _ b x => bif b then .node (.node x.fst x.snd.fst) x.snd.snd else .node .nil x)
    (fun _ b _ => by cases b <;> rfl) hs (.const _)
    (.cond .var ((stack.fst.node stack.snd.fst).node stack.snd.snd) ((PTree.const _).node stack))
    ((((PBound.const 4).mul hs.length.pbound)).add (.const 1)) fun a t ht => (Tree.size_parse_le t).trans ?_
  have := ht.length_le
  omega

end Complexity
