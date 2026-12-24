import Foundations.PolyTime.Calculus.Term

/-! Trees are linearly ordered by comparing their preorder words. Both equality and this order are decidable
in polynomial time. -/

noncomputable section

namespace Pke.Unif

universe u v

/-- The bit string that a tree gives when it is read in preorder. -/
def Tree.word : Tree → List Bool
  | .nil => [false]
  | .node l r => true :: (l.word ++ r.word)

theorem Tree.length_word (x : Tree) : x.word.length = x.size := by
  induction x with
  | nil => rfl
  | node l r hl hr => simp [word, size, hl, hr]

/-- The preorder words are prefix-free: none of them is a proper prefix of another one. -/
theorem Tree.word_append_inj {x y : Tree} {u v : List Bool} (h : x.word ++ u = y.word ++ v) : x = y ∧ u = v := by
  induction x generalizing y u v with
  | nil => cases y <;> simp_all [word]
  | node l r hl hr =>
    cases y with
    | nil => simp [word] at h
    | node l' r' =>
      simp only [word, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := hl h
      obtain ⟨rfl, h''⟩ := hr h'
      exact ⟨rfl, h''⟩

theorem Tree.word_injective : Function.Injective Tree.word := fun _ _ h =>
  (Tree.word_append_inj (u := []) (v := []) (by simpa using h)).1

instance : LinearOrder Tree := LinearOrder.lift' Tree.word Tree.word_injective

variable {α : Type u} {e f g : α → Tree}

/-- A single step of the traversal in preorder. The state consists of the trees not yet read and of the letters
already written, in reverse order. -/
def Tree.visit : List Tree × List Bool → List Tree × List Bool
  | ([], w) => ([], w)
  | (.nil :: s, w) => (s, false :: w)
  | (.node l r :: s, w) => (l :: r :: s, true :: w)

theorem PTree.word (h : PTree e f) : PTree e fun a => .ofBits (f a).word := by
  let code (s : List Tree × List Bool) : Tree := .node (.ofList s.1) (.ofBits s.2)
  have rest : PTree code fun s => .ofList s.1 := PTree.self.fst
  have acc : PTree code fun s => .ofList (s.2.map .ofBool) := PTree.self.snd
  have step := rest.fst.cond
    ((rest.fst.fst.node (rest.fst.snd.node rest.snd)).node ((PTree.const (.ofBool true)).node acc))
    (rest.snd.node ((PTree.const (.ofBool false)).node acc))
  have start : PTree e fun a => code ([f a], []) := (h.node (.const .nil)).node (.const .nil)
  refine (PTree.while (code := code) (live := fun s => .ofList s.1)
    (val := fun s => .ofBits (s.2.reverse ++ s.1.flatMap Tree.word)) (next := Tree.visit)
    (Φ := fun s => (code s).size + 5 * (s.1.flatMap Tree.word).length) (x := fun a => ([f a], [])) start
    ((start.size.add ((PBound.const 5).mul h.size)).of_le fun a => by simp [Tree.length_word])
    (fun _ => Nat.le_add_right ..) rest ((step.pull Subtype.val .self).congr ?_) ?_
    ((acc.reverse.pull Subtype.val .self).congr ?_)).congr fun a => by simp
  · rintro ⟨⟨_ | ⟨_ | _, _⟩, _⟩, h⟩
    exacts [absurd rfl h, rfl, rfl]
  · rintro ⟨_ | ⟨_ | _, _⟩, _⟩ h
    · exact absurd rfl h
    all_goals
      refine ⟨?_, by simp [Tree.visit, Tree.word]⟩
      simp [code, Tree.visit, Tree.word, Tree.ofBits, Tree.ofList, Tree.ofBool, Tree.size]
      omega
  · rintro ⟨⟨_ | _, _⟩, h⟩
    exacts [by simp [Tree.ofBits], nomatch h]

/-- Lexicographic comparison of bit strings, carried out by removing the leading letters that both share. -/
theorem PTree.bits_le {u v : α → List Bool} (hu : PTree e fun a => .ofBits (u a))
    (hv : PTree e fun a => .ofBits (v a)) : PTree e fun a => .ofBool (decide (u a ≤ v a)) := by
  let code (s : List Bool × List Bool) : Tree := .node (.ofBits s.1) (.ofBits s.2)
  have left : PTree code fun s => .ofBits s.1 := PTree.self.fst
  have right : PTree code fun s => .ofBits s.2 := PTree.self.snd
  have yes : PTree code fun _ => .ofBool true := .const _
  have no : PTree code fun _ => .ofBool false := .const _
  have cons_le (a b : Bool) (u v : List Bool) : a :: u ≤ b :: v ↔ a < b ∨ a = b ∧ u ≤ v := by
    simp only [le_iff_lt_or_eq, List.cons_lt_cons_iff, List.cons.injEq, and_or_left, or_assoc]
  refine PTree.while (code := code) (val := fun s => .ofBool (decide (s.1 ≤ s.2)))
    (next := fun s => (s.1.tail, s.2.tail)) (Φ := fun s => (code s).size) (x := fun a => (u a, v a)) (hu.node hv)
    (hu.node hv).size (fun _ => le_rfl)
    (left.cond (right.cond (left.fst.cond right.fst (right.fst.cond no yes)) no) no)
    (((left.snd.node right.snd).pull Subtype.val .self).congr ?_) ?_
    (((left.cond (right.cond right.fst no) yes).pull Subtype.val .self).congr ?_)
  · rintro ⟨⟨_ | _, _ | _⟩, _⟩ <;> rfl
  · rintro ⟨_ | ⟨_ | _, u⟩, _ | ⟨_ | _, v⟩⟩ h
    all_goals first
      | exact absurd rfl h
      | exact ⟨by simp [code, Tree.ofBits, Tree.ofList, Tree.size]; omega,
          congrArg _ (decide_eq_decide.2 (by simp [cons_le]))⟩
  · rintro ⟨⟨_ | ⟨_ | _, u⟩, _ | ⟨_ | _, v⟩⟩, h⟩
    all_goals first
      | cases h; done
      | simp [cons_le, Tree.ofBits, Tree.ofList, Tree.ofBool, Tree.cond, Tree.fst]

theorem PTree.le (hf : PTree e f) (hg : PTree e g) : PTree e fun a => .ofBool (decide (f a ≤ g a)) :=
  (hf.word.bits_le hg.word).congr fun _ => congrArg _ (decide_eq_decide.2 .rfl)

theorem PTree.eq (hf : PTree e f) (hg : PTree e g) : PTree e fun a => .ofBool (decide (f a = g a)) :=
  ((hf.le hg).cond (hg.le hf) (.const .nil)).congr fun a => by
    rw [decide_eq_decide.2 (le_antisymm_iff (a := f a)), Bool.decide_and]
    cases decide (f a ≤ g a) <;> rfl

end Pke.Unif
