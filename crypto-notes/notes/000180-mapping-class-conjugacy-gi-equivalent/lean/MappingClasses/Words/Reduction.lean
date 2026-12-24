import MappingClasses.Words.Operations

/-!
# Free reduction of a compressed word

A compressed word can be freely reduced in polynomial time, by Lohrey's algorithm. We reduce the words of the rules one
after another. What cancels in a product `u v` of reduced words is the longest common prefix of `u⁻¹` and `v`. What
remains is a prefix of `u` followed by a suffix of `v`, which adds only `1` to the cost.
-/

noncomputable section

namespace MappingClasses

open Complexity

variable {α : Type*} {e : α → Tree} {β : Type}

open Classical in
/-- Deleting factors `[x, inv x]` as long as there are any. -/
def freelyReduce (inv : β → β) : List β → List β
  | [] => []
  | x :: l => if (freelyReduce inv l).head? = some (inv x) then (freelyReduce inv l).tail else x :: freelyReduce inv l

section
variable {inv : β → β}

theorem isChain_freelyReduce (inv : β → β) (l : List β) : (freelyReduce inv l).IsChain fun x y => y ≠ inv x := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [freelyReduce]
    generalize freelyReduce inv l = r at ih
    cases ih <;> split_ifs <;> simp_all

/-- In the product of two reduced words, the end of one cancels against the beginning of the other as far as it can. -/
theorem freelyReduce_append (involutive : Function.Involutive inv) (u v : List β) : ∃ p c q,
    freelyReduce inv u = p ++ c ∧ freelyReduce inv v = c.reverse.map inv ++ q ∧ freelyReduce inv (u ++ v) = p ++ q := by
  induction u with
  | nil => exact ⟨[], [], _, rfl, rfl, rfl⟩
  | cons x u ih =>
    obtain ⟨p, c, q, hu, hv, huv⟩ := ih
    have reduced := isChain_freelyReduce inv v
    rw [hv] at reduced ⊢
    rw [List.cons_append, freelyReduce, freelyReduce, hu, huv]
    obtain _ | ⟨y, p⟩ := p
    · by_cases left : c.head? = some (inv x)
      · obtain ⟨c, rfl⟩ := List.head?_eq_some_iff.1 left
        have : q.head? ≠ some (inv x) := fun h => by
          obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.1 h
          simp [involutive x, List.isChain_append] at reduced
        exact ⟨[], c, x :: q, by simp [involutive x, this]⟩
      by_cases right : q.head? = some (inv x)
      · obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.1 right
        exact ⟨[], x :: c, q, by simp [left]⟩
      · exact ⟨[x], c, q, by simp [left, right]⟩
    · by_cases h : y = inv x
      exacts [⟨p, c, q, by simp [h]⟩, ⟨x :: y :: p, c, q, by simp [h]⟩]

theorem commonPrefixLength_append (c u v : List β) (differ : ∀ x ∈ u.head?, x ∉ v.head?) :
    commonPrefixLength (c ++ u) (c ++ v) = c.length := by
  induction c with
  | nil => cases u <;> cases v <;> simp_all [commonPrefixLength, eq_comm]
  | cons x c ih => simp [commonPrefixLength, ih]

end

/-- The free reduction of a word. -/
def Word.reduce (w : Word β) (inv : β → β) : Word β := ⟨freelyReduce inv w.toList⟩

@[simp] theorem Word.toList_reduce (w : Word β) (inv : β → β) : (w.reduce inv).toList = freelyReduce inv w.toList := rfl

/-- **Lohrey's theorem.** A compressed word can be freely reduced in polynomial time. -/
theorem Word.ptime_reduce [Coded β] {w : α → Word β} {inv : α → β → β} (involutive : ∀ a, Function.Involutive (inv a))
    (hw : PTime e w) (hinv : PTime (Complexity.ext e fun _ => β) fun x => inv x.1 x.2) :
    PTime e fun a => (w a).reduce (inv a) := by
  have small := smallIf_normalForm (fun a u => {freelyReduce (inv a) u}) (ptime_cost hw).succ.pbound hw
    (fun a u short factor => (w a).cheap.factors (Nat.le_succ _) (by
      obtain _ | ⟨x, _ | _⟩ := u <;> simp_all [freelyReduce]))
    fun a u v _ n S cheap hu hv => by
      obtain ⟨p, c, q, left, right, eq⟩ := freelyReduce_append (involutive a) u v
      have : Cheap n (insert p (insert q S)) := cheap.factors le_rfl <| by
        rintro x (rfl | rfl | h)
        exacts [⟨_, hu rfl, left ▸ (List.prefix_append ..).isInfix⟩,
          ⟨_, hv rfl, right ▸ (List.suffix_append ..).isInfix⟩, ⟨x, h, List.infix_refl x⟩]
      exact eq ▸ (this.append (.inl rfl) (.inr (.inl rfl))).mono (by omega) fun _ => Or.imp_right (.inr ∘ .inr)
  refine ptime_recursion (fun a u => mk (freelyReduce (inv a) u))
    (fun a x y => x.2.take (x.2.length - (x.2.reverse.map (inv a)).commonPrefixLength y.2) ++
      y.2.drop ((x.2.reverse.map (inv a)).commonPrefixLength y.2)) (fun a u v _ _ _ => Word.ext ?_) small
    (fun a u h => ⟨u, h, rfl⟩) hw (.const (mk [])) ((ptime_mk (.cons .var .nil)).congr (by simp [freelyReduce]))
    (by polytime)
  obtain ⟨p, c, q, left, right, eq⟩ := freelyReduce_append (involutive a) u v
  have reduced := eq ▸ isChain_freelyReduce (inv a) (u ++ v)
  have := commonPrefixLength_append (c.map (inv a)).reverse (p.map (inv a)).reverse q (by
    have := (List.isChain_append.1 reduced).2.2
    simp at this ⊢
    grind)
  simp [left, right, eq, this]

end MappingClasses
