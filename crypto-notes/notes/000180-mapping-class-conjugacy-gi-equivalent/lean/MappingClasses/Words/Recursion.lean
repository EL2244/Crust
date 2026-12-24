import MappingClasses.Words.Size

/-!
# Recursion on a compressed word

A recursion that splits a word in two can follow the rules of its program, and so takes only polynomially many steps. It
remains to see that the intermediate results are short. If they are themselves words, this follows by adding up costs.
-/

noncomputable section

namespace MappingClasses

open Complexity

open StraightLine

variable {α : Type*} {e : α → Tree} {β γ : Type} [Coded β] [Coded γ] {M : α → Type} [∀ a, Coded (M a)]

namespace Word

variable {w : α → Word β}

/-- **Divide and conquer.** A function of a word can be computed if its value on a product follows from the two factors
and its values on them, and if its values on the factors of the word are short. -/
theorem ptime_recursion (F : ∀ a, List β → M a) (join : ∀ a, Word β × M a → Word β × M a → M a)
    (append : ∀ a u v, u ≠ [] → v ≠ [] → u ++ v <:+: (w a).toList → F a (u ++ v) = join a (⟨u⟩, F a u) (⟨v⟩, F a v))
    {P : ∀ a, M a → Prop} (small : SmallIf e P) (factor : ∀ a u, u <:+: (w a).toList → P a (F a u))
    (hw : PTime e w) (nil : PTime e fun a => F a []) (letter : PTime (ext e fun _ => β) fun p => F p.1 [p.2])
    (hjoin : PTime (ext e fun a => (Word β × M a) × Word β × M a) fun p => join p.1 p.2.1 p.2.2) :
    PTime e fun a => F a (w a).toList := by
  refine (ptime_fold (fun a u => (Word.mk u, F a u))
    (fun a x y => if x.1 = ⟨[]⟩ then y else if y.1 = ⟨[]⟩ then x else (x.1 ++ y.1, join a x y)) (fun a u v h => ?_)
    ((smallIf_isInfix hw).prod small) (fun a u h => ?_) (ptime_program hw) ((PTime.const (mk [])).pair nil)
    (.pair (by polytime) letter) (by polytime)).snd.congr (by simp)
  · by_cases hu : u = []; · simp [hu]
    by_cases hv : v = []; · simp [hu, hv]
    simp [hu, hv, append a u v hu hv (by simpa using h), Word.ext_iff]
  · rw [word_program] at h
    exact ⟨h, factor a u h⟩

/-- **Normal forms are short.** Let each word `u` have a set `N u` of normal forms. If those of a product can be built
from those of its two factors at a polynomial cost, then they are short for all factors of a compressed word. -/
theorem smallIf_normalForm (N : α → List β → Set (List γ)) {K : α → ℕ} (hK : PBound e K) (hw : PTime e w)
    (letter : ∀ a u, u.length ≤ 1 → u <:+: (w a).toList → Cheap (K a) (N a u))
    (append : ∀ a u v, u ++ v <:+: (w a).toList → ∀ n S, Cheap n S → N a u ⊆ S → N a v ⊆ S →
      Cheap (n + K a) (N a (u ++ v) ∪ S)) :
    SmallIf e fun a (x : Word γ) => ∃ u, u <:+: (w a).toList ∧ x.toList ∈ N a u := by
  obtain ⟨b, hb, few⟩ := smallIf_image (smallIf_isInfix hw) (fun _ u => u.parts) (by polytime)
  refine (smallIf_cheap (hb.mul hK)).mono fun a x ⟨u, factor, mem⟩ => ?_
  refine (cheap_of_parts ⟨u⟩ (N a) (fun _ => K a)
    (fun _ h short => letter a _ short ((isInfix_of_mem_parts h).trans factor))
    fun _ _ h => append a _ _ ((isInfix_of_mem_parts h).trans factor)).mono ?_ (by simpa using mem)
  rw [List.map_const', List.sum_replicate_nat]
  exact Nat.mul_le_mul_right _ ((length_lt_size_enc _).le.trans (few a _ ⟨⟨u⟩, factor, rfl⟩))

end Word

end MappingClasses
