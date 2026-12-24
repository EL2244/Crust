import MappingClasses.Words.Defs

/-!
# The cost of a set of words

A single operation on compressed words lengthens their codes at most polynomially, but that does not control a loop.
What grows only additively is the cost of building all the words of the loop together, when cutting is free.

This file defines that cost and bounds it for products, powers and substitutions. `Words.Size` shows that a word of
polynomial cost has a code of polynomial length.
-/

noncomputable section

namespace MappingClasses

open Complexity

variable {β γ : Type} [Coded β] [Coded γ]

/-- All the words in `S` can be built at a total cost of `n`. A letter costs the length of its code, a product of two
words that are already there costs `1`, and factors are free. -/
inductive Cheap : ℕ → Set (List β) → Prop
  | nil : Cheap 0 {[]}
  | letter {n S} (x : β) : Cheap n S → Cheap (n + codeLength x) (insert [x] S)
  | append {n S u v} : Cheap n S → u ∈ S → v ∈ S → Cheap (n + 1) (insert (u ++ v) S)
  | factors {n m S S'} : Cheap n S → n ≤ m → (∀ u ∈ S', ∃ v ∈ S, u <:+: v) → Cheap m S'

namespace Cheap

variable {n m : ℕ} {S S' : Set (List β)} {u v : List β}

theorem mono (h : Cheap n S) (le : n ≤ m) (sub : S' ⊆ S) : Cheap m S' :=
  h.factors le fun u hu => ⟨u, sub hu, List.infix_refl u⟩

/-- Costs add up. -/
theorem union (h : Cheap n S) (h' : Cheap m S') : Cheap (n + m) (S ∪ S') := by
  induction h with
  | nil =>
    rw [Nat.zero_add]
    induction h' with
    | nil => exact nil.mono le_rfl (by simp)
    | letter x _ ih => exact (ih.letter x).mono le_rfl fun _ => or_left_comm.1
    | append _ hu hv ih => exact (ih.append (.inr hu) (.inr hv)).mono le_rfl fun _ => or_left_comm.1
    | factors _ le sub ih =>
      exact ih.factors le fun u hu =>
        hu.elim (fun h => ⟨u, .inl h, List.infix_refl u⟩) fun h => (sub u h).imp fun _ => .imp_left .inr
  | letter x _ ih => exact (ih.letter x).mono (by omega) fun _ => or_assoc.1
  | append _ hu hv ih => exact (ih.append (.inl hu) (.inl hv)).mono (by omega) fun _ => or_assoc.1
  | factors _ le sub ih =>
    exact ih.factors (by omega) fun u hu =>
      hu.elim (fun h => (sub u h).imp fun _ => .imp_left .inl) fun h => ⟨u, .inr h, List.infix_refl u⟩

/-- A product of factors of words that are already there costs `1` for each factor. -/
theorem flatten (h : Cheap n S) (l : List (List β)) (hl : ∀ u ∈ l, ∃ v ∈ S, u <:+: v) :
    Cheap (n + l.length) (insert l.flatten S) := by
  induction l with
  | nil => exact (h.union nil).mono le_rfl fun _ => Or.symm
  | cons u l ih =>
    obtain ⟨⟨v, mem, factor⟩, hl⟩ := List.forall_mem_cons.1 hl
    have : Cheap _ (insert u (insert l.flatten S)) := (ih hl).factors le_rfl fun x hx =>
      hx.elim (fun eq => ⟨v, .inr mem, eq ▸ factor⟩) fun h => ⟨x, h, List.infix_refl x⟩
    exact (this.append (.inl rfl) (.inr (.inl rfl))).mono le_rfl fun _ => Or.imp_right (.inr ∘ .inr)

/-- A power costs the logarithm of its exponent. -/
theorem pow (h : Cheap n S) (hu : u ∈ S) {k H : ℕ} (hk : k ≤ 2 ^ H) :
    Cheap (n + H) (insert (List.replicate k u).flatten S) := by
  have add (i j) :
      (List.replicate i u).flatten ++ (List.replicate j u).flatten = (List.replicate (i + j) u).flatten := by
    rw [← List.flatten_append, List.replicate_append_replicate]
  induction H generalizing k with
  | zero =>
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [h.flatten [] (by simp), h.mono le_rfl (by simpa [Set.subset_def] using hu)]
  | succ H ih =>
    refine ((ih le_rfl).append (.inl rfl) (.inl rfl)).factors le_rfl ?_
    rintro x (rfl | hx)
    · exact ⟨_, .inl rfl, List.IsPrefix.isInfix ⟨(List.replicate (2 ^ H + 2 ^ H - k) u).flatten, by
        rw [add, add, Nat.add_sub_cancel' (by omega)]⟩⟩
    · exact ⟨x, .inr (.inr hx), List.infix_refl x⟩

theorem reverse (h : Cheap n S) : Cheap n (List.reverse '' S) := by
  induction h with
  | nil => simpa using nil
  | letter x _ ih => simpa [Set.image_insert_eq] using ih.letter x
  | append _ hu hv ih => simpa [Set.image_insert_eq] using ih.append ⟨_, hv, rfl⟩ ⟨_, hu, rfl⟩
  | factors _ le sub ih =>
    refine ih.factors le ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, factor⟩ := sub u hu
    exact ⟨_, ⟨v, hv, rfl⟩, factor.reverse⟩

/-- Substituting words of `R` for the letters in the words of `S`. -/
theorem flatMap {R : Set (List γ)} (h : Cheap n S) (hR : Cheap m R) {f : β → List γ} (hf : ∀ x, f x ∈ R) :
    Cheap (m + n) (R ∪ List.flatMap f '' S) := by
  induction h with
  | nil => simpa using hR.union nil
  | letter x _ ih =>
    refine ih.mono (by omega) ?_
    rintro _ (h | ⟨u, rfl | h, rfl⟩)
    exacts [.inl h, .inl (by simpa using hf x), .inr ⟨u, h, rfl⟩]
  | append _ hu hv ih =>
    rw [Set.image_insert_eq, List.flatMap_append]
    exact (ih.append (.inr ⟨_, hu, rfl⟩) (.inr ⟨_, hv, rfl⟩)).mono le_rfl fun _ => or_left_comm.1
  | factors _ le sub ih =>
    refine ih.factors (by omega) ?_
    rintro x (h | ⟨u, hu, rfl⟩)
    · exact ⟨x, .inl h, List.infix_refl x⟩
    · obtain ⟨v, hv, factor⟩ := sub u hu
      exact ⟨_, .inr ⟨v, hv, rfl⟩, factor.flatMap f⟩

/-- The length of a word is at most exponential in its cost. -/
theorem length_le (h : Cheap n S) (hu : u ∈ S) : u.length ≤ 2 ^ n := by
  induction h generalizing u with
  | nil => simp_all
  | letter x _ ih =>
    obtain rfl | hu := hu
    exacts [Nat.one_le_two_pow, (ih hu).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))]
  | append _ h h' ih =>
    obtain rfl | hu := hu
    · have := ih h; have := ih h'; simp; omega
    · have := ih hu; omega
  | factors _ le sub ih =>
    obtain ⟨v, hv, factor⟩ := sub u hu
    exact factor.length_le.trans ((ih hv).trans (Nat.pow_le_pow_right Nat.two_pos le))

end Cheap

end MappingClasses
