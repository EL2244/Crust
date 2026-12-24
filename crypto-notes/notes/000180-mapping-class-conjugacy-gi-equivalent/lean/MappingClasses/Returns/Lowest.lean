import MappingClasses.Words.Operations
import MappingClasses.Words.Recursion

/-!
# The lowest occurrence of a letter

Let each letter of a word be a step up or down. The lowest occurrence of a given letter in a product is the lowest in
one of the two factors, so it can be found in a compressed word by going through the rules of its program.
-/

noncomputable section

namespace MappingClasses

open Complexity

namespace Word

variable (f : ℕ → ℤ) (x : ℕ)

/-- The height that is reached after `i` letters, if each letter `y` is a step of size `f y`. -/
def height (w : Word ℕ) (i : ℕ) : ℤ := (w.take i).sum f

/-- `i` is the first of the lowest places at which `x` occurs in `w`, or the length of `w` if `x` does not occur. -/
structure IsLowest (w : Word ℕ) (i : ℕ) : Prop where
  le : i ≤ w.toList.length
  occurs : i < w.toList.length → w.toList[i]? = some x
  least : ∀ j, w.toList[j]? = some x →
    i < w.toList.length ∧ w.height f i ≤ w.height f j ∧ (w.height f i = w.height f j → i ≤ j)

/-- The lowest occurrence in `u ++ v`, given the lowest occurrences `i` in `u` and `j` in `v`. -/
def lower (u : Word ℕ) (i : ℕ) (v : Word ℕ) (j : ℕ) : ℕ :=
  if i < u.length ∧ (j < v.length → u.height f i ≤ u.sum f + v.height f j) then i else u.length + j

variable {f x} {u v w : Word ℕ} {i j : ℕ}

theorem height_succ (h : w.toList[i]? = some x) : w.height f (i + 1) = w.height f i + f x := by
  simp [height, sum, List.take_add_one, h]

theorem height_take (h : i ≤ j) : (w.take j).height f i = w.height f i := by
  simp only [height, sum, toList_take, List.take_take, Nat.min_eq_left h]

theorem IsLowest.unique (h : IsLowest f x w i) (h' : IsLowest f x w j) : i = j := by
  have := fun lt => h.least j (h'.occurs lt)
  have := fun lt => h'.least i (h.occurs lt)
  have := h.le
  have := h'.le
  omega

/-- The lowest occurrence in a product is the lower of those in the factors. -/
theorem IsLowest.append (h : IsLowest f x u i) (h' : IsLowest f x v j) : IsLowest f x (u ++ v) (lower f u i v j) := by
  have left {k} (hk : k < u.toList.length) :
      (u ++ v).toList[k]? = u.toList[k]? ∧ (u ++ v).height f k = u.height f k := by
    simp only [height, sum, toList_take, toList_append, List.getElem?_append_left hk,
      List.take_append_of_le_length hk.le, and_self]
  have right (k) : (u ++ v).toList[u.toList.length + k]? = v.toList[k]? ∧
      (u ++ v).height f (u.toList.length + k) = u.sum f + v.height f k := by
    simp only [height, sum, toList_take, toList_append, List.take_length_add_append]
    simp [List.getElem?_append_right]
  have total : (u ++ v).toList.length = u.toList.length + v.toList.length := by simp
  have split (k) : k < u.toList.length ∨ ∃ l, k = u.toList.length + l :=
    (lt_or_ge _ _).imp_right Nat.exists_eq_add_of_le
  have := h'.le
  unfold lower
  split_ifs with first <;> simp only [length] at first ⊢
  · refine ⟨by omega, fun _ => (left first.1).1.trans (h.occurs first.1), fun k hk => ?_⟩
    rw [(left first.1).2]
    obtain lt | ⟨k, rfl⟩ := split k
    · have := h.least k ((left lt).1 ▸ hk)
      rw [(left lt).2]
      omega
    · have := h'.least k ((right k).1 ▸ hk)
      rw [(right k).2]
      omega
  · refine ⟨by omega, fun _ => (right j).1.trans (h'.occurs (by omega)), fun k hk => ?_⟩
    rw [(right j).2]
    obtain lt | ⟨k, rfl⟩ := split k
    · have := h.least k ((left lt).1 ▸ hk)
      rw [(left lt).2]
      omega
    · have := h'.least k ((right k).1 ▸ hk)
      rw [(right k).2]
      omega

theorem isLowest_nil : IsLowest f x ⟨[]⟩ 0 := ⟨le_rfl, by simp, by simp⟩

theorem isLowest_singleton (y : ℕ) : IsLowest f x ⟨[y]⟩ (if y = x then 0 else 1) := by
  split_ifs with h <;> refine ⟨by simp, by simp [h], ?_⟩ <;> rintro (_ | j) <;> simp [h]

variable (f x)

theorem exists_isLowest (l : List ℕ) : ∃ i, IsLowest f x ⟨l⟩ i := by
  induction l with
  | nil => exact ⟨_, isLowest_nil⟩
  | cons y l ih => exact ⟨_, (isLowest_singleton y).append ih.choose_spec⟩

/-- The lowest place at which `x` occurs in `w`. -/
@[irreducible] def lowest (w : Word ℕ) : ℕ := (exists_isLowest f x w.toList).choose

theorem isLowest_lowest (w : Word ℕ) : IsLowest f x w (w.lowest f x) := by
  unfold lowest
  exact (exists_isLowest f x w.toList).choose_spec

/-- The lowest occurrence in a compressed word can be found in polynomial time. -/
@[ptime] theorem btime_lowest {α : Type} {e : α → Tree} {f : α → ℕ → ℤ} {x : α → ℕ} {w : α → Word ℕ}
    (hf : BTime (Complexity.ext e fun _ => ℕ) fun p => f p.1 p.2) (hx : PTime e x) (hw : PTime e w) :
    BTime e fun a => (w a).lowest (f a) (x a) := by
  have eq {a w i} (h : IsLowest (f a) (x a) w i) : Binary.mk (w.lowest (f a) (x a)) = ⟨i⟩ :=
    congrArg _ ((isLowest_lowest ..).unique h)
  refine ptime_recursion (M := fun _ => Binary ℕ) (fun a l => ⟨lowest (f a) (x a) ⟨l⟩⟩)
    (fun a u v => ⟨lower (f a) u.1 u.2.val v.1 v.2.val⟩)
    (fun a u v _ _ _ => eq ((isLowest_lowest _ _ ⟨u⟩).append (isLowest_lowest _ _ ⟨v⟩))) (.le_binary (btime_length hw))
    (fun a u h => (isLowest_lowest _ _ ⟨u⟩).le.trans h.length_le) hw ?_ ?_ ?_
  · simp only [eq isLowest_nil]
    exact .const _
  · simp only [eq (isLowest_singleton _)]
    polytime
  · polytime

end Word

end MappingClasses
