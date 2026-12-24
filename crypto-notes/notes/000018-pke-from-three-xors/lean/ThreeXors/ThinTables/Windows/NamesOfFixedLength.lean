import Mathlib
import Foundations.Extra

/-! # Giving objects different names

The reductions give each of their products a name of its own, that is, one chunk for each region. The paper gets such
names by counting (Lemma 18.5). Here they are built explicitly. A `Naming` is an injection into the words of one length
over the alphabet H of chunks, and namings are combined for subtypes, pairs, sums, options, tuples and short lists.
After padding, a word is a name (`toNames`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

/-- An injection of `α` into the words over `H` of length `l`. -/
structure Naming (α H : Type) (l : ℕ) : Type where
  /-- The word assigned to an element. -/
  f : α → List H
  inj : Function.Injective f
  length : ∀ a, (f a).length = l

namespace Naming

variable {α β H : Type} {l l' k : ℕ}

/-- The naming by one-letter words. -/
def ofEmbedding (e : α ↪ H) : Naming α H 1 where
  f a := [e a]
  inj _ _ h := e.injective (List.head_eq_of_cons_eq h)
  length _ := rfl

/-- The naming by the empty word. -/
def ofSubsingleton [Subsingleton α] : Naming α H 0 where
  f _ := []
  inj _ _ _ := Subsingleton.elim ..
  length _ := rfl

/-- Each element receives the word of its image under an injective map. -/
def comap (c : Naming α H l) (e : β ↪ α) : Naming β H l where
  f b := c.f (e b)
  inj := c.inj.comp e.injective
  length _ := c.length _

/-- The naming restricted to a subtype. -/
def subtype (c : Naming α H l) (p : α → Prop) : Naming {a // p a} H l := c.comap (.subtype p)

/-- Each word is padded to length `k` with the letter `h`. -/
def pad (c : Naming α H l) (h : H) (hl : l ≤ k) : Naming α H k where
  f a := c.f a ++ List.replicate (k - l) h
  inj _ _ e := c.inj (List.append_cancel_right e)
  length a := by simp [c.length, hl]

/-- A pair is named by concatenating the words of its two components. -/
def prod (c : Naming α H l) (c' : Naming β H l') : Naming (α × β) H (l + l') where
  f x := c.f x.1 ++ c'.f x.2
  inj x y e :=
    have ⟨e₁, e₂⟩ := List.append_inj e ((c.length _).trans (c.length _).symm)
    Prod.ext (c.inj e₁) (c'.inj e₂)
  length x := by simp [c.length, c'.length]

/-- A tag marking the summand, followed by the padded word. -/
def sum (tag : Bool ↪ H) (c : Naming α H l) (c' : Naming β H l') : Naming (α ⊕ β) H (max l l' + 1) where
  f
    | .inl a => tag false :: (c.pad (tag false) (le_max_left l l')).f a
    | .inr b => tag true :: (c'.pad (tag false) (le_max_right l l')).f b
  inj
    | .inl _, .inl _, e => congrArg _ (inj _ (List.tail_eq_of_cons_eq e))
    | .inr _, .inr _, e => congrArg _ (inj _ (List.tail_eq_of_cons_eq e))
    | .inl _, .inr _, e => nomatch tag.injective (List.head_eq_of_cons_eq e)
    | .inr _, .inl _, e => nomatch tag.injective (List.head_eq_of_cons_eq e)
  length
    | .inl _ => congrArg (· + 1) (length ..)
    | .inr _ => congrArg (· + 1) (length ..)

/-- A tag recording whether an element is present, followed by its word. -/
def option (tag : Bool ↪ H) (c : Naming α H l) : Naming (Option α) H (l + 1) :=
  ((sum tag c (ofSubsingleton (α := Unit))).comap (Equiv.optionEquivSumPUnit α).toEmbedding).pad (tag false) (by simp)

/-- A tuple is named by concatenating the words of its entries. -/
def pi (c : Naming α H l) (m : ℕ) : Naming (Fin m → α) H (m * l) where
  f x := (List.ofFn fun i => c.f (x i)).flatten
  inj x y e := by
    have := List.ofFn_injective <| (List.eq_iff_flatten_eq ..).2
      ⟨e, by simp [List.map_ofFn, Function.comp_def, c.length]⟩
    exact funext fun i => c.inj (congrFun this i)
  length x := by simp [List.length_flatten, List.map_ofFn, Function.comp_def, c.length]

/-- The first `m` entries determine a list of length at most `m`. -/
def entries (α : Type) (m : ℕ) : {w : List α // w.length ≤ m} ↪ (Fin m → Option α) where
  toFun w i := w.1[i.1]?
  inj' w w' e := Subtype.ext <| List.ext_getElem? fun i => by
    rcases Nat.lt_or_ge i m with hi | hi
    · exact congrFun e ⟨i, hi⟩
    · rw [List.getElem?_eq_none (w.2.trans hi), List.getElem?_eq_none (w'.2.trans hi)]

/-- The naming of lists of length at most `m`. -/
def list (tag : Bool ↪ H) (c : Naming α H l) (m : ℕ) : Naming {w : List α // w.length ≤ m} H (m * (l + 1)) :=
  ((c.option tag).pi m).comap (entries α m)

/-- The word padded with `h`, viewed as a function on a `k`-element index set. -/
def toName {A : Type} (c : Naming α H l) (e : A ≃ Fin k) (h : H) (a : α) (j : A) : H := (c.f a).getD (e j) h

/-- Different objects get different names, if the words are no longer than the names. -/
theorem toName_injective {A : Type} (c : Naming α H l) (e : A ≃ Fin k) (h : H) (hl : l ≤ k) :
    Function.Injective (c.toName e h) := fun a a' eq =>
  c.inj <| List.ext_getElem ((c.length a).trans (c.length a').symm) fun i hi hi' => by
    have := congrFun eq (e.symm ⟨i, (hi.trans_eq (c.length a)).trans_le hl⟩)
    simpa [toName, hi, hi'] using this

/-- The embedding that sends an element to its name. -/
def toNames {A : Type} (c : Naming α H l) (e : A ≃ Fin k) (h : H) (hl : l ≤ k) : α ↪ (A → H) :=
  ⟨c.toName e h, c.toName_injective e h hl⟩

/-- The word listing the values of a function on `Fin l`. -/
def ofFun (e : α ↪ (Fin l → H)) : Naming α H l where
  f a := List.ofFn (e a)
  inj := List.ofFn_injective.comp e.injective
  length _ := List.length_ofFn

/-- A form of Lemma 18.5: at most |H|^l objects can be named by words of length l. -/
theorem nonempty_of_card_le [Fintype α] [Fintype H] (h : Fintype.card α ≤ Fintype.card H ^ l) :
    Nonempty (Naming α H l) :=
  (Function.Embedding.nonempty_of_card_le (by simpa using h)).map ofFun

end Naming

end Pke.IndependentFactors
