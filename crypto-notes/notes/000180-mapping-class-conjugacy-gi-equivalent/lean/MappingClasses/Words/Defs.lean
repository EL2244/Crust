import Shared.Complexity.PolyTime

/-!
# Words of exponential length

A `Word` is a list that is written down in compressed form, just as a `Binary ℕ` is a number that is written in binary.
Mathematically it is only a list, and its operations are those of lists. The difference lies in how an algorithm stores
it, which is defined in `Words.Code`. Positions, lengths and exponents are always meant to be in binary.

A *factor* of a word is a subword of consecutive letters. Lean writes `u <:+: w` for this.
-/

noncomputable section

namespace MappingClasses

open Complexity

/-- A list that is to be written as a straight-line program. -/
@[ext] structure Word (β : Type) : Type where
  toList : List β

variable {β γ σ : Type}

open Classical in
/-- The length of the longest common prefix of two lists. -/
def commonPrefixLength : List β → List β → ℕ
  | x :: u, y :: v => if x = y then commonPrefixLength u v + 1 else 0
  | _, _ => 0

/-- What an automaton prints if, on reading `x` in the state `s`, it prints `out s x` and passes to `step s x`. -/
def transduce (step : σ → β → σ) (out : σ → β → List γ) : σ → List β → List γ
  | _, [] => []
  | s, x :: l => out s x ++ transduce step out (step s x) l

namespace Word

instance : Inhabited (Word β) := ⟨⟨[]⟩⟩
instance : Append (Word β) := ⟨fun u v => ⟨u.toList ++ v.toList⟩⟩
instance : DecidableEq (Word β) := Classical.decEq _

variable (w u v : Word β) (k : ℕ)

/-- The number of letters. -/
@[simp] def length : ℕ := w.toList.length
/-- The letter at position `k`, counting from `0`. -/
@[simp] def get? : Option β := w.toList[k]?
/-- The first letter. -/
@[simp] def head? : Option β := w.toList.head?
/-- The number of letters with the property `p`. -/
@[simp] def countP (p : β → Bool) : ℕ := w.toList.countP p
/-- The position of the first letter with the property `p`, or the length if there is none. -/
@[simp] def findIdx (p : β → Bool) : ℕ := w.toList.findIdx p
/-- The sum of the values of `f` on the letters. -/
@[simp] def sum (f : β → ℤ) : ℤ := (w.toList.map f).sum
/-- The state that an automaton reaches from `s` on reading the word. -/
@[simp] def foldl (step : σ → β → σ) (s : σ) : σ := w.toList.foldl step s
/-- The length of the longest common prefix. -/
@[simp] def commonPrefixLength : ℕ := MappingClasses.commonPrefixLength u.toList v.toList

open Classical in
/-- The set of the letters that occur. -/
def letters : Finset β := w.toList.toFinset

/-- The first `k` letters. -/
def take : Word β := ⟨w.toList.take k⟩
/-- All but the first `k` letters. -/
def drop : Word β := ⟨w.toList.drop k⟩
/-- The word read backwards. -/
def reverse : Word β := ⟨w.toList.reverse⟩
/-- The word repeated `k` times. -/
def pow : Word β := ⟨(List.replicate k w.toList).flatten⟩
/-- Replacing each letter `x` by the letter `f x`. -/
def map (f : β → γ) : Word γ := ⟨w.toList.map f⟩
/-- Keeping only the letters with the property `p`. -/
def filter (p : β → Bool) : Word β := ⟨w.toList.filter p⟩
/-- Substituting the word `f x` for each letter `x`. -/
def flatMap (f : β → Word γ) : Word γ := ⟨w.toList.flatMap fun x => (f x).toList⟩
/-- What an automaton prints on reading the word. -/
def transduce (step : σ → β → σ) (out : σ → β → Word γ) (s : σ) : Word γ :=
  ⟨MappingClasses.transduce step (fun s x => (out s x).toList) s w.toList⟩

@[simp] theorem mem_letters {w : Word β} {x : β} : x ∈ w.letters ↔ x ∈ w.toList := by simp [letters]
@[simp] theorem toList_default : (default : Word β).toList = [] := rfl
@[simp] theorem toList_append : (u ++ v).toList = u.toList ++ v.toList := rfl
@[simp] theorem toList_take : (w.take k).toList = w.toList.take k := rfl
@[simp] theorem toList_drop : (w.drop k).toList = w.toList.drop k := rfl
@[simp] theorem toList_reverse : w.reverse.toList = w.toList.reverse := rfl
@[simp] theorem toList_pow : (w.pow k).toList = (List.replicate k w.toList).flatten := rfl
@[simp] theorem toList_map (f : β → γ) : (w.map f).toList = w.toList.map f := rfl
@[simp] theorem toList_filter (p : β → Bool) : (w.filter p).toList = w.toList.filter p := rfl
@[simp] theorem toList_flatMap (f : β → Word γ) : (w.flatMap f).toList = w.toList.flatMap fun x => (f x).toList := rfl
@[simp] theorem toList_transduce (step : σ → β → σ) (out : σ → β → Word γ) (s : σ) :
    (w.transduce step out s).toList = MappingClasses.transduce step (fun s x => (out s x).toList) s w.toList := rfl

end Word

end MappingClasses
