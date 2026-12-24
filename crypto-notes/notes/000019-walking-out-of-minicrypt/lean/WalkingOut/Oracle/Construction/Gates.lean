import WalkingOut.Oracle.Construction.Strings
import WalkingOut.Oracle.Construction.Walk

/-!
# The elementary gates (Section 10.3)

An elementary gate gives one bit of a child, or tests a height. The test for a height of `t` bits is padded by `2^t`
zeros. This padding is what keeps the top of the staircase out of every efficient party's sight.
-/

noncomputable section
namespace WalkingOut.Oracle.Shape
open Complexity Cryptography Forest

/-- The elementary gates of one forest. -/
inductive Gate (P : Shape)
  /-- Bit `i` of the string to which the cell `c` leads. -/
  | childBit (c : P.forest.Cell) (i : Fin P.s)
  /-- Does the label `h` have height at most `t`? -/
  | heightLe (h : P.forest.Label) (t : ℕ)

variable {P : Shape} {u v : BitList}

/-- How a root or a string is written in a query. -/
def bodyWord : P.Body → BitList
  | .inl c => 0 :: unary c
  | .inr y => 1 :: List.ofFn y

@[simp] theorem bodyWord_append_inj {b b' : P.Body} : bodyWord b ++ u = bodyWord b' ++ v ↔ b = b' ∧ u = v := by
  cases b <;> cases b' <;> simp [bodyWord, Fin.ext_iff]

theorem length_bodyWord_le (b : P.Body) : (bodyWord b).length ≤ P.s + 1 := by
  have := P.le_w
  have := P.s_eq
  cases b <;> simp only [bodyWord, List.length_cons, List.length_ofFn, length_unary] <;> omega

namespace Gate

open scoped Classical in
/-- The answer of a gate in the configuration `x`. -/
def value (x : P.forest.Config) : P.Gate → F2
  | childBit c i => (x (c, false)).1 i
  | heightLe h t => if HeightLe x h t then 1 else 0

/-- The string that asks for it. -/
def word : P.Gate → BitList
  | childBit (j, b, isMove, r) i => 0 :: (unary j ++ bodyWord b ++ unary isMove.toNat ++ List.ofFn r ++ unary i)
  | heightLe (j, b) t => 1 :: (unary j ++ bodyWord b ++ unary (2 ^ t))

/-- No word is the beginning of another. -/
theorem eq_of_word_append {g g' : P.Gate} (same : g.word ++ u = g'.word ++ v) : g = g' := by
  have letters : ∀ a b : Bool, a.toNat = b.toNat ↔ a = b := by decide
  obtain ⟨⟨j, b, isMove, r⟩, i⟩ | ⟨⟨j, b⟩, t⟩ := g <;> obtain ⟨⟨j', b', isMove', r'⟩, i'⟩ | ⟨⟨j', b'⟩, t'⟩ := g' <;>
    simp [word, letters, Fin.val_inj] at same <;> simp [same]

theorem length_childBit_le (c : P.forest.Cell) (i : Fin P.s) : (childBit c i).word.length ≤ 9 * P.w := by
  obtain ⟨j, b, isMove, r⟩ := c
  have := P.le_w
  have := P.s_eq
  have := length_bodyWord_le b
  have := isMove.toNat_le
  simp only [word, List.length_cons, List.length_append, List.length_ofFn, length_unary]
  omega

theorem length_heightLe_le (h : P.forest.Label) (t : ℕ) : (heightLe h t).word.length ≤ 5 * P.w + 2 ^ t := by
  have := P.le_w
  have := P.s_eq
  have := length_bodyWord_le h.2
  simp only [word, List.length_cons, List.length_append, length_unary]
  omega

/-- **A gate is computed from one composite query,** whose cut-off is at most the logarithm of the gate's length. -/
theorem byQueries (g : P.Gate) {n : ℕ} (short : g.word.length ≤ n) :
    ByQueries answer (CutOff (Nat.log 2 n)) 1 fun x : P.forest.Config => g.value x := by
  classical
  obtain ⟨c, i⟩ | ⟨h, t⟩ := g
  · exact (ByQueries.query (O := answer) (T := CutOff _) (q := .inl c) trivial).map fun a => a.1.2.elim 0 (· i)
  · have padded : 2 ^ t ≤ n := by
      simp only [word, List.length_cons, List.length_append, length_unary] at short
      omega
    have low : CutOff (W := P.forest) (Nat.log 2 n) (.inr (h, t)) := Nat.le_log_of_pow_le one_lt_two padded
    exact ((ByQueries.query (O := answer) low).map fun a => if a.2 t then (1 : F2) else 0).congr fun x => by
      simp [value, answer, answerWith]

end Gate
end WalkingOut.Oracle.Shape
