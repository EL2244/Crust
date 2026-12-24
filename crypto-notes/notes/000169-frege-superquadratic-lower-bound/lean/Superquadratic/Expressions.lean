import Mathlib
/-!
# Expressions (Section 8.1)

A bracket [E] is treated as a new variable. Its equation is [E] ↔ E, which an assignment need not satisfy. Balancing
will turn each line of a proof into an expression of constant level, so that brackets are the "nodes" of Section 3.4.
-/
namespace Superquadratic
variable {V : Type}

inductive Expression (V : Type)
  | var (v : V)
  | const (c : Bool)
  | not (E : Expression V)
  | and (E F : Expression V)
  | bracket (E : Expression V)
deriving DecidableEq

/-- The variables and the brackets. An assignment is any function `Atom V → Bool`. -/
inductive Atom (V : Type)
  | var (v : V)
  | bracket (E : Expression V)
deriving DecidableEq

namespace Expression

@[simp] def eval (a : Atom V → Bool) : Expression V → Bool
  | var v => a (.var v)
  | const c => c
  | not E => !E.eval a
  | and E F => E.eval a && F.eval a
  | bracket E => a (.bracket E)

/-- The number of leaves, where a bracket is one leaf. -/
@[simp] def fanIn : Expression V → ℕ
  | var _ | const _ | bracket _ => 1
  | not E => E.fanIn
  | and E F => E.fanIn + F.fanIn

/-- The number of leaves after all brackets are opened. -/
@[simp] def size : Expression V → ℕ
  | var _ | const _ => 1
  | not E | bracket E => E.size
  | and E F => E.size + F.size

/-- The nesting depth of brackets. -/
@[simp] def level : Expression V → ℕ
  | var _ | const _ => 0
  | not E => E.level
  | and E F => max E.level F.level
  | bracket E => E.level + 1

variable [DecidableEq V]

/-- The atoms that are not enclosed in a bracket. They are the children of [E]. -/
@[simp] def atoms : Expression V → Finset (Atom V)
  | var v => {.var v}
  | const _ => ∅
  | not E => E.atoms
  | and E F => E.atoms ∪ F.atoms
  | bracket E => {.bracket E}

/-- The expressions F such that [F] occurs, at any depth. -/
@[simp] def enclosed : Expression V → Finset (Expression V)
  | var _ | const _ => ∅
  | not E => E.enclosed
  | and E F => E.enclosed ∪ F.enclosed
  | bracket E => insert E E.enclosed

/-- A tree of at most s levels whose nodes have fan-in at most u. -/
structure Balanced (u s : ℕ) (E : Expression V) : Prop where
  level_le : E.level ≤ s
  fanIn_le : E.fanIn ≤ u
  enclosed_fanIn_le : ∀ F ∈ E.enclosed, F.fanIn ≤ u

end Expression

namespace Atom

@[simp] def size : Atom V → ℕ
  | var _ => 1
  | bracket E => E.size

@[simp] def level : Atom V → ℕ
  | var _ => 0
  | bracket E => E.level + 1

@[simp] def enclosed [DecidableEq V] : Atom V → Finset (Expression V)
  | var _ => ∅
  | bracket E => insert E E.enclosed

/-- Induction from the children of a bracket to the bracket. -/
@[elab_as_elim] theorem induction [DecidableEq V] {P : Atom V → Prop} (var : ∀ v, P (var v))
    (bracket : ∀ E : Expression V, (∀ α ∈ E.atoms, P α) → P (bracket E)) : ∀ α, P α
  | .var v => var v
  | .bracket E => bracket E (by induction E <;> simp <;> grind)

end Atom

namespace Expression
variable {E F : Expression V} {α : Atom V} {u s : ℕ}

theorem fanIn_pos (E : Expression V) : 0 < E.fanIn := by induction E <;> simp [*]
theorem size_pos (E : Expression V) : 0 < E.size := by induction E <;> simp [*]

theorem fanIn_le_size (E : Expression V) : E.fanIn ≤ E.size := by
  induction E with
  | bracket E => exact E.size_pos
  | _ => simp <;> omega

variable [DecidableEq V]

theorem eval_congr {a a' : Atom V → Bool} (h : ∀ α ∈ E.atoms, a α = a' α) : E.eval a = E.eval a' := by
  induction E <;> simp_all

theorem level_le_of_mem_atoms (h : α ∈ E.atoms) : α.level ≤ E.level := by
  induction E <;> simp_all; grind

theorem level_lt_of_mem_enclosed (h : F ∈ E.enclosed) : F.level < E.level := by
  induction E <;> simp_all <;> grind

theorem mem_enclosed_iff : F ∈ E.enclosed ↔ ∃ α ∈ E.atoms, F ∈ α.enclosed := by
  induction E with
  | not E ih => exact ih
  | and E F ihE ihF => simp only [enclosed, atoms, Finset.mem_union, or_and_right, exists_or, ihE, ihF]
  | _ => simp

theorem enclosed_subset (h : F ∈ E.enclosed) : F.enclosed ⊆ E.enclosed := by
  intro G hG
  induction E <;> simp_all <;> grind

theorem Balanced.of_mem_enclosed (h : E.Balanced u s) (hF : F ∈ E.enclosed) : F.Balanced u s :=
  ⟨(level_lt_of_mem_enclosed hF).le.trans h.level_le, h.enclosed_fanIn_le F hF,
    fun G hG => h.enclosed_fanIn_le G (enclosed_subset hF hG)⟩

theorem card_atoms_le (E : Expression V) : E.atoms.card ≤ E.fanIn := by
  induction E with
  | and E F ihE ihF => exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihE ihF)
  | _ => simp [*]

private theorem sum_union_le {β : Type} [DecidableEq β] (A B : Finset β) (f : β → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x :=
  Finset.sum_union_inter (s₁ := A) (f := f) ▸ Nat.le_add_right _ _

theorem sum_size_atoms_le (E : Expression V) : ∑ α ∈ E.atoms, α.size ≤ E.size := by
  induction E with
  | and E F ihE ihF => exact (sum_union_le _ _ _).trans (Nat.add_le_add ihE ihF)
  | not E ih => exact ih
  | _ => simp

/-- Each leaf lies in at most one bracket of each level. -/
theorem sum_size_enclosed_le (E : Expression V) : ∑ F ∈ E.enclosed, F.size ≤ E.level * E.size := by
  induction E with
  | var | const => simp
  | not E ih => exact ih
  | and E F ihE ihF =>
    refine (sum_union_le _ _ _).trans ?_
    rw [level, size, mul_add]
    exact Nat.add_le_add (ihE.trans (by gcongr; omega)) (ihF.trans (by gcongr; omega))
  | bracket E ih =>
    rw [enclosed, Finset.insert_eq]
    refine (sum_union_le _ _ _).trans ?_
    rw [Finset.sum_singleton, level, size, add_mul]
    omega

end Expression
end Superquadratic
