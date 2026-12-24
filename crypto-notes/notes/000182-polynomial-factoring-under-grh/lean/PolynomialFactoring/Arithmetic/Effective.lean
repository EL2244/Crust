import Mathlib
import PolynomialFactoring.Arithmetic.Attribute
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Finite rings in which one can compute

Running times are proved in the calculus of the shared library. There `PTime e f` says that a Turing machine, given
`e a`, computes `f a` in polynomial time. The parameter `a` can hold more than the machine is given, such as the roots
of a polynomial, and the type of `f a` can depend on it. `BTime` is the same for numbers written in binary.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree}

/-- A family of finite rings whose elements have short codes, and whose operations and orders are computed in
polynomial time. The rings may be exponentially large. -/
structure Effective (e : α → Tree) (R : α → Type) [∀ a, Coded (R a)] [∀ a, CommRing (R a)] : Prop where
  finite : ∀ a, Finite (R a)
  card : BTime e fun a => Nat.card (R a)
  add : PAdd e R
  mul : PMul e R
  negOne : PTime e fun a => (-1 : R a)

attribute [effective] Effective.card Effective.add Effective.mul

/-- Proves that an expression in effective rings, and polynomials over them, is computed in polynomial time. Later
rules are more special than earlier ones, and are tried first. -/
syntax (name := effectiveTactic) "effective" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| effective $[[$extra,*]]?) => do
    let tagged : Array Lean.Term := (← Lean.labelled `effective).reverse.map fun c => Lean.mkCIdent c
    let rules : Array Lean.Term := (extra.map (·.getElems)).getD #[] ++ tagged
    Lean.Elab.Tactic.evalTactic (← `(tactic| polytime [$rules,*]))

namespace Effective

section Ring

variable {R : α → Type} [∀ a, Coded (R a)] [∀ a, CommRing (R a)] {x y : ∀ a, R a} {n : α → ℕ}

theorem pull (h : Effective e R) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Effective e' fun a => R (φ a) :=
  ⟨fun _ => h.finite _, h.card.pull φ hφ, h.add.pull φ hφ, h.mul.pull φ hφ, h.negOne.pull φ hφ⟩

theorem bounded (h : Effective e R) : Bounded e R := h.add.bounded

@[effective] theorem neg (h : Effective e R) (hx : PTime e x) : PTime e fun a => -x a :=
  (PTime.mul h.mul h.negOne hx).congr fun _ => (neg_one_mul _).symm

@[effective] theorem sub (h : Effective e R) (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a - y a :=
  (PTime.add h.add hx (h.neg hy)).congr fun _ => sub_eq_add_neg ..

/-- Powers with a binary exponent, by repeated squaring. -/
@[effective] theorem pow (h : Effective e R) (hx : PTime e x) (hn : BTime e n) : PTime e fun a => x a ^ n a := by
  obtain ⟨k, hk, lt⟩ := hn.exists_length
  have bit : PTime (ext e fun _ => ℕ) fun p => (n p.1).testBit (k p.1 - (p.2 + 1)) := hn.weaken.testBit (by ptime)
  refine (PTime.recurrence (σ := fun a i => x a ^ (n a / 2 ^ (k a - i)))
    (f := fun a i y => y * y * cond ((n a).testBit (k a - (i + 1))) (x a) 1) h.bounded (fun a i hi => ?_) hk
    (h.mul.one.congr fun a => by simp [Nat.div_eq_of_lt (lt a)]) (by effective)).congr fun a => by simp
  rw [show k a - i = k a - (i + 1) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.testBit_eq_decide_div_mod_eq]
  generalize n a / 2 ^ (k a - (i + 1)) = m
  conv_lhs => rw [show m = m / 2 + m / 2 + m % 2 by omega]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, pow_add]

end Ring

/-- Inverses, by Fermat's little theorem. -/
@[effective] theorem inv {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {x : ∀ a, K a} (h : Effective e K)
    (hx : PTime e x) : PTime e fun a => (x a)⁻¹ := by
  refine (h.pow (n := fun a => 2 * Nat.card (K a) - 3) hx (by effective)).congr fun a => ?_
  have := h.finite a
  have := Fintype.ofFinite (K a)
  have two := Fintype.one_lt_card (α := K a)
  rw [Nat.card_eq_fintype_card]
  by_cases zero : x a = 0
  · rw [zero, inv_zero, zero_pow (by omega)]
  · refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 * Fintype.card (K a) - 3 + 1 = (Fintype.card (K a) - 1) * 2 by omega, pow_mul,
      FiniteField.pow_card_sub_one_eq_one _ zero, one_pow]

end Effective

end PolynomialFactoring
