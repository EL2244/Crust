import NistP.Spec.Short
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Complex.Basic

/-! # Setting for the bound on mixed character sums

A curve with coefficients in the prime field, taken over an algebraically closed field, with its
Frobenius map. Effective divisors over the prime field are Frobenius-stable multisets of points. -/
namespace HashToGroup.Proof.Weil
open NistP WeierstrassCurve

section Orbits
variable {X : Type*}

/-- Multisets of `n` elements that `f` permutes. -/
def stab (f : X → X) (n : ℕ) : Set (Multiset X) := {D | D.map f = D ∧ D.card = n}

/-- The multiset `x, f x, .., f^(k-1) x`. -/
def orb (f : X → X) (k : ℕ) (x : X) : Multiset X := (Multiset.range k).map (fun i => f^[i] x)

/-- Elements fixed by the `k`-th iterate. -/
def fix (f : X → X) (k : ℕ) : Set X := {x | f^[k] x = x}

end Orbits

section Map
variable {K L : Type*} [Field K] [Field L] {a b : K} {a' b' : L}

theorem nonsingular_map (φ : K →+* L) (ha : φ a = a') (hb : φ b = b') {x y : K}
    (h : (short a b).Nonsingular x y) : (short a' b').Nonsingular (φ x) (φ y) := by
  have e : (short a b).map φ = short a' b' := by
    ext <;> simp [short, WeierstrassCurve.map, ha, hb]
  rw [← e]
  exact (Affine.map_nonsingular (short a b) φ.injective x y).2 h

/-- A field homomorphism applied to the coordinates. -/
def mapFun (φ : K →+* L) (ha : φ a = a') (hb : φ b = b') : Pt a b → Pt a' b'
  | .zero => .zero
  | .some x y h => .some (φ x) (φ y) (nonsingular_map φ ha hb h)

end Map

/-- The data: coefficients and the shift `c` lie in the prime field, the curve is smooth, and the cubic has
no root in the prime field. -/
structure Data (K : Type*) [Field K] (p : ℕ) where
  a : K
  b : K
  c : K
  three_lt : 3 < p
  ha : a ^ p = a
  hb : b ^ p = b
  hc : c ^ p = c
  disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  noroot : ∀ x : K, x ^ p = x → x ^ 3 + a * x + b ≠ 0

open Classical in
/-- The quadratic character of the prime field, as a function on `K`. -/
noncomputable def chi {K : Type*} [Field K] (p : ℕ) (z : K) : ℤ :=
  if z = 0 then 0 else if z ^ (p / 2) = 1 then 1 else -1

namespace Data
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (d : Data K p)

/-- The points over `K`. -/
abbrev P := Pt d.a d.b

/-- Frobenius on points. -/
noncomputable def fr : d.P → d.P := mapFun (frobenius K p) d.ha d.hb

/-- `x(P) - c`, and `1` at infinity. -/
def xf : d.P → K
  | .zero => 1
  | .some x _ _ => x - d.c

/-- The quadratic character of the product of `x(P) - c` over a divisor. -/
noncomputable def chiD (D : Multiset d.P) : ℤ := chi p (D.map d.xf).prod

end Data
end HashToGroup.Proof.Weil
