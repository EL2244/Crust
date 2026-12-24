import PolynomialFactoring.Arithmetic.Quotient

/-!
# Sets of unknown roots

A set of field elements is given by the polynomial that vanishes on it, and is split by a polynomial that vanishes on a
part of it. This file also says what it is for a family of fields to come with the nonresidues that the generalized
Riemann hypothesis provides.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Sets

variable {K : Type} [Field K] {S : Finset K}

/-- The monic polynomial whose roots are the elements of `S`, each once. -/
def vanishing (S : Finset K) : K[X] := Lagrange.nodal S id

/-- The polynomial `g` vanishes at some elements of `S`, but not at all of them. -/
def Separates (g : K[X]) (S : Finset K) : Prop := (∃ x ∈ S, g.eval x = 0) ∧ ∃ y ∈ S, g.eval y ≠ 0

theorem vanishing_eq_prod (S : Finset K) : vanishing S = ∏ x ∈ S, (X - C x) := rfl

theorem monic_vanishing (S : Finset K) : (vanishing S).Monic := Lagrange.nodal_monic

@[simp] theorem natDegree_vanishing (S : Finset K) : (vanishing S).natDegree = S.card := Lagrange.natDegree_nodal

@[simp] theorem eval_vanishing_eq_zero {x : K} : (vanishing S).eval x = 0 ↔ x ∈ S := by
  simp [vanishing, Lagrange.eval_nodal, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- An irreducible factor `h` of the cyclotomic polynomial defines the field of the `r`th roots of unity. There `ζ` is a
primitive one, and `ν` is not an `r`th power. -/
structure IsNonresidue (r : ℕ) (h ζ ν : K[X]) : Prop where
  monic : h.Monic
  irreducible : Irreducible h
  dvd : h ∣ cyclotomic r K
  primitive : IsPrimitiveRoot (AdjoinRoot.mk h ζ) r
  not_pow : ∀ x, x ^ r ≠ AdjoinRoot.mk h ν

end Sets

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree}

/-- For every prime `r` other than the characteristic, given in unary, the field of the `r`th roots of unity, a
primitive one and an `r`th nonresidue are found in polynomial time. -/
def HasNonresidues (e : α → Tree) (K : α → Type) [∀ a, Coded (K a)] [∀ a, Field (K a)] : Prop :=
  ∃ find : ∀ a, ℕ → (K a)[X] × (K a)[X] × (K a)[X], (PTime (ext e fun _ => ℕ) fun p => find p.1 p.2) ∧
    ∀ a (r : ℕ), r.Prime → (r : K a) ≠ 0 → IsNonresidue r (find a r).1 (find a r).2.1 (find a r).2.2

theorem HasNonresidues.pull {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] (h : HasNonresidues e K) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : HasNonresidues e' fun a => K (φ a) :=
  let ⟨find, time, correct⟩ := h
  ⟨fun a => find (φ a), time.pull _ (hφ.ext_map _), fun a => correct (φ a)⟩

/-- The same for the primes below `n`. -/
def HasNonresiduesBelow (e : α → Tree) (K : α → Type) [∀ a, Coded (K a)] [∀ a, Field (K a)] (n : α → ℕ) : Prop :=
  ∃ find : ∀ a, ℕ → (K a)[X] × (K a)[X] × (K a)[X], (PTime (ext e fun _ => ℕ) fun p => find p.1 p.2) ∧
    ∀ a, ∀ r < n a, r.Prime → (r : K a) ≠ 0 → IsNonresidue r (find a r).1 (find a r).2.1 (find a r).2.2

theorem HasNonresiduesBelow.pull {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {n : α → ℕ}
    (h : HasNonresiduesBelow e K n) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    HasNonresiduesBelow e' (fun a => K (φ a)) fun a => n (φ a) :=
  let ⟨find, time, correct⟩ := h
  ⟨fun a => find (φ a), time.pull _ (hφ.ext_map _), fun a => correct (φ a)⟩

end PolynomialFactoring
