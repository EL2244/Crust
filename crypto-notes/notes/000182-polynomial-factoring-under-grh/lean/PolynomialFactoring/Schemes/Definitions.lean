import Mathlib

/-!
# The schemes conjecture

These are the definitions of Ivanyos, Karpinski and Saxena, *Schemes for deterministic polynomial factoring* (ISSAC
2009), with the wider notion of a matching from their paper with Arora (LMS J. Comput. Math. 17, 2014). Theorem 1.1 does
not depend on them.

A tuple of `s` distinct points is an injection `u : Fin s ↪ Ω`. For positions `π : Fin t ↪ Fin s`, the tuple of the
entries of `u` at those positions is `π.trans u`. The positions other than `i` are `i.succAboveEmb`.
-/

noncomputable section

namespace PolynomialFactoring

/-- An `m`-scheme is a coloring of the tuples of at most `m` distinct points that is compatible, regular and invariant.
The tuples of one length and one color form a *class*. The colors of longer tuples play no part. -/
structure Scheme (Ω : Type) [Fintype Ω] (m : ℕ) where
  color : ∀ {s : ℕ}, (Fin s ↪ Ω) → ℕ
  /-- Deleting the `i`th entry takes a class into a class. -/
  compatible : ∀ {s} {u v : Fin (s + 1) ↪ Ω}, s < m → color u = color v → ∀ i : Fin (s + 1),
    color (i.succAboveEmb.trans u) = color (i.succAboveEmb.trans v)
  /-- The tuples of a class can all be extended to a given class, by a new `i`th entry, in equally many ways. -/
  regular : ∀ {s} {u v : Fin s ↪ Ω}, s < m → color u = color v → ∀ (i : Fin (s + 1)) (c : ℕ),
    {x | color x = c ∧ i.succAboveEmb.trans x = u}.ncard = {x | color x = c ∧ i.succAboveEmb.trans x = v}.ncard
  /-- Permuting the entries takes a class to a class. -/
  invariant : ∀ {s} {u v : Fin s ↪ Ω}, s ≤ m → color u = color v → ∀ σ : Equiv.Perm (Fin s),
    color (σ.toEmbedding.trans u) = color (σ.toEmbedding.trans v)

namespace Scheme

variable {Ω : Type} [Fintype Ω] {m : ℕ} (S : Scheme Ω m)

/-- All points form one class. -/
def IsHomogeneous : Prop := ∀ u v : Fin 1 ↪ Ω, S.color u = S.color v

/-- Only the trivial permutation of the entries takes a class to itself. -/
def IsAntisymmetric : Prop :=
  ∀ s ≤ m, ∀ (u : Fin s ↪ Ω) (σ : Equiv.Perm (Fin s)), S.color (σ.toEmbedding.trans u) = S.color u → σ = 1

/-- A *matching* is a class from which entries can be deleted in two different ways, both leaving the same set of
tuples, and as many tuples as there were before. -/
def HasMatching : Prop :=
  ∃ s ≤ m, ∃ (u : Fin s ↪ Ω) (t : ℕ) (π ρ : Fin t ↪ Fin s),
    let P := {v : Fin s ↪ Ω | S.color v = S.color u}
    StrictMono π ∧ StrictMono ρ ∧ π ≠ ρ ∧ π.trans '' P = ρ.trans '' P ∧ (π.trans '' P).ncard = P.ncard

end Scheme

/-- **The schemes conjecture,** which is open. For some constant `m`, every homogeneous antisymmetric `m`-scheme on at
least `m` points has a matching. (Without the bound on the points, a single point would be a counterexample.)

The matchings here may delete any number of entries. The conjecture for matchings that delete a single entry implies
this one. -/
def SchemesConjecture : Prop :=
  ∃ m, ∀ (Ω : Type) [Fintype Ω] (S : Scheme Ω m),
    m ≤ Fintype.card Ω → S.IsHomogeneous → S.IsAntisymmetric → S.HasMatching

end PolynomialFactoring
