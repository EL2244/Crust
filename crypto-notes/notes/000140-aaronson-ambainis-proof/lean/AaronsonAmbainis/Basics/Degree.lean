import AaronsonAmbainis.Definitions.ProductSpaces
import Shared.Quantum.Queries.Degree

/-! # More rules for degrees

Those for sums, products and substitutions are in the shared library. -/

noncomputable section
namespace AaronsonAmbainis.DegreeAtMost
open Finset Shared.Quantum

variable {Ω Ω' : ProductSpace} {V J : Type} {d : ℕ} {f : Ω → V}

theorem const_sub [AddCommGroup V] (hf : DegreeAtMost d f) (c : V) : DegreeAtMost d fun x => c - f x := by
  simpa only [sub_eq_add_neg] using (DegreeIn.const c).add (hf.map Neg.neg neg_add)

theorem pow [CommSemiring V] (hf : DegreeAtMost d f) (q : ℕ) : DegreeAtMost (q * d) fun x => f x ^ q := by
  simpa using DegreeIn.prod (s := range q) fun _ _ => hf

variable [AddCommMonoid V]

/-- Substituting a function of one coordinate for each coordinate does not increase degrees. -/
theorem substitute (hf : DegreeAtMost d f) (φ : Ω' → Ω) (σ : Ω.Coord → Ω'.Coord)
    (hφ : ∀ i x z, x (σ i) = z (σ i) → φ x i = φ z i) : DegreeAtMost d fun x => f (φ x) :=
  (hf.comp fun i => ⟨{σ i}, (card_singleton _).le, fun x z agree => hφ i x z (agree _ (mem_singleton_self _))⟩).mono
    (mul_one d).le

/-- Any family of functions of degree at most `d`, even an infinite one, is one such function with vector values. -/
theorem family {f : J → Ω → V} (h : ∀ j, DegreeAtMost d (f j)) : DegreeAtMost d fun x j => f j x := by
  choose g hg sum_g using fun j => (h j).exists_eq_sum
  refine (DegreeIn.sum (s := {S : Finset Ω.Coord | S.card ≤ d}) (f := fun S x j => g j S x) fun S hS => ?_).congr fun x => ?_
  · exact .reads S (by simpa using hS) fun x z agree => funext fun j => hg j S x z agree
  · funext j
    rw [Finset.sum_apply, sum_g]

end AaronsonAmbainis.DegreeAtMost
