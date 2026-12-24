import PolynomialFactoring.Arithmetic.Division

/-!
# Computing modulo a polynomial

The polynomials over an effective ring, modulo a monic one, are again an effective ring. This gives both the finite
fields and the algebras of functions on a set of unknown roots.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Remainder

variable {R : Type} [CommRing R] {h : R[X]}

/-- The representative of low degree of a class modulo the monic polynomial `h`. -/
def remainder (x : AdjoinRoot h) : R[X] := (AdjoinRoot.mk_surjective x).choose %ₘ h

@[simp] theorem mk_remainder (x : AdjoinRoot h) : AdjoinRoot.mk h (remainder x) = x :=
  (AdjoinRoot.mk_eq_mk.2 (dvd_modByMonic_sub ..)).trans (AdjoinRoot.mk_surjective x).choose_spec

theorem remainder_mk (monic : h.Monic) (f : R[X]) : remainder (AdjoinRoot.mk h f) = f %ₘ h :=
  modByMonic_eq_of_dvd_sub monic (AdjoinRoot.mk_eq_mk.1 (AdjoinRoot.mk_surjective _).choose_spec)

theorem natDegree_remainder_le (monic : h.Monic) (x : AdjoinRoot h) : (remainder x).natDegree ≤ h.natDegree :=
  natDegree_modByMonic_le _ monic

instance [Coded R] : Coded (AdjoinRoot h) := .comap remainder (Function.LeftInverse.injective mk_remainder)

theorem finite_adjoinRoot [Finite R] (monic : h.Monic) : Finite (AdjoinRoot h) :=
  have := monic.finite_adjoinRoot
  Module.finite_of_finite R

theorem card_adjoinRoot (monic : h.Monic) : Nat.card (AdjoinRoot h) = Nat.card R ^ h.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' monic).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

end Remainder

variable {α : Type} {e : α → Tree} {R : α → Type} [∀ a, Coded (R a)] [∀ a, CommRing (R a)] {f h : ∀ a, (R a)[X]}
  {x : ∀ a, AdjoinRoot (h a)}

@[effective] protected theorem PTime.remainder (hx : PTime e x) : PTime e fun a => remainder (x a) := hx

@[effective] theorem PTime.adjoinRootMk (hR : Effective e R) (hh : Modulus e h) (hf : PTime e f) :
    PTime e fun a => AdjoinRoot.mk (h a) (f a) :=
  (PTime.modByMonic hR hf hh).congr (g := fun a => remainder (AdjoinRoot.mk (h a) (f a)))
    fun a => remainder_mk (hh.monic a) _

@[effective] theorem PTime.adjoinRootOf {c : ∀ a, R a} (hR : Effective e R) (hh : Modulus e h) (hc : PTime e c) :
    PTime e fun a => AdjoinRoot.of (h a) (c a) := PTime.adjoinRootMk hR hh (PTime.C hR hc)

@[effective] theorem PTime.adjoinRootRoot (hR : Effective e R) (hh : Modulus e h) :
    PTime e fun a => AdjoinRoot.root (h a) := PTime.adjoinRootMk hR hh (PTime.X hR)

@[effective] theorem Effective.adjoinRoot (hR : Effective e R) (hh : Modulus e h) :
    Effective e fun a => AdjoinRoot (h a) := by
  have := hh.ptime
  have bounded : Bounded e fun a => AdjoinRoot (h a) :=
    let ⟨b, hb, le⟩ := SmallIf.natDegree_le hR (PTime.natDegree hh.ptime).pbound
    ⟨b, hb, fun a x => le a (remainder x) (natDegree_remainder_le (hh.monic a) x)⟩
  refine ⟨fun a => ?_, ?_, ⟨bounded, ?_, ?_⟩, ⟨bounded, ?_, ?_⟩, ?_⟩
  · have := hR.finite a
    exact finite_adjoinRoot (hh.monic a)
  · exact (hR.card.powNat (PTime.natDegree hh.ptime)).congr fun a => card_adjoinRoot (hh.monic a)
  · exact .congr (f := fun a => AdjoinRoot.mk (h a) 0) (by effective) (by simp)
  · exact .congr (f := fun p : Σ a, AdjoinRoot (h a) × AdjoinRoot (h a) =>
      AdjoinRoot.mk (h p.1) (remainder p.2.1 + remainder p.2.2)) (by effective) (by simp)
  · exact .congr (f := fun a => AdjoinRoot.mk (h a) 1) (by effective) (by simp)
  · exact .congr (f := fun p : Σ a, AdjoinRoot (h a) × AdjoinRoot (h a) =>
      AdjoinRoot.mk (h p.1) (remainder p.2.1 * remainder p.2.2)) (by effective) (by simp)
  · exact .congr (f := fun a => AdjoinRoot.mk (h a) (-1)) (by effective) (by simp)

/-- A power with a binary exponent, modulo a monic polynomial. -/
theorem PTime.powMod {n : α → ℕ} (hR : Effective e R) (hf : PTime e f) (hn : BTime e n) (hh : Modulus e h) :
    PTime e fun a => f a ^ n a %ₘ h a :=
  .congr (f := fun a => remainder (AdjoinRoot.mk (h a) (f a) ^ n a)) (by effective) fun a => by
    rw [← map_pow, remainder_mk (hh.monic a)]

end PolynomialFactoring
