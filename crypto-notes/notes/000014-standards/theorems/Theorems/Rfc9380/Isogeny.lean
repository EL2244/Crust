import Theorems.Rfc9380.Primes
import Theorems.Sp800186.Primes

/-! Section 6.6.3 and Appendix E: the isogeny maps take points of `E'` to points of `E`. -/
namespace Standards.Rfc9380

/-! Polynomials as lists of coefficients, which the kernel can add and multiply. -/
namespace Poly
variable {R S : Type} [Add R] [Mul R] [Zero R]

def add : List R → List R → List R
  | a :: k, b :: l => (a + b) :: add k l
  | [], l | l, [] => l

scoped instance : Zero (List R) := ⟨[]⟩
scoped instance : Add (List R) := ⟨add⟩
scoped instance : Mul (List R) := ⟨fun k l => k.foldr (fun a s => add (l.map (a * ·)) (0 :: s)) []⟩

structure Hom [Add S] [Mul S] [Zero S] (f : R → S) : Prop where
  zero : f 0 = 0
  add : ∀ a b, f (a + b) = f a + f b
  mul : ∀ a b, f (a * b) = f a * f b

theorem Hom.map [Add S] [Mul S] [Zero S] {f : R → S} (h : Hom f) : Hom (List.map f) := by
  have add (k l : List R) : (Poly.add k l).map f = Poly.add (k.map f) (l.map f) := by
    fun_induction Poly.add k l <;> simp [Poly.add, *, h.add]
    cases ‹List R› <;> simp_all [Poly.add]
  refine ⟨rfl, add, fun k l => ?_⟩
  induction k with
  | nil => rfl
  | cons a k ih =>
    refine (add (l.map (a * ·)) (0 :: k * l)).trans ?_
    simp only [List.map_map, List.map_cons, Function.comp_def, h.mul, h.zero, ih]
    exact congrArg (Poly.add · _) (List.map_map (f := f) (g := (f a * ·))).symm

variable [CommSemiring S]

/-- Evaluation respects the operations if the map of the coefficients does. -/
theorem Hom.eval {f : R → S} (h : Hom f) (x : S) : Hom fun k : List R => polynomial (k.map f) x := by
  have cons (a) (k : List S) : polynomial (a :: k) x = a + x * polynomial k x := rfl
  have nil : polynomial [] x = 0 := rfl
  have add (k l : List R) : polynomial ((Poly.add k l).map f) x = polynomial (k.map f) x + polynomial (l.map f) x := by
    fun_induction Poly.add k l <;> simp [*, h.add]; ring
  have map {g : R → R} {c : S} (e : ∀ a, f (g a) = c * f a) (k : List R) :
      polynomial ((k.map g).map f) x = c * polynomial (k.map f) x := by
    induction k <;> simp only [List.map, *] <;> ring
  refine ⟨rfl, add, fun k l => ?_⟩
  induction k with
  | nil => exact (zero_mul _).symm
  | cons a k ih =>
    refine (add (l.map (a * ·)) (0 :: k * l)).trans ?_
    simp only [map (h.mul a), List.map, cons, h.zero, ih]; ring

end Poly
open Poly

variable {F K : Type} [Field F] [Field K]

/-- The same curve, and the same rational functions, over a larger field. -/
def _root_.Standards.Weierstrass.map (σ : F →+* K) (E : Weierstrass F) : Weierstrass K := ⟨σ E.a, σ E.b⟩
def IsogenyMap.map (σ : F →+* K) (k : IsogenyMap F) : IsogenyMap K :=
  ⟨k.k1.map σ, k.k2.map σ, k.k3.map σ, k.k4.map σ⟩

/-- The map `(x, y) ↦ (c₁ σ x, c₂ σ y)` of groups of points. -/
noncomputable def _root_.Standards.Weierstrass.Point.map [DecidableEq F] [DecidableEq K] {E : Weierstrass F}
    {E' : Weierstrass K} [E.Smooth] [E'.Smooth] (σ : F →+* K) (c₁ c₂ : K)
    (h : c₁ ≠ 0 ∧ c₂ ^ 2 = c₁ ^ 3 ∧ E'.a = c₁ ^ 2 * σ E.a ∧ E'.b = c₁ ^ 3 * σ E.b) : E.Point →+ E'.Point :=
  .mk' (fun P => ⟨P.1.map fun (x, y) => (c₁ * σ x, c₂ * σ y), by
    obtain ⟨_ | ⟨x, y⟩, e⟩ := P
    · trivial
    · have := congrArg σ e
      simp only [Option.map_some, Weierstrass.OnCurve, h, map_add, map_mul, map_pow] at this ⊢
      linear_combination c₂ ^ 2 * this + (σ x ^ 3 + σ E.a * σ x + σ E.b) * h.2.1⟩) fun P Q => Subtype.ext <| by
    obtain ⟨h₁, h₂, ha, -⟩ := h
    obtain ⟨u, rfl, rfl⟩ : ∃ u, c₁ = u ^ 2 ∧ c₂ = u ^ 3 :=
      ⟨c₂ / c₁, by field_simp; exact h₂.symm, by field_simp; linear_combination -c₂ * h₂⟩
    have : u ≠ 0 := by rintro rfl; simp at h₁
    change Option.map _ (E.add P.1 Q.1) = E'.add (P.1.map _) (Q.1.map _)
    obtain ⟨_ | ⟨x₁, y₁⟩, _⟩ := P <;> obtain ⟨_ | ⟨x₂, y₂⟩, _⟩ := Q <;> try rfl
    simp only [Weierstrass.add, Option.map_some, ← mul_neg, ← map_neg, mul_right_inj' (pow_ne_zero _ this),
      σ.injective.eq_iff, ha]
    split_ifs
    · rfl
    · rw [show (3 * (u ^ 2 * σ x₁) ^ 2 + (u ^ 2) ^ 2 * σ E.a) / (2 * (u ^ 3 * σ y₁)) =
        u * σ ((3 * x₁ ^ 2 + E.a) / (2 * y₁)) by simp [map_ofNat]; field_simp]
      simp only [Option.map_some, map_sub, map_mul, map_pow]; congr 2 <;> ring
    · rw [show (u ^ 3 * σ y₂ - u ^ 3 * σ y₁) / (u ^ 2 * σ x₂ - u ^ 2 * σ x₁) = u * σ ((y₂ - y₁) / (x₂ - x₁)) by
        simp [← mul_sub]; field_simp]
      simp only [Option.map_some, map_sub, map_mul, map_pow]; congr 2 <;> ring

namespace IsogenyMap

/-- The equation of `E` at the image of a point of `E'`, with the denominators cleared. -/
abbrev Maps (k : IsogenyMap F) (E' E : Weierstrass F) : Prop :=
  let x_num := k.k1; let x_den := k.k2 ++ [1]; let y_num := k.k3; let y_den := k.k4 ++ [1]
  [E'.b, E'.a, 0, 1] * y_num * y_num * x_den * x_den * x_den =
    (x_num * x_num * x_num + [E.a] * x_num * x_den * x_den + [E.b] * x_den * x_den * x_den) * y_den * y_den

variable {k : IsogenyMap F} {E' E : Weierstrass F} [DecidableEq K]

/-- 6.6.3, over any field that contains `F`. -/
theorem Maps.onCurve (h : k.Maps E' E) (σ : F →+* K) (P : K × K) (hP : (E'.map σ).OnCurve (some P)) :
    (E.map σ).OnCurve ((k.map σ).iso_map P) := by
  obtain ⟨x, y⟩ := P
  have H := (show Hom σ from ⟨map_zero σ, map_add σ, map_mul σ⟩).eval x
  have e := congrArg (fun l => polynomial (l.map σ) x) h
  simp only [H.add, H.mul] at e
  simp only [List.map_append, List.map, map_one, map_zero] at e
  rw [iso_map]
  split
  · trivial
  · rename_i n
    obtain ⟨_, _⟩ := not_or.1 n
    simp only [Weierstrass.OnCurve, Weierstrass.map, map] at *
    generalize polynomial (k.k1.map σ) x = xn, polynomial (k.k2.map σ ++ [1]) x = xd,
      polynomial (k.k3.map σ) x = yn, polynomial (k.k4.map σ ++ [1]) x = yd at *
    simp only [polynomial, List.foldr] at e
    field_simp
    linear_combination e + yn ^ 2 * xd ^ 3 * hP

end IsogenyMap

private theorem onCurve [DecidableEq F] {k : IsogenyMap F} {E' E : Weierstrass F} (h : k.Maps E' E) (P : F × F)
    (hP : E'.OnCurve (some P)) : E.OnCurve (k.iso_map P) := by
  simpa [IsogenyMap.map, Weierstrass.map] using h.onCurve (.id F) P hP

/-- 8.7. -/
abbrev secp256k1.E' : Weierstrass secp256k1.F := ⟨A', B'⟩
instance : secp256k1.E.Smooth := ⟨by decide +kernel, by decide +kernel⟩
instance : secp256k1.E'.Smooth := ⟨by decide +kernel, by decide +kernel⟩

/-- 8.8.1. -/
abbrev BLS12381G1.E' : Weierstrass BLS12381G1.F := ⟨A', B'⟩
instance : BLS12381G1.E.Smooth := ⟨by decide +kernel, by decide +kernel⟩
instance : BLS12381G1.E'.Smooth := ⟨by decide +kernel, by decide +kernel⟩

/-- 8.8.2. -/
abbrev BLS12381G2.E' : Weierstrass BLS12381G2.F := ⟨A', B'⟩
instance : BLS12381G2.E.Smooth := ⟨by decide +kernel, by decide +kernel⟩
instance : BLS12381G2.E'.Smooth := ⟨by decide +kernel, by decide +kernel⟩

/-- E.1. -/
theorem secp256k1.iso_map_onCurve : ∀ P, E'.OnCurve (some P) → E.OnCurve (isogeny.iso_map P) :=
  (onCurve (show isogeny.Maps E' E by decide +kernel) :)

/-- E.2. -/
theorem BLS12381G1.iso_map_onCurve : ∀ P, E'.OnCurve (some P) → E.OnCurve (isogeny.iso_map P) :=
  (onCurve (show isogeny.Maps E' E by decide +kernel) :)

/-- E.3. -/
theorem BLS12381G2.iso_map_onCurve : ∀ P, E'.OnCurve (some P) → E.OnCurve (isogeny.iso_map P) :=
  (onCurve (show isogeny.Maps E' E by decide +kernel) :)

end Standards.Rfc9380
