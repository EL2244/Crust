import PlainMinRank.Rules.Pads
import Shared.LinearAlgebra.Blocks

/-!
# The laws of uniform noise

A uniform compression family is the sum of two independent parts, one with a common left factor and one with a common right
factor. When independent samples are added, their inner dimensions add up.
-/

noncomputable section
namespace PlainMinRank.Noise
open Complexity Matrix

/-! ## Sums of independent samples -/

section
variable {Ω Ω' V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- A surjective affine map takes the uniform law to the uniform law. -/
theorem law_of_onto [Finite V] [Finite W] (f : V → W) (onto : Function.Surjective f) (hf : Affine f := by affine) :
    law f = unif W := by
  obtain ⟨ℓ, c, h⟩ := hf
  obtain rfl : f = fun x => ℓ x + c := funext h
  have : Function.Surjective ℓ := fun y => (onto (y + c)).imp fun _ => add_right_cancel
  exact (law_comp (law_of_surjective ℓ this) (· + c)).trans (law_add_right c)

theorem plus_comm (μ ν : Law V) : plus μ ν = plus ν μ := by
  unfold plus
  same_law x y
  exact add_comm x y

theorem plus_assoc (μ ν ρ : Law V) : plus (plus μ ν) ρ = plus μ (plus ν ρ) := by
  unfold plus
  same_law x y z
  exact add_assoc x y z

theorem plus_plus_comm (μ ν μ' ν' : Law V) : plus (plus μ ν) (plus μ' ν') = plus (plus μ μ') (plus ν ν') := by
  rw [plus_assoc, ← plus_assoc ν, plus_comm ν, plus_assoc, plus_assoc]

theorem plus_zero (μ : Law V) : plus μ (.pure 0) = μ := by simp [plus]

theorem map_plus (μ ν : Law V) (f : V → W) (hf : ∀ x y, f (x + y) = f x + f y) :
    (plus μ ν).map f = plus (μ.map f) (ν.map f) := by
  unfold plus
  same_law x y
  exact hf x y

theorem plus_bind (μ : Law Ω) (μ' : Law Ω') (f : Ω → Law V) (f' : Ω' → Law V) :
    plus (μ.bind f) (μ'.bind f') = (μ.prod μ').bind fun ω => plus (f ω.1) (f' ω.2) := by
  unfold plus
  symm
  same_law

theorem sumOf_zero (ν : Law V) : sumOf 0 ν = .pure 0 := by simp [sumOf]

theorem sumOf_succ (n : ℕ) (ν : Law V) : sumOf (n + 1) ν = plus (sumOf n ν) ν := by
  rw [sumOf, sumOf, plus, Law.iid, Law.iid, Law.pi_finSnoc]
  same_law x y
  simp [Fin.sum_univ_castSucc]

end

/-! ## Noise with a common factor -/

variable {J J' p p' m m' κ κ' : Type}

/-- Transposes all members of a family. -/
def transposed (E : J → Matrix p m F2) : J → Matrix m p F2 := fun j => (E j)ᵀ

/-- Keeps some of the members, rows and columns. -/
def restrict (e : J' ↪ J) (f : p' ↪ p) (g : m' ↪ m) : (J → Matrix p m F2) →+ (J' → Matrix p' m' F2) :=
  .mk' (fun E j => (E (e j)).submatrix f g) fun _ _ => rfl

theorem restrict_onto (e : J' ↪ J) (f : p' ↪ p) (g : m' ↪ m) : Function.Surjective (restrict e f g) := fun E => by
  let place := e.prodMap (f.prodMap g)
  exact ⟨fun j => .of fun i k => Function.extend place (fun x => E x.1 x.2.1 x.2.2) 0 (j, i, k),
    funext fun j => Matrix.ext fun i k => place.injective.extend_apply (fun x => E x.1 x.2.1 x.2.2) 0 (j, i, k)⟩

variable [Finite J] [Fintype κ] [Fintype κ']

/-- Uniform noise with the common left factor `L`. -/
def withLeft [Finite m] (L : Matrix p κ F2) : Law (J → Matrix p m F2) := law fun (R : J → Matrix κ m F2) j => L * R j

/-- Uniform noise with the common right factor `X`. -/
def withRight [Finite p] (X : Matrix κ m F2) : Law (J → Matrix p m F2) := law fun (Y : J → Matrix p κ F2) j => Y j * X

section
variable [Finite m]

theorem withLeft_fromCols (L : Matrix p κ F2) (L' : Matrix p κ' F2) :
    (withLeft (L.fromCols L') : Law (J → Matrix p m F2)) = plus (withLeft L) (withLeft L') := by
  have := law_of_onto (fun (R : (J → Matrix κ m F2) × (J → Matrix κ' m F2)) j => (R.1 j).fromRows (R.2 j)) fun R =>
    ⟨(fun j => (R j).submatrix .inl id, fun j => (R j).submatrix .inr id), by ext j (i | i) k <;> rfl⟩
  rw [withLeft, ← law_comp this, plus, withLeft, withLeft]
  same_law R R'
  exact funext fun j => fromCols_mul_fromRows _ _ _ _

/-- The law depends only on the column space. -/
theorem withLeft_mul [DecidableEq κ] (L : Matrix p κ F2) {Q : Matrix κ κ' F2} {Q' : Matrix κ' κ F2} (h : Q * Q' = 1) :
    (withLeft (L * Q) : Law (J → Matrix p m F2)) = withLeft L := by
  have := law_of_onto (fun (R : J → Matrix κ' m F2) j => Q * R j) fun R =>
    ⟨fun j => Q' * R j, by simp only [← Matrix.mul_assoc, h, Matrix.one_mul]⟩
  rw [withLeft, withLeft, ← law_comp this]
  simp only [Matrix.mul_assoc]

theorem withLeft_submatrix (L : Matrix p κ F2) (e : κ' ≃ κ) :
    (withLeft (L.submatrix id e) : Law (J → Matrix p m F2)) = withLeft L := by
  rw [withLeft, ← law_comp (law_of_surjective _ (restrict_onto (.refl J) e.toEmbedding (.refl m)))]
  exact law_congr fun R => funext fun j => Matrix.ext fun i k => Equiv.sum_comp e fun c => L i c * R j c k

end

theorem withRight_eq [Finite p] (X : Matrix κ m F2) : (withRight X : Law (J → Matrix p m F2)) = (withLeft Xᵀ).map transposed := by
  rw [withRight, ← law_comp (law_of_onto (transposed : (J → Matrix κ p F2) → _) fun Y => ⟨transposed Y, rfl⟩), withLeft, law_map]
  exact law_congr fun R => funext fun j => (transpose_mul Xᵀ (R j)).symm

theorem withRight_fromRows [Finite p] (X : Matrix κ m F2) (X' : Matrix κ' m F2) :
    (withRight (X.fromRows X') : Law (J → Matrix p m F2)) = plus (withRight X) (withRight X') := by
  simp only [withRight_eq, transpose_fromRows, withLeft_fromCols]
  exact map_plus _ _ _ fun _ _ => rfl

variable [Finite p] [Finite m]

/-- Noise with a uniform common left factor of `a` columns. This is the noise of support learning. -/
def left (a : ℕ) : Law (J → Matrix p m F2) := (unif (Matrix p (Fin a) F2)).bind withLeft

/-- Noise with a uniform common right factor of `w` rows. -/
def right (w : ℕ) : Law (J → Matrix p m F2) := (unif (Matrix (Fin w) m F2)).bind withRight

/-- A uniform compression family with inner dimensions `(a, w)`. -/
def twoSided (a w : ℕ) : Law (J → Matrix p m F2) := plus (left a) (right w)

theorem right_eq (w : ℕ) : (right w : Law (J → Matrix p m F2)) = (left w).map transposed := by
  rw [right, ← law_of_onto (fun L : Matrix m (Fin w) F2 => Lᵀ) fun X => ⟨Xᵀ, rfl⟩, left, law_bind, Law.bind_map]
  exact Law.bind_congr _ fun L => withRight_eq Lᵀ

theorem left_zero : (left 0 : Law (J → Matrix p m F2)) = .pure 0 := by
  have (L : Matrix p (Fin 0) F2) : (withLeft L : Law (J → Matrix p m F2)) = .pure 0 :=
    (law_congr fun R => by ext; simp [Matrix.mul_apply]).trans (law_const 0)
  rw [left, funext this, Law.bind_const]

theorem left_add (a a' : ℕ) : (left (a + a') : Law (J → Matrix p m F2)) = plus (left a) (left a') := by
  have e : Fin (a + a') ≃ Fin a ⊕ Fin a' := Fintype.equivOfCardEq (by simp)
  have := law_of_onto (fun L : Matrix p (Fin a) F2 × Matrix p (Fin a') F2 => (L.1.fromCols L.2).submatrix id e) fun L =>
    ⟨(L.submatrix id fun c => e.symm (.inl c), L.submatrix id fun c => e.symm (.inr c)), by
      ext i c
      obtain ⟨c | c, rfl⟩ := e.symm.surjective c <;> simp⟩
  rw [left, ← this, law_bind, left, left, plus_bind, unif_prod_unif]
  simp only [withLeft_submatrix, withLeft_fromCols]

theorem twoSided_zero : (twoSided 0 0 : Law (J → Matrix p m F2)) = .pure 0 := by
  rw [twoSided, right_eq, left_zero, left_zero]
  exact plus_zero _

theorem twoSided_add (a w a' w' : ℕ) :
    (twoSided (a + a') (w + w') : Law (J → Matrix p m F2)) = plus (twoSided a w) (twoSided a' w') := by
  simp only [twoSided, right_eq, left_add]
  rw [map_plus _ _ transposed fun _ _ => rfl, plus_plus_comm]

variable [Finite J'] [Finite p'] [Finite m']

theorem map_restrict_left (e : J' ↪ J) (f : p' ↪ p) (g : m' ↪ m) (a : ℕ) : (left a).map (restrict e f g) = left a := by
  have rows := law_of_onto (fun L : Matrix p (Fin a) F2 => L.submatrix f id) fun L =>
    (restrict_onto (.refl Unit) f (.refl (Fin a)) fun _ => L).elim fun E h => ⟨E (), congrFun h ()⟩
  rw [left, left, ← rows, law_bind, Law.bind_map]
  refine Law.bind_congr _ fun L => ?_
  rw [withLeft, withLeft, ← law_comp (law_of_surjective _ (restrict_onto e (.refl (Fin a)) g))]
  rfl

theorem map_restrict_twoSided (e : J' ↪ J) (f : p' ↪ p) (g : m' ↪ m) (a w : ℕ) :
    (twoSided a w).map (restrict e f g) = twoSided a w := by
  rw [twoSided, map_plus _ _ _ (map_add _), map_restrict_left, twoSided, right_eq, right_eq, ← map_restrict_left e g f]
  rfl

end PlainMinRank.Noise
