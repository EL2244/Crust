import DualDistance.Background.Filtration
import DualDistance.Background.SquareField

/-!
# Matrices of skew polynomials

Skew polynomials `∑ τⁱ tᵢ` are multiplied by the rules `t τ = τ tʳ` and `τ ^ (m + 1) = 0`. We write a `2 × 2` matrix of
them as an ordinary matrix with `(m + 1)²` blocks of size two, by letting it act from the left on the basis
`1, τ, …, τᵐ`. So `τ` moves each block down by one place, and `t` is diagonal with the entries `t, tʳ, t ^ r², …`. The
paper acts from the right, which exchanges the roles of the even and the odd degrees.
-/

noncomputable section
namespace DualDistance
open Finset

/-- `K` has `Q = r ^ 4` elements, and `r` is a power of two. -/
class QuarticField (K : Type) [Field K] [Fintype K] (r : outParam ℕ) : Prop where
  exists_eq_two_pow : ∃ j, r = 2 ^ j
  card_eq : Fintype.card K = r ^ 4

variable (K : Type) {R R' : Type} {r : ℕ} [Field K] [Fintype K] [hK : QuarticField K r]
  [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']

namespace QuarticField
include hK

theorem squareField : SquareField K (r ^ 2) :=
  ⟨hK.exists_eq_two_pow.elim fun j hj => ⟨j * 2, by rw [hj, pow_mul]⟩, by rw [hK.card_eq, ← pow_mul]⟩

theorem add_self {V : Type} [AddCommGroup V] [Module K V] (x : V) : x + x = 0 := (squareField K).add_self K x

protected theorem add_pow (x y : R) (i : ℕ) : (x + y) ^ r ^ i = x ^ r ^ i + y ^ r ^ i := by
  obtain ⟨j, hj⟩ := hK.exists_eq_two_pow
  rw [hj, ← pow_mul, (squareField K).add_pow_two_pow K]

end QuarticField

namespace Skew

/-- A scalar is raised to the power `r ^ i` when it passes `τⁱ`. -/
def twist (i : ℕ) : R →+* R where
  toFun x := x ^ r ^ i
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := by simpa using QuarticField.add_pow K (0 : R) 0 i
  map_add' x y := QuarticField.add_pow K x y i

theorem twist_apply (i : ℕ) (x : R) : twist K i x = x ^ r ^ i := rfl

theorem twist_twist (i j : ℕ) (x : R) : twist K i (twist K j x) = twist K (i + j) x := by
  simp only [twist_apply, ← pow_mul, ← pow_add, add_comm]

/-- A row or column is given by a power of `τ` and a place in the block. -/
abbrev Index (m : ℕ) : Type := Fin (m + 1) × Fin 2

/-- The coefficients of a matrix of skew polynomials are `2 × 2` matrices. -/
abbrev Block (R : Type) : Type := Matrix (Fin 2) (Fin 2) R

/-- The ring in which the matrices of skew polynomials lie. -/
abbrev Mat (m : ℕ) (R : Type) : Type := Matrix (Index m) (Index m) R

variable (m : ℕ)

/-- The matrix `∑ τʲ c j`. -/
def ofCoeffs : (ℕ → Block R) →+ Mat m R where
  toFun c := .of fun p p' => if (p'.1 : ℕ) ≤ p.1 then twist K p'.1 (c (p.1 - p'.1) p.2 p'.2) else 0
  map_zero' := by ext; simp
  map_add' c c' := by
    ext p p'
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, map_add]
    split_ifs <;> simp

/-- The matrix `τʲ X`. -/
def term (j : ℕ) : Block R →+ Mat m R where
  toFun X := ofCoeffs K m (Pi.single j X)
  map_zero' := by simp
  map_add' X X' := by rw [Pi.single_add, map_add]

variable {K m}

theorem ofCoeffs_apply (c : ℕ → Block R) (p p' : Index m) :
    ofCoeffs K m c p p' = if (p'.1 : ℕ) ≤ p.1 then twist K p'.1 (c (p.1 - p'.1) p.2 p'.2) else 0 := rfl

theorem term_eq (j : ℕ) (X : Block R) : term K m j X = ofCoeffs K m (Pi.single j X) := rfl

theorem term_apply (j : ℕ) (X : Block R) (p p' : Index m) :
    term K m j X p p' = if p.1 = p'.1 + j then twist K p'.1 (X p.2 p'.2) else 0 := by
  rw [term_eq, ofCoeffs_apply, Pi.single_apply]
  split_ifs <;> first | omega | simp

theorem ofCoeffs_congr {c c' : ℕ → Block R} (h : ∀ j ≤ m, c j = c' j) : ofCoeffs K m c = ofCoeffs K m c' := by
  ext p p'
  rw [ofCoeffs_apply, ofCoeffs_apply, h _ (by omega)]

/-- The rule for multiplying: `τⁱ Y τʲ X = τ ^ (i + j) Y ^ (r ^ j) X`. -/
theorem ofCoeffs_mul_term (c : ℕ → Block R) (j : ℕ) (X : Block R) :
    ofCoeffs K m c * term K m j X = ofCoeffs K m fun k => if j ≤ k then (c (k - j)).map (twist K j) * X else 0 := by
  ext ⟨i, a⟩ ⟨i', a'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ofCoeffs_apply, term_apply]
  by_cases h : i' + j ≤ i
  · rw [Fintype.sum_eq_single ⟨i' + j, h.trans_lt i.2⟩ fun l hl => by simp [Fin.val_ne_of_ne hl],
      ite_eq_left (by omega : (i' : ℕ) ≤ i), ite_eq_left (by omega : j ≤ i - i')]
    simp [h, Matrix.mul_apply, twist_twist, Nat.sub_sub]
  · rw [sum_eq_zero fun l _ => sum_eq_zero fun _ _ => by split_ifs <;> first | omega | simp]
    split_ifs <;> first | omega | simp

theorem term_mul_term (i j : ℕ) (Y X : Block R) :
    term K m i Y * term K m j X = term K m (i + j) (Y.map (twist K j) * X) := by
  rw [term_eq i, ofCoeffs_mul_term, term_eq]
  congr 1
  funext k
  simp only [Pi.single_apply]
  split_ifs <;> first | omega | simp

@[simp] theorem term_zero_one : term K m 0 (1 : Block R) = 1 := by
  ext ⟨i, a⟩ ⟨i', a'⟩
  simp only [term_apply, Matrix.one_apply, add_zero, Fin.val_inj, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem term_map (f : R →ₐ[K] R') (j : ℕ) (X : Block R) : (term K m j X).map f = term K m j (X.map f) := by
  ext p p'
  simp only [Matrix.map_apply, term_apply, twist_apply, apply_ite f, map_pow, map_zero]

theorem term_mem {𝓕 : Filtration K R} (j : ℕ) {X : Block R} (hX : ∀ a a', X a a' ∈ 𝓕 0) :
    term K m j X ∈ 𝓕.matrix (Index m) 0 := fun p p' => by
  rw [term_apply]
  split_ifs
  exacts [𝓕.mono (𝓕.pow_mem (hX _ _) _) (by simp), Submodule.zero_mem _]

/-- The coefficient of `τʲ` stands in the first column of blocks. -/
def coeff (A : Mat m R) (j : ℕ) : Block R := if h : j < m + 1 then .of fun a a' => A (⟨j, h⟩, a) (0, a') else 0

theorem coeff_ofCoeffs (c : ℕ → Block R) {j : ℕ} (hj : j ≤ m) : coeff (ofCoeffs K m c) j = c j := by
  ext a a'
  simp [coeff, Nat.lt_succ_of_le hj, ofCoeffs_apply, twist_apply]

end Skew
end DualDistance
