import Lueck.ManySolutions.Root
import Lueck.ManySolutions.Series
import Shared.Algebra.MvPolynomial.FiniteField

/-!
# The extension of a function on matrices

This is the heart of Proposition 5.1. It holds for any two families of matrices `I + t ^ e E` and `I + t ^ e' E'` whose
exponents satisfy `2e ≤ d e'` and `2e' q ≤ d e`. Fit the given values with a polynomial `φ` of high degree, expand
`φ(g W(x, y))`, and take a root. The size of the matrices affects the order of the root, but not the degree of the
result.
-/

noncomputable section

open Polynomial

namespace Lueck

open Plane

variable {F n R R' : Type} [Field F] [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
  (φ : MvPolynomial (n × n) F)

/-- The value of a polynomial at the entries of a matrix. -/
def atEntries (A : Matrix n n R) : R := MvPolynomial.aeval (fun ij : n × n => A ij.1 ij.2) φ

theorem dvd_atEntries_sub (A Z : Matrix n n R) (c : R) : c ∣ atEntries φ (A + c • Z) - atEntries φ A := by
  unfold atEntries
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add φ ψ hφ hψ => simpa only [map_add, add_sub_add_comm] using dvd_add hφ hψ
  | mul_X φ ij h => simpa only [map_mul] using dvd_mul_sub_mul h (by simp)

theorem exists_weightLE_atEntries (d e : ℕ) :
    ∃ D : ℕ, ∀ A : Matrix n n F[X][X], EntriesLE d e A → WeightLE d D (atEntries φ A) := by
  unfold atEntries
  induction φ using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun A _ => by rw [MvPolynomial.aeval_C]; exact .const a⟩
  | add φ ψ hφ hψ =>
    obtain ⟨D, h⟩ := hφ
    obtain ⟨D', h'⟩ := hψ
    exact ⟨D + D', fun A hA => by rw [map_add]; exact ((h A hA).mono (by omega)).add ((h' A hA).mono (by omega))⟩
  | mul_X φ ij hφ =>
    obtain ⟨D, h⟩ := hφ
    exact ⟨D + e, fun A hA => by rw [map_mul, MvPolynomial.aeval_X]; exact (h A hA).mul (hA _ _)⟩

variable [Fintype n] [DecidableEq n]

theorem map_atEntries (f : R →ₐ[F] R') (A : Matrix n n R) : f (atEntries φ A) = atEntries φ (f.mapMatrix A) :=
  MvPolynomial.comp_aeval_apply _ f φ

/-- A matrix over `F` as a matrix of constant polynomials. -/
abbrev constant : Matrix n n F →ₐ[F] Matrix n n F[X][X] := (Algebra.ofId F F[X][X]).mapMatrix

variable [Fintype F] {p d : ℕ}

/-- A root of high enough order has degree at most `d` along every line in the direction of `x`. -/
theorem Step.exists_root_mem (u : Step p F n) (d : ℕ) : ∃ D, ∀ k ≥ D, ∀ A, u.Follows d (Fintype.card F ^ k) A → ∀ g b,
    (fun t : F => root (Fintype.card F ^ k) t b (atEntries φ (constant (g * u.eval t) * A))) ∈
      degreeAtMost F d := by
  obtain ⟨D, hD⟩ := exists_weightLE_atEntries φ d u.e
  refine ⟨D, ?_⟩
  rintro k hk _ ⟨V, ⟨Z, rfl⟩, weight, translate⟩ g b
  have step (t : F) : atEntries φ (constant (g * u.eval t) * V) = shift t (atEntries φ (constant g * V)) := by
    have fixed : (shift t).mapMatrix (constant g) = constant g := Matrix.ext fun _ _ => (shift t).commutes _
    rw [map_atEntries, map_mul, map_mul, fixed, translate, Step.map_eval, mul_assoc]
    rfl
  simp only [mul_add, Matrix.mul_smul, root_congr _ _ (dvd_atEntries_sub φ _ _ _), step]
  exact root_shift_mem rfl (hD _ (((EntriesLE.const g).mul weight).mono (zero_add _).le))
    (hk.trans_lt (Nat.lt_pow_self Fintype.one_lt_card)) b

/-- Every function of a matrix is the value at the origin of a function `f` of a matrix and a position that has
degree at most `d` along all rows and columns. -/
theorem Step.exists_extension [Fact p.Prime] [CharP F p] (u v : Step p F n) (rows : 2 * u.e ≤ d * v.e)
    (columns : 2 * v.e * Fintype.card F ≤ d * u.e) (given : Matrix n n F → F) :
    ∃ f : Matrix n n F → F → F → F, (∀ g, f g 0 0 = given g) ∧
      (∀ g b, (fun t => f (g * u.eval t) t b) ∈ degreeAtMost F d) ∧
      (∀ g a, (fun t => f (g * v.eval t) a t) ∈ degreeAtMost F d) := by
  obtain ⟨φ, -, fits⟩ := hasDegreeLE_card fun z : n × n → F => given (.of fun i j => z (i, j))
  obtain ⟨k₁, alongRows⟩ := u.exists_root_mem φ d
  obtain ⟨k₂, alongColumns⟩ := v.exists_root_mem φ d
  let k := max k₁ k₂
  refine ⟨fun g a b => root (Fintype.card F ^ k) a b (atEntries φ (constant g * W u v k x y)),
    fun g => ?_, ?_, fun g a => ?_⟩
  · have fixed : (aevalAeval (0 : F) 0).mapMatrix (constant g) = g :=
      Matrix.ext fun i j => (aevalAeval (R := F) (0 : F) 0).commutes (g i j)
    simp only [root_origin (pow_pos Fintype.card_pos k)]
    rw [map_atEntries, map_mul, fixed, map_W, x, y, aevalAeval_X, aevalAeval_Y, W_zero, mul_one]
    exact (fits fun ij => g ij.1 ij.2).symm
  · exact alongRows k (le_max_left _ _) _ (follows_rows u v rows k)
  · let swap := (Bivariate.swap (R := F)).toAlgHom
    have exchange (g : Matrix n n F) :
        Bivariate.swap (R := F) (atEntries φ (constant g * W u v k x y)) = atEntries φ (constant g * W u v k y x) := by
      have fixed : swap.mapMatrix (constant g) = constant g := Matrix.ext fun _ _ => swap.commutes _
      refine (map_atEntries φ swap _).trans ?_
      rw [map_mul, fixed, map_W, show swap x = y from Bivariate.swap_X, show swap y = x from Bivariate.swap_Y]
    simpa only [← root_swap a, exchange] using alongColumns k (le_max_right _ _) _ (follows_columns u v columns k) g a

end Lueck
