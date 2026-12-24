import Superlinear.LinearSystems.Characters
import Superlinear.LinearSystems.TallMatrices
import Shared.LinearAlgebra.RankNormalForm

/-! # From a form of high rank to the inner product (Section 21.3, Step 3)

After a change of basis, a bilinear form `Ξ` of rank at least `w` on words of `m` bits is the inner product of the first
`w` coordinates, plus a form in the others. We fix the others. Whatever is correlated with the sum of the form over all
positions is then correlated with the inner product of the permuted words. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

variable {m w s : ℕ} {P : Type} [Fintype P]

/-! ## One word -/

/-- The rows of `U` and the columns of `V` are the first `w` vectors of the two new bases. -/
theorem exists_bases {Ξ : Square m} (rank : w ≤ Ξ.rank) :
    ∃ (U : Matrix (Fin w) (Fin m) F2) (V : Matrix (Fin m) (Fin w) F2), U * Ξ * V = 1 := by
  obtain ⟨U, V, one⟩ := (rank_le_rank_iff (A := Ξ) (B := (1 : Square w))).1 (by simpa using rank)
  exact ⟨U, V, one.symm⟩

/-- If `U * V = 1`, then `y ᵥ* V` consists of the coordinates of `y` along the `w` rows of `U`. This replaces them by
`a`. -/
def overwrite (U : Matrix (Fin w) (Fin m) F2) (V : Matrix (Fin m) (Fin w) F2) (y : Word m) (a : Word w) : Word m :=
  a ᵥ* U + (y + y ᵥ* V ᵥ* U)

/-- Overwriting uniform words with uniform coordinates leaves them uniform. -/
theorem ex_overwrite (U : Matrix (Fin w) (Fin m) F2) (V : Matrix (Fin m) (Fin w) F2) (f : (P → Word m) → ℝ) :
    ((unif (P → Word m)).ex fun Y => (unif (P → Word w)).ex fun a => f fun p => overwrite U V (Y p) (a p)) =
      (unif (P → Word m)).ex f := calc
  _ = (unif (P → Word m)).ex fun Y => (unif (P → Word w)).ex fun a => f (Y + fun p => a p ᵥ* U) := by
    refine Law.ex_congr _ fun Y => Eq.trans (Law.ex_congr _ fun a => congrArg f (funext fun p => ?_))
      (ex_unif_comp (law_add_right fun p => Y p ᵥ* V) fun a => f (Y + fun p => a p ᵥ* U))
    simp only [overwrite, Pi.add_apply, add_vecMul]
    exact add_left_comm _ _ _
  _ = _ := by
    rw [Law.ex_comm]
    exact (Law.ex_congr _ fun a => ex_unif_comp (law_add_right _) f).trans (Law.ex_const _ _)

/-- In the new coordinates the form is the inner product, plus a term that does not depend on them. -/
theorem overwrite_form {U : Matrix (Fin w) (Fin m) F2} {V : Matrix (Fin m) (Fin w) F2} {Ξ : Square m}
    (h : U * Ξ * V = 1) (y z : Word m) (a b : Word w) :
    overwrite U (Ξ * V) y a ⬝ᵥ Ξ *ᵥ overwrite Vᵀ (U * Ξ)ᵀ z b =
      a ⬝ᵥ b + overwrite U (Ξ * V) y 0 ⬝ᵥ Ξ *ᵥ overwrite Vᵀ (U * Ξ)ᵀ z 0 := by
  have left (a : Word w) : a ᵥ* U ᵥ* (Ξ * V) = a := by rw [vecMul_vecMul, ← Matrix.mul_assoc, h, vecMul_one]
  have right (b : Word w) : (U * Ξ) *ᵥ V *ᵥ b = b := by rw [mulVec_mulVec, h, one_mulVec]
  have first (y : Word m) : y ⬝ᵥ Ξ *ᵥ V *ᵥ b = y ᵥ* (Ξ * V) ⬝ᵥ b := by rw [mulVec_mulVec, dotProduct_mulVec]
  have second (z : Word m) : a ᵥ* U ⬝ᵥ Ξ *ᵥ z = a ⬝ᵥ (U * Ξ) *ᵥ z := by rw [← dotProduct_mulVec, mulVec_mulVec]
  -- What is left of `y` and `z` is orthogonal to the new basis vectors on the other side.
  have restY : (y + y ᵥ* (Ξ * V) ᵥ* U) ᵥ* (Ξ * V) = 0 := by rw [add_vecMul, left, LinearBits.add_self]
  have restZ : (U * Ξ) *ᵥ (z + V *ᵥ (U * Ξ) *ᵥ z) = 0 := by rw [mulVec_add, right, LinearBits.add_self]
  simp only [overwrite, vecMul_transpose, zero_vecMul, mulVec_zero, zero_add]
  generalize y + y ᵥ* (Ξ * V) ᵥ* U = y₀ at restY
  generalize z + V *ᵥ (U * Ξ) *ᵥ z = z₀ at restZ
  rw [mulVec_add, dotProduct_add, first, add_vecMul, left, restY, add_zero, add_dotProduct, second, restZ,
    dotProduct_zero, zero_add]

/-- Overwriting fixed words is a product with a fixed matrix, and the addition of a constant. -/
theorem hasCirc_overwrite (multiply : Multiplies P (Fin m) (Fin m) s) (hw : w ≤ m) (U : Matrix (Fin w) (Fin m) F2)
    (V : Matrix (Fin m) (Fin w) F2) (Y : P → Word m) :
    HasCirc (fun (a : P → Word w) p => overwrite U V (Y p) (a p)) (s + Fintype.card P * m) :=
  ((multiply.shrink (R := P) (I := Fin w) (J := Fin m) le_rfl (by simpa using hw) le_rfl U).add
    ((IsProj.const fun p => Y p + Y p ᵥ* V ᵥ* U).hasCirc (s := 0))).mono (by simp)

/-! ## Both arrays -/

section
variable (Ξ : Square m) (U : Matrix (Fin w) (Fin m) F2) (V : Matrix (Fin m) (Fin w) F2)

/-- The words of `m` bits that have the first `w` coordinates `short`, and the other coordinates of `rest`. -/
def widen (rest : TwoArrays P m) (short : TwoArrays P w) : TwoArrays P m :=
  (fun p => overwrite U (Ξ * V) (rest.1 p) (short.1 p), fun p => overwrite Vᵀ (U * Ξ)ᵀ (rest.2 p) (short.2 p))

/-- Uniform parts make uniform words. -/
theorem ex_widen (f : TwoArrays P m → ℝ) :
    (unif _).ex f = (unif _).ex fun rest => (unif _).ex fun short => f (widen Ξ U V rest short) := by
  simp only [ex_unif_pair]
  rw [← ex_overwrite U (Ξ * V) fun Y => (unif _).ex fun Z => f (Y, Z)]
  refine Law.ex_congr _ fun Y => Eq.trans (Law.ex_congr _ fun a => ?_) (Law.ex_comm _ _ _)
  exact (ex_overwrite Vᵀ (U * Ξ)ᵀ fun Z => f (_, Z)).symm

theorem hasCirc_widen (multiply : Multiplies P (Fin m) (Fin m) s) (hw : w ≤ m) (rest : TwoArrays P m) :
    HasCirc (widen Ξ U V rest) (2 * (s + Fintype.card P * m)) :=
  (((hasCirc_overwrite multiply hw _ _ _).comp_proj IsProj.id.fst).prodMk
    ((hasCirc_overwrite multiply hw _ _ _).comp_proj IsProj.id.snd)).mono (by omega)

variable {Ξ U V}

/-- Up to a sign that does not depend on the short words, the character is the sign of their inner product. -/
theorem character_widen (bases : U * Ξ * V = 1) (π : P → P) (rest : TwoArrays P m) : ∃ b : F2, ∀ short,
    character Ξ (outerSum (widen Ξ U V rest short).1 fun p => (widen Ξ U V rest short).2 (π p)) =
      bitSign (∑ p, short.1 p ⬝ᵥ short.2 (π p)) * bitSign b := by
  refine ⟨∑ p, overwrite U (Ξ * V) (rest.1 p) 0 ⬝ᵥ Ξ *ᵥ overwrite Vᵀ (U * Ξ)ᵀ (rest.2 (π p)) 0, fun short => ?_⟩
  rw [character_outerSum, ← bitSign_add, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun p _ => overwrite_form bases _ _ _ _)

end

/-- **The change of basis.** Let a random `σ` give the permutation `π σ`, and let `F` be correlated with the character
`Ξ` of the matrix `∑ p, Y p ⊗ Z (π p)`. Then a small circuit turns words of `w` bits into words of `m` bits, so that `F`
has at least the same mean correlation with the inner product of the short words. -/
theorem exists_change_of_basis {S : Type} (ν : Law S) (π : S → P → P) (F : S → TwoArrays P m → ℝ) {Ξ : Square m}
    (rank : w ≤ Ξ.rank) (multiply : Multiplies P (Fin m) (Fin m) s) :
    ∃ long : TwoArrays P w → TwoArrays P m, HasCirc long (2 * (s + Fintype.card P * m)) ∧
      |ν.ex fun σ => (unif (TwoArrays P m)).ex fun YZ => F σ YZ * character Ξ (outerSum YZ.1 fun p => YZ.2 (π σ p))| ≤
        ν.ex fun σ => |(unif (TwoArrays P w)).ex fun YZ => F σ (long YZ) * bitSign (∑ p, YZ.1 p ⬝ᵥ YZ.2 (π σ p))| := by
  obtain ⟨U, V, bases⟩ := exists_bases rank
  -- Fix the other coordinates so that the mean correlation does not decrease.
  obtain ⟨rest, best⟩ := (unif (TwoArrays P m)).exists_ex_le fun rest => ν.ex fun σ =>
    |(unif _).ex fun YZ => F σ (widen Ξ U V rest YZ) * bitSign (∑ p, YZ.1 p ⬝ᵥ YZ.2 (π σ p))|
  refine ⟨widen Ξ U V rest, hasCirc_widen Ξ U V multiply (rank.trans (rank_le_width Ξ)) rest, le_trans ?_ best⟩
  -- By the triangle inequality, it is enough to compare the two sides for fixed `σ` and fixed other coordinates.
  rw [Law.ex_comm (unif _) ν]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun σ => ?_)
  rw [ex_widen Ξ U V fun YZ => F σ YZ * character Ξ (outerSum YZ.1 fun p => YZ.2 (π σ p))]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun rest => ?_)
  -- There they differ by a sign.
  obtain ⟨b, sign⟩ := character_widen bases (π σ) rest
  simp only [sign, ← mul_assoc, Law.ex_mul_const, abs_mul, abs_bitSign, mul_one, le_refl]

end Superlinear.LinearSystems
