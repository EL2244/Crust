import BeyondAlekhnovich.Statements
import Shared.LinearAlgebra.Rank
import Shared.Probability.Basic
import Shared.Complexity.Math.F2

/-!
# Decryption never fails (Section 2.2)

The array cancels, and what is left on top of the message is one combination of the members of each party's noise.
However many members there are, such a combination stays inside the border.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography

variable {J N u v : ℕ}

/-- **Border noise does not pile up.** -/
theorem IsBorderNoise.rank_combine {E : Fin J → Mat N} (h : IsBorderNoise u v E) (z : Str J) :
    (combine E z).rank ≤ u + v := by
  obtain ⟨P₁, P₂, h⟩ := h
  choose Q₁ Q₂ h using h
  have : combine E z = P₁ * combine Q₁ z + combine Q₂ z * P₂ := by
    simp only [combine, h, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [this]
  exact (Matrix.rank_add_le _ _).trans (add_le_add ((Matrix.rank_mul_le_left _ _).trans P₁.rank_le_width)
    ((Matrix.rank_mul_le_right _ _).trans P₂.rank_le_height))

theorem isBorderNoise_of_uniformBorder {E : Fin J → Mat N} (h : E ∈ (uniformBorder J N u v).support) :
    IsBorderNoise u v E := by
  obtain ⟨P₁, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨P₂, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨Q₁, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨Q₂, -, rfl⟩ := Law.mem_support_map.1 h
  exact ⟨P₁, P₂, fun j => ⟨Q₁ j, Q₂ j, rfl⟩⟩

/-- The public key that is made from the array `T`, the secret `s` and the noise `E`. -/
def publicKey (T : Fin J → Fin J → Mat N) (s : Str J) (E : Fin (J + 1) → Mat N) : Fin (J + 1) → Fin J → Mat N :=
  Fin.cons (combine T s + Fin.tail E) T

/-- The encryption of `μ` with the secret `z` and the noise `E'`. -/
def ciphertext (T : Fin (J + 1) → Fin J → Mat N) (μ : F2) (z : Str J) (E' : Fin (J + 1) → Mat N) : Fin (J + 1) → Mat N :=
  fun i => combine (T i) z + E' i + if i = 0 then μ • 1 else 0

theorem scheme_gen (D : Law (Fin (J + 1) → Mat N)) : (scheme J N D).gen =
    (unif (Fin J → Fin J → Mat N)).bind fun T => (unif (Str J)).bind fun s => D.map fun E => (publicKey T s E, s) := rfl

theorem scheme_enc (D : Law (Fin (J + 1) → Mat N)) (T : Fin (J + 1) → Fin J → Mat N) (μ : F2) :
    (scheme J N D).enc T μ = (unif (Str J)).bind fun z => D.map (ciphertext T μ z) := rfl

/-- Equation (2.1). -/
theorem array_cancels (T : Fin J → Fin J → Mat N) (s z : Str J) (E E' : Fin (J + 1) → Mat N) (μ : F2) :
    ciphertext (publicKey T s E) μ z E' 0 + combine (Fin.tail (ciphertext (publicKey T s E) μ z E')) s =
      μ • 1 + (combine E (Fin.cons 0 z) + combine E' (Fin.cons 1 s)) := by
  have array : ∑ j, ∑ i, z j • s i • T i j + ∑ i, ∑ j, s i • z j • T i j = 0 := by
    rw [Finset.sum_comm]
    simp only [smul_smul, mul_comm, F2.module_add_self]
  simp only [ciphertext, publicKey, combine, Fin.tail, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Fin.succ_ne_zero,
    ite_true, ite_false, add_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum, zero_smul, one_smul]
  rw [← array]
  abel

theorem always_correct : AlwaysCorrect := by
  intro J N D thin μ
  refine Law.ex_le_const_support _ fun key hkey => (Law.pr_eq_zero_iff.2 fun C hC => not_not.2 (congrArg some ?_)).le
  simp only [scheme_gen, scheme_enc, Law.mem_support_bind, Law.mem_support_map] at hkey hC
  obtain ⟨T, -, s, -, E, hE, rfl⟩ := hkey
  obtain ⟨z, -, E', hE', rfl⟩ := hC
  obtain ⟨u, v, border, width⟩ := thin E hE
  obtain ⟨u', v', border', width'⟩ := thin E' hE'
  have low := (Matrix.rank_add_le _ _).trans
    (add_le_add (border.rank_combine (Fin.cons 0 z)) (border'.rank_combine (Fin.cons 1 s)))
  dsimp only
  rw [array_cancels]
  generalize combine E (Fin.cons 0 z) + combine E' (Fin.cons 1 s) = noise at low ⊢
  obtain rfl | rfl := F2.eq_zero_or_one μ
  · rw [zero_smul, zero_add, ite_eq_left (by omega)]
  · have high := Matrix.rank_add_le (1 + noise) noise
    rw [add_assoc, F2.module_add_self, add_zero, Matrix.rank_one, Fintype.card_fin] at high
    rw [one_smul, ite_eq_right (by omega)]

theorem uniform_scheme_correct : UniformSchemeCorrect := fun _ _ _ =>
  always_correct _ _ _ fun _ h => ⟨_, _, isBorderNoise_of_uniformBorder h, by omega⟩

end BeyondAlekhnovich
