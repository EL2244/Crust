import Foundations.Math.Roots
import LearningDnf.Identity.Tools
import ThreeXors.Pads.TwoPartDecomposition.BilinearMapFromDerivatives
import ThreeXors.Pads.TwoPartDecomposition.DecodingFromTiles
import ThreeXors.Pads.TwoPartDecomposition.IsolatingOneProduct
import ThreeXors.Pads.TwoPartDecomposition.ParityCheckMatrices

/-! # Exposing maps of all lengths

*Three XORs* constructs exposing bilinear maps (`IsMask`) between strings that are indexed by two cubes of the same
dimension. We choose the sides and the dimension so that the cubes just contain a given long string and a given short
one. -/

noncomputable section
namespace LearningDnf.Identity.Masks
open Pke Filter Finset Function Pke.NormalForm Pke.LookupMatrices

theorem pull_inv {I P : Type} {e : I → P} (he : Injective e) (t : I → F2) (i : I) : pull (inv e) t (e i) = t i := by
  rw [pull_apply, (inv_iff he).2 rfl]; rfl

/-- Both arguments may be shortened and the output lengthened. -/
theorem pad {P P' L₀ I J L : Type} [Fintype P] [Fintype P'] [Fintype L₀] [Fintype I] [Fintype J] [Fintype L] {γ : ℕ}
    {B₀ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L₀ → F2)} (h : IsMask γ B₀) (hI : Fintype.card I ≤ Fintype.card P)
    (hJ : Fintype.card J ≤ Fintype.card P') (hL : Fintype.card L₀ ≤ Fintype.card L) :
    ∃ B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2), IsMask γ B := by
  classical
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hI
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hJ
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hL
  refine ⟨(B₀.compl₁₂ (pull (inv a)) (pull (inv b))).compr₂ (pull (inv c)), fun ℓ S hS => ?_⟩
  obtain ⟨Q, card, mon⟩ := lift (inv b) S fun j _ => by simp [imO, inv_iff b.injective]
  obtain ⟨V, hV⟩ := h (ℓ ∘ₗ LinearMap.funLeft F2 F2 a) Q (card ▸ hS)
  refine ⟨fun u ζ => V (pull (inv b) u) fun o => ζ (c o), fun t w => ?_⟩
  have aff : IsAffine (pull (inv b) : (J → F2) → P' → F2) := IsProj.isAffine (.pi fun p => by
    simp only [pull_apply]
    cases inv b p
    · exact .const _
    · exact .apply _)
  refine (card ▸ (hV (pull (inv a) t) fun o => w (c o)).comp_affine aff).congr fun u => ?_
  rw [mon]
  refine congrArg₂ (· + ·) (congrArg _ (funext fun o => ?_)) (congrArg (· * _) (congrArg ℓ (funext fun i => ?_)))
  · exact congrArg (w (c o) + ·) (pull_inv c.injective _ o)
  · exact (pull_inv a.injective t i).symm

/-- A mask between subsets of two cubes of dimension q, with sides ν and 2^n. -/
theorem cube {s n ν q X : ℕ} (big : 300 ≤ s) (hn : n ≤ s * s + (s + 3)) (hq : n * q ≤ 2 ^ (s + 3)) (hq' : q ≤ 2 ^ (s + 3))
    (hν : (2 ^ n + ν) ^ q ≤ 2 ^ (s * s + (s + 3) + 2) * X) {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (hI : Fintype.card I ≤ ν ^ q) (hJ : Fintype.card J ≤ (2 ^ n) ^ q) (hL : 2 ^ s ^ 5 * X ≤ Fintype.card L) :
    ∃ B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2), IsMask (2 ^ (1064 * s ^ 5)) B := by
  obtain ⟨L₀, _, B, mask, card⟩ := Halving.maskSt Halving.stepSt n ν q (s + 3) hq
  have sq : 300 * s ≤ s * s := Nat.mul_le_mul_right s big
  have n1 : 133 * (n + 1) ^ 2 * (s + 3 + 1) ≤ 1064 * s ^ 5 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ 2 * (s * s) by omega) 2))
      (show _ ≤ 2 * s by omega)).trans (le_of_eq (by ring))
  have n2 : (s + 3 + n + 1) * (33 * (n + 1)) + (s * s + (s + 3) + 2) ≤ s ^ 5 := by
    have a : (s + 3 + n + 1) * (33 * (n + 1)) ≤ 2 * (s * s) * (66 * (s * s)) := Nat.mul_le_mul (by omega) (by omega)
    have b : 2 * (s * s) * (66 * (s * s)) = 132 * (s * s * (s * s)) := by ring
    have c : 300 * (s * s * (s * s)) ≤ s * (s * s * (s * s)) := Nat.mul_le_mul_right _ big
    have d : s * s ≤ s * s * (s * s) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show s ^ 5 = s * (s * s * (s * s)) by ring]
    rw [b] at a
    generalize (s + 3 + n + 1) * (33 * (n + 1)) = x at a ⊢
    generalize s * (s * s * (s * s)) = y at c ⊢
    generalize s * s * (s * s) = z at a c d
    generalize s * s = u at d sq ⊢
    clear * - a c d sq big
    omega
  have base : q * 2 ^ n + 1 ≤ 2 ^ (s + 3 + n + 1) := by
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hq') ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  refine pad (mask.mono (two_pow_le n1)) (by simpa using hI) (by simpa using hJ) (card.trans (le_trans ?_ hL))
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left base _) hν).trans ?_
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (two_pow_le n2)

/-- Masks in both directions between a long string of X bits and a short one of Y bits, where s is about log log X. -/
theorem side {s l X Y : ℕ} (big : 300 ≤ s) (lo : s * s * s ≤ l) (hi : l < 2 ^ (s + 1)) (pos : 1 ≤ X) (hX : X ≤ 2 ^ (2 * l))
    (hY : 2 ^ (12 * (l / s)) * Y ≤ X) {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (hI : Fintype.card I ≤ X) (hJ : Fintype.card J ≤ Y) (hL : 2 ^ s ^ 5 * X ≤ Fintype.card L) :
    (∃ B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2), IsMask (2 ^ (1064 * s ^ 5)) B) ∧
      ∃ B : (J → F2) →ₗ[F2] (I → F2) →ₗ[F2] (L → F2), IsMask (2 ^ (1064 * s ^ 5)) B := by
  have sq : 300 * s ≤ s * s := Nat.mul_le_mul_right s big
  have cu : s * s * 300 ≤ s * s * s := Nat.mul_le_mul_left _ big
  obtain ⟨q, low, up⟩ := exists_le_pow_le_mul (Nat.one_lt_two_pow (show s * s + (s + 3) ≠ 0 by omega)) pos
  have hq : (s * s + (s + 3)) * q ≤ 3 * l := by
    have := up.trans (Nat.mul_le_mul_left _ hX)
    rw [← pow_mul, ← pow_add] at this
    have := (Nat.pow_le_pow_iff_right one_lt_two).1 this
    omega
  have l3 : 3 * l ≤ 2 ^ (s + 3) := by rw [show s + 3 = s + 1 + 2 from rfl, pow_add]; omega
  have q1 : s * s * q ≤ 3 * l := le_trans (Nat.mul_le_mul_right _ (by omega)) hq
  have q2 : q ≤ 2 ^ (s + 3) := ((Nat.le_mul_of_pos_left _ (by omega)).trans q1).trans l3
  have q3 : (s + 3) * q ≤ 12 * (l / s) := by
    have a := Nat.lt_mul_div_succ l (show 0 < s by omega)
    have b : 1 ≤ l / s := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have c : s * (s * q) ≤ s * (3 * (l / s + 1)) := by rw [← mul_assoc, mul_left_comm]; omega
    have d := Nat.le_of_mul_le_mul_left c (by omega)
    have e : (s + 3) * q ≤ 2 * s * q := Nat.mul_le_mul_right _ (by omega)
    rw [mul_assoc] at e
    omega
  have short : Y ≤ (2 ^ (s * s)) ^ q := by
    have := ((Nat.mul_le_mul_right Y (two_pow_le q3)).trans hY).trans low
    rw [pow_add, mul_pow, ← pow_mul 2 (s + 3), mul_comm] at this
    exact Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos _)
  have sum : (2 ^ (s * s) + 2 ^ (s * s + (s + 3))) ^ q ≤ 2 ^ (s * s + (s + 3) + 2) * X := by
    have a := one_add_pow_le (P := 2 ^ (s + 3)) (n := q) (θ := 1) (Nat.two_pow_pos _) (q2.trans (mul_one _).ge)
    rw [one_mul] at a
    rw [pow_add 2 _ 2, mul_right_comm]
    refine le_trans ?_ (Nat.mul_le_mul_right _ up)
    rw [pow_add 2 (s * s)]
    generalize 2 ^ (s + 3) = P at *
    generalize 2 ^ (s * s) = N at *
    calc (N + N * P) ^ q = N ^ q * (1 + P) ^ q := by rw [← mul_pow, mul_add, mul_one]
      _ ≤ N ^ q * (P ^ q * 2 ^ 2) := Nat.mul_le_mul_left _ a
      _ = _ := by rw [mul_pow, ← mul_assoc]
  exact ⟨cube big (Nat.le_add_right ..) (q1.trans l3) q2 sum (hI.trans low) (hJ.trans short) hL,
    cube big le_rfl (hq.trans l3) q2 (add_comm (2 ^ (s * s)) _ ▸ sum) (hJ.trans short) (hI.trans low) hL⟩

end LearningDnf.Identity.Masks
