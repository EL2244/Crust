import CipherToDecoding.LowerBound.Order
import Shared.LinearAlgebra.Determinant
import Shared.Probability.Fourier.Bias
import Shared.Probability.RandomLinear

/-!
# A set of order one has an unbiased sum one round later

Lemma 17.6(b). A balanced quadratic function is flipped by some shift `Δ`. Adding `(ℓ ⬝ᵥ v) Δ` to every output `v` of
the random matrix keeps its distribution, and changes the sum over the set by a nearly unbiased bit.
-/

noncomputable section
namespace CipherToDecoding.LowerBound
open Complexity Finset Function Matrix

variable {I : Type} [Fintype I] {n : ℕ} [NeZero n] {w : I → F2} {x : I → Block n} {g : Block n → F2}

/-- Some derivative of `g` is the constant 1. -/
def HasFlip (g : Block n → F2) : Prop := ∃ Δ, ∀ v, g (v + Δ) = g v + 1

/-- This holds for every balanced function of degree two, since the biases of its derivatives have mean zero. -/
theorem hasFlip_of_balanced (deg : DegLE g 2) (balanced : ((unif (Block n)).ex fun v => bitSign (g v)) = 0) :
    HasFlip g := by
  by_contra none
  have nonneg (Δ) : 0 ≤ (unif (Block n)).ex fun v => bitSign (g (v + Δ)) * bitSign (g v) := by
    obtain ⟨v, hv⟩ := not_forall.1 fun h => none ⟨Δ, h⟩
    have often := LowDegree.le_pr_one ((LowDegree.derivative deg Δ).add (.const 1)) (x := v)
      ((by decide : ∀ a b : F2, a ≠ b + 1 → a + b + 1 = 1) _ _ hv)
    rw [Law.pr_congr _ fun v => (by decide : ∀ a b : F2, a + b + 1 = 1 ↔ a = b) (g (v + Δ)) (g v)] at often
    rw [Law.ex_bitSign_mul]
    linarith
  have mean : ((unif (Block n)).ex fun Δ => (unif (Block n)).ex fun v => bitSign (g (v + Δ)) * bitSign (g v)) = 0 := by
    rw [Law.ex_comm]
    simp only [Law.ex_mul_const, ex_unif_comp (law_add_left _) fun v => bitSign (g v), balanced, zero_mul,
      Law.ex_const]
  simpa [bitSign_mul_self] using (Law.ex_eq_zero_iff _ nonneg).1 mean 0 (mem_support_unif _)

theorem hasFlip_dotProduct {a : Block n} (nonzero : a ≠ 0) : HasFlip (a ⬝ᵥ ·) :=
  hasFlip_of_balanced ((degLE_dotProduct (v := id) DegLE.apply a).mono one_le_two)
    ((Cube.ex_bitSign_dotProduct a).trans (ite_eq_right nonzero))

theorem hasFlip_dotProduct_sboxes (E : Cipher) {a : Block E.n} (nonzero : a ≠ 0) : HasFlip fun v => a ⬝ᵥ sboxes v :=
  hasFlip_of_balanced (degLE_dotProduct (degLE_sboxes (v := id) DegLE.apply) a) <|
    (ex_unif_comp (law_bijective E.sboxes_involutive.bijective) fun v => bitSign (a ⬝ᵥ v)).trans
      ((Cube.ex_bitSign_dotProduct a).trans (ite_eq_right nonzero))

/-- An even set of order one has a non-zero sum. -/
theorem OrderLE.sum_ne_zero (h : OrderLE w x 1) (even : ∑ i, w i = 0) : ∑ i, w i • x i ≠ 0 := fun zero => by
  obtain ⟨T, odd⟩ := h.exists_monomial
  have all (o : Option (ZMod n)) : ∑ i, w i * o.elim 1 (x i) = 0 := by
    rcases o with _ | p
    exacts [by simpa using even, by simpa using congrFun zero p]
  simp [monVal, all] at odd

/-- The matrix of a transvection. -/
theorem exists_transvection {Δ ℓ : Block n} (h : ℓ ⬝ᵥ Δ = 0) :
    ∃ T : GL (ZMod n) F2, ∀ v, T.val *ᵥ v = v + (ℓ ⬝ᵥ v) • Δ := by
  obtain ⟨T, hT⟩ := (GeneralLinearGroup.toLin (n := ZMod n) (R := F2)).surjective
    (.ofLinearEquiv (LinearEquiv.transvection (f := dotProductBilin F2 F2 ℓ) (v := Δ) h))
  exact ⟨T, LinearMap.congr_fun (congrArg Units.val hT)⟩

/-- **Lemma 17.6(b).** After a random matrix, the sum of `g` over an even set of order one is nearly unbiased. -/
theorem OrderLE.abs_bias_le (h : OrderLE w x 1) (even : ∑ i, w i = 0) (flip : HasFlip g) :
    |(unif (GL (ZMod n) F2)).ex fun L => bitSign (∑ i, w i * g (L.val *ᵥ x i))| ≤ 8 / 2 ^ n := by
  obtain ⟨Δ, flip⟩ := flip
  have nonzero : Δ ≠ 0 := by rintro rfl; simpa using flip 0
  let μ := ∑ i, w i • x i
  let sign (L : GL (ZMod n) F2) : ℝ := bitSign (∑ i, w i * g (L.val *ᵥ x i))
  -- for `ℓ` orthogonal to `Δ`, the transvection changes the sum by `ℓ ⬝ᵥ L μ`
  have twisted (ℓ : Block n) : (unif _).ex sign * (1 + bitSign (Δ ⬝ᵥ ℓ)) =
      (unif _).ex fun L => sign L * (bitSign ((L.val *ᵥ μ + 0) ⬝ᵥ ℓ) + bitSign ((L.val *ᵥ μ + Δ) ⬝ᵥ ℓ)) := by
    simp only [add_zero, add_dotProduct, bitSign_add, ← mul_one_add, ← mul_assoc, Law.ex_mul_const]
    rcases F2.eq_zero_or_one (Δ ⬝ᵥ ℓ) with orthogonal | not
    swap
    · simp [not, bitSign_one]
    obtain ⟨T, hT⟩ := exists_transvection ((dotProduct_comm _ _).trans orthogonal)
    have shift (v) : g (T.val *ᵥ v) = g v + v ⬝ᵥ ℓ := by
      rw [hT, dotProduct_comm]
      rcases F2.eq_zero_or_one (v ⬝ᵥ ℓ) with h | h <;> simp [h, flip]
    refine congrArg (· * _) ((ex_unif_comp (law_mul_left T) sign).symm.trans (Law.ex_congr _ fun L => ?_))
    simp only [sign, μ, Units.val_mul, ← mulVec_mulVec, shift, mul_add, sum_add_distrib, bitSign_add, mulVec_sum,
      mulVec_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  -- on average over `ℓ`, only the matrices with `L μ = 0` or `L μ = Δ` contribute
  have mean := (unif (Block n)).ex_congr twisted
  rw [Law.ex_comm] at mean
  simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const, Cube.ex_bitSign_dotProduct] at mean
  rw [ite_eq_right nonzero, add_zero, mul_one] at mean
  have hits (c : Block n) : ((unif (GL (ZMod n) F2)).ex fun L => if L.val *ᵥ μ + c = 0 then 1 else 0) ≤ 4 / 2 ^ n := by
    rw [← Law.pr_eq, Law.pr_congr _ fun _ => LinearBits.add_eq_zero]
    refine (pr_invertible_le (· *ᵥ μ = c)).trans_eq ?_
    rw [pr_eq_of_unif (law_mulVec (h.sum_ne_zero even)), mul_one_div]
    simp
  change |(unif _).ex sign| ≤ _
  rw [mean]
  refine (Law.abs_ex_le _ _).trans <| le_trans (Law.ex_mono _ fun L => ?_)
    ((Law.ex_add _ _ _).trans_le ((add_le_add (hits 0) (hits Δ)).trans_eq (by ring)))
  rw [abs_mul, abs_bitSign, one_mul, abs_of_nonneg]
  split_ifs <;> norm_num

end CipherToDecoding.LowerBound
