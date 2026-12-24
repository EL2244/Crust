import DualDistance.RankTests.Circuits
import DualDistance.RankTests.FullRank
import DualDistance.RankTests.HalfRank
import DualDistance.Statements

/-!
# Rank tests

Section 3. If the product of any two multipliers sums to zero over every star, then the secret cancels from the form
`S_y`, and the rank of `S_y` is at most the number of flips. The rank of a uniform word is bounded from below in
`RankTests.HalfRank` and `RankTests.FullRank`, and `RankTests.Circuits` shows that the rank is easy to compute.
-/

noncomputable section
namespace DualDistance
open Complexity Cryptography Finset Matrix
variable {E F : Type} [Fintype E] [Field F]

/-- Each bit contributes a form of rank at most one. -/
theorem syndromeRank_le_hammingNorm (B B' : LinearCode F E) (y : E → F2) : syndromeRank B B' y ≤ hammingNorm y := by
  obtain ⟨u, rfl⟩ := exists_multipliers_eq B
  obtain ⟨v, rfl⟩ := exists_multipliers_eq B'
  rw [← rank_syndrome]
  exact (rank_le_card_of_eq_sum _ u v (syndrome_apply u v y)).trans (card_le_card fun e => by simp +contextual)

/-- The spaces `B` and `B'` are a *rank test* if the product of a member of one and a member of the other sums to zero
over every star. -/
def System.IsRankTest (S : System) (B B' : LinearCode F (Fin S.M)) : Prop :=
  ∀ β ∈ B, ∀ β' ∈ B', ∀ x, ∑ e ∈ S.star x, β e * β' e = 0

/-- In terms of vectors, this says that the matrices `uₑ vₑᵀ` sum to zero over every star. -/
theorem System.isRankTest_multipliers {ι κ : Type} [Fintype ι] [Fintype κ] {S : System} {u : Fin S.M → ι → F}
    {v : Fin S.M → κ → F} :
    S.IsRankTest (multipliers u) (multipliers v) ↔ ∀ x, ∑ e ∈ S.star x, vecMulVec (u e) (v e) = 0 := by
  change _ ↔ ∀ x, syndrome u v (S.A · x) = 0
  constructor
  · intro test x
    rw [multipliers_eq_span, multipliers_eq_span] at test
    ext i j
    exact (syndrome_apply ..).trans (test _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩) x)
  · rintro cancels _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x
    have form := vecMul_syndrome_dotProduct u v (S.A · x) a b
    rw [cancels x, vecMul_zero, zero_dotProduct, syndromeForm_apply] at form
    exact form.symm

variable [CharP F 2]

/-- In characteristic two, the form is linear in the word. -/
theorem syndromeForm_eq_sum (y : E → F2) (β β' : E → F) :
    syndromeForm F y β β' = ∑ e, ZMod.castHom dvd_rfl F (y e) * (β e * β' e) := by
  rw [syndromeForm_apply, sum_filter]
  exact sum_congr rfl fun e _ => by obtain h | h := F2.eq_zero_or_one (y e) <;> simp [h, -ZMod.castHom_apply]

namespace System.IsRankTest
variable {S : System} {B B' : LinearCode F (Fin S.M)}

/-- Each secret bit contributes the sum over its star, so the secret cancels. -/
theorem secret_cancels (test : S.IsRankTest B B') (s : Str S.N) (y : Str S.M) {β β' : Fin S.M → F} (hβ : β ∈ B)
    (hβ' : β' ∈ B') : syndromeForm F (S.A *ᵥ s + y) β β' = syndromeForm F y β β' := by
  have star (x : Fin S.N) : syndromeForm F (S.A · x) β β' = 0 := (syndromeForm_apply ..).trans (test β hβ β' hβ' x)
  have expand : syndromeForm F (S.A *ᵥ s + y) β β' =
      ∑ x, syndromeForm F (S.A · x) β β' * ZMod.castHom dvd_rfl F (s x) + syndromeForm F y β β' := by
    simp only [syndromeForm_eq_sum, Pi.add_apply, mulVec, dotProduct, map_add, map_sum, map_mul, add_mul, sum_mul,
      sum_add_distrib, mul_right_comm _ (ZMod.castHom dvd_rfl F (s _))]
    rw [sum_comm]
  simp [expand, star]

/-- **Lemma 3.1(a).** The rank is at most the number of flips. -/
theorem syndromeRank_le (test : S.IsRankTest B B') (s : Str S.N) (flips : Str S.M) :
    syndromeRank B B' (S.A *ᵥ s + flips) ≤ hammingNorm flips := by
  have same : syndromeKernel B B' (S.A *ᵥ s + flips) = syndromeKernel B B' flips := Submodule.ext fun β => by
    rw [mem_syndromeKernel, mem_syndromeKernel]
    exact and_congr_right fun hβ => forall₂_congr fun β' hβ' => by rw [test.secret_cancels s _ hβ hβ']
  rw [syndromeRank, same]
  exact syndromeRank_le_hammingNorm B B' flips

end System.IsRankTest

/-- Lemma 3.1(a) for the syndrome matrix. -/
theorem rank_at_most_flips : RankAtMostFlips := fun _ _ _ _ _ _ u v cancels s flips =>
  (rank_syndrome u v _).trans_le ((System.isRankTest_multipliers.2 cancels).syndromeRank_le s flips)

/-- Rank tests separate at noise rate `η` as soon as a uniform word rarely has rank `η M` or less. -/
theorem separates_of_isRankTest {S : ℕ → System} {B B' : ∀ n, LinearCode F (Fin (S n).M)} {η δ : ℝ}
    (test : ∀ n, (S n).IsRankTest (B n) (B' n)) (hδ : 0 < δ)
    (rare : ∀ n, ((unif (Str (S n).M)).pr fun y => syndromeRank (B n) (B' n) y ≤ η * (S n).M) ≤
      Real.exp (-δ * (S n).M)) :
    Separates S η fun n y => syndromeRank (B n) (B' n) y ≤ η * (S n).M where
  complete n s flips few := le_trans (Nat.cast_le.2 ((test n).syndromeRank_le s flips)) few
  sound := by
    have := Real.log_pos one_lt_two
    refine ⟨δ / Real.log 2, by positivity, fun n => (rare n).trans_eq ?_⟩
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    field_simp

/-- A test by the rank of the form is a test by the rank of a syndrome matrix. -/
theorem Separates.easyByRank [Fintype F] {S : ℕ → System} {η : ℝ} {B B' : ∀ n, LinearCode F (Fin (S n).M)}
    (h : Separates S η fun n y => syndromeRank (B n) (B' n) y ≤ η * (S n).M)
    (test : ∀ n, (S n).IsRankTest (B n) (B' n)) : EasyByRank S η := by
  choose u hu using fun n => exists_multipliers_eq (B n)
  choose v hv using fun n => exists_multipliers_eq (B' n)
  refine ⟨F, inferInstance, inferInstance, inferInstance, u, v, fun n => ?_, ?_⟩
  · rw [← System.isRankTest_multipliers, hu, hv]
    exact test n
  · simpa only [rank_syndrome, hu, hv] using h

end DualDistance
