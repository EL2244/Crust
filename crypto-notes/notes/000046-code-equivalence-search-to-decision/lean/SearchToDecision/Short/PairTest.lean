import SearchToDecision.Circuits.Echelon
import SearchToDecision.Circuits.Estimates
import SearchToDecision.Codes.RandomCodes

/-!
# A distinguisher as a test of two matrices

Apply fresh monomial maps to two generator matrices, bring them to echelon form and call the distinguisher. The probability that
it accepts depends only on the two equivalence classes. From here on we work with that probability and forget the distinguisher.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix LinearCode
open Fintype (card)

namespace Short
open MonomialMap
variable {F ρ ι : Type} [Field F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] {n k : ℕ}

/-- An acceptance probability that depends only on the equivalence classes of two codes. -/
structure IsPairTest (δ : Matrix ρ ι F → Matrix ρ ι F → ℝ) : Prop where
  nonneg : ∀ Y V, 0 ≤ δ Y V
  le_one : ∀ Y V, δ Y V ≤ 1
  left : ∀ {S : Matrix ρ ρ F}, IsUnit S → ∀ (g : MonomialMap F ι) (Y V : Matrix ρ ι F), δ (S * Y * g.matrix) V = δ Y V
  right : ∀ {S : Matrix ρ ρ F}, IsUnit S → ∀ (g : MonomialMap F ι) (Y V : Matrix ρ ι F), δ Y (S * V * g.matrix) = δ Y V

variable [Fintype F] (D : Input F n k → Bool)

/-- The probability that `D` accepts random codes equivalent to `C` and `C'`. -/
def acceptance (C C' : LinearCode F (Fin n)) : ℝ :=
  𝔼 g : MonomialMap F (Fin n), 𝔼 h : MonomialMap F (Fin n), if D (present k (g.image C, h.image C')) then 1 else 0

/-- The same for generator matrices. Matrices with dependent rows are rejected. -/
def pairTest (Y V : Matrix (Fin k) (Fin n) F) : ℝ :=
  if Y.rank = k then if V.rank = k then acceptance D (ofGenerator Y) (ofGenerator V) else 0 else 0

theorem acceptance_left (f : MonomialMap F (Fin n)) (C C') : acceptance D (f.image C) C' = acceptance D C C' := by
  simp only [acceptance, image_image]
  exact mean_mul_left f fun g => 𝔼 h : MonomialMap F (Fin n), if D (present k (g.image C, h.image C')) then 1 else 0

theorem acceptance_right (f : MonomialMap F (Fin n)) (C C') : acceptance D C (f.image C') = acceptance D C C' := by
  simp only [acceptance, image_image]
  exact Law.ex_congr _ fun g => mean_mul_left f fun h => if D (present k (g.image C, h.image C')) then 1 else 0

theorem isPairTest_pairTest : IsPairTest (pairTest D) := by
  have rank {S : Matrix (Fin k) (Fin k) F} (hS : IsUnit S) (Y : Matrix (Fin k) (Fin n) F) : (S * Y).rank = Y.rank :=
    rank_unit_mul hS.unit Y
  refine ⟨fun Y V => ?_, fun Y V => ?_, fun hS g Y V => ?_, fun hS g Y V => ?_⟩
  · unfold pairTest
    split_ifs
    exacts [Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => by split <;> norm_num, le_rfl, le_rfl]
  · unfold pairTest
    split_ifs
    exacts [Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => by split <;> norm_num, zero_le_one, zero_le_one]
  · simp only [pairTest, rank_mul_matrix, rank hS, ← image_ofGenerator, ofGenerator_unit_mul hS, acceptance_left]
  · simp only [pairTest, rank_mul_matrix, rank hS, ← image_ofGenerator, ofGenerator_unit_mul hS, acceptance_right]

theorem ex_acceptance_self :
    ((randomCode F n k).ex fun C => acceptance D C C) = (equivalentCodes F n k).pr fun pair => D (present k pair) := by
  simp only [acceptance]
  rw [Law.ex_comm]
  refine (Law.ex_congr _ fun g => ?_).trans (Law.ex_const _ _)
  rw [Law.pr_eq, ex_equivalentCodes]
  refine .trans (Law.ex_congr _ fun C => ?_) (ex_randomCode_image g _)
  simp only [image_image]
  exact (mean_mul_left g fun h => if D (present k (g.image C, h.image C)) then 1 else 0).symm

theorem ex_acceptance : ((randomCode F n k).ex fun C => (randomCode F n k).ex (acceptance D C)) =
    (independentCodes F n k).pr fun pair => D (present k pair) := by
  unfold acceptance
  simp only [Law.ex_comm (randomCode F n k) (unif (MonomialMap F (Fin n)))]
  refine (Law.ex_congr _ fun g => (Law.ex_congr _ fun h => ?_).trans (Law.ex_const _ _)).trans (Law.ex_const _ _)
  rw [Law.pr_eq, independentCodes, Law.ex_prod]
  refine .trans (Law.ex_congr _ fun C => ?_) (ex_randomCode_image g _)
  exact ex_randomCode_image h fun C' => if D (present k (g.image C, C')) then 1 else 0

/-- Matrices with dependent rows cost little of the advantage. -/
theorem pairTest_gap (le : k ≤ n) :
    ((equivalentCodes F n k).pr fun pair => D (present k pair)) - ((independentCodes F n k).pr fun pair => D (present k pair)) -
      (card F : ℝ) ^ k / (card F : ℝ) ^ n ≤ 𝔼 Y, pairTest D Y Y - 𝔼 Y, 𝔼 V, pairTest D Y V := by
  have same : 𝔼 Y, pairTest D Y Y = _ := .trans (Law.ex_congr _ fun Y => by unfold pairTest; split <;> rfl)
    (mean_if_full_rank le fun C => acceptance D C C)
  have independent : 𝔼 Y, 𝔼 V, pairTest D Y V = _ := .trans
    (Law.ex_congr _ fun Y => by by_cases full : Y.rank = k <;> simp [pairTest, full, mean_if_full_rank le])
    (mean_if_full_rank le fun C => ℙ[V : Matrix (Fin k) (Fin n) F, V.rank = k] * (randomCode F n k).ex (acceptance D C))
  rw [same, independent, Law.ex_const_mul, ex_acceptance_self, ex_acceptance]
  have loss {f a b η : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) (a1 : a ≤ 1) (b0 : 0 ≤ b) (likely : 1 - η ≤ f) :
      a - b - η ≤ f * a - f * (f * b) := by
    linarith [mul_nonneg (sub_nonneg.2 f1) (sub_nonneg.2 a1), mul_le_of_le_one_left b0 (mul_le_one₀ f1 f0 f1)]
  exact loss (Law.pr_nonneg ..) (Law.pr_le_one ..) (Law.pr_le_one ..) (Law.pr_nonneg ..) (le_pr_full_rank F n k)

variable [Bits F] {M : Machine F} [M.Fits (Fin n)] [M.Fits (Fin k)] {s : ℝ} {D}

theorem estimates_pairTest (hD : M.Computes D s) : M.Estimates (fun x : Input F n k => pairTest D x.1 x.2) (s + 4) := by
  have input : M.Poly (fun x : Input F n k => x) 0 := .id
  have full : M.Decides (fun x : Input F n k => x.1.rank = k ∧ x.2.rank = k) 26 :=
    .congr (input.fst.independent_rows.and input.snd.independent_rows).mono fun _ => by rw [Fintype.card_fin]
  have call := Machine.Estimates.indicator (.gate (· && ·) full.poly.computes
    (hD.comp ((input.fst.echelonForm (k := k)).pair (input.snd.echelonForm (k := k))).computes))
  have fresh := Machine.Estimates.ex (unif _) fun g : MonomialMap F (Fin n) => .ex (unif _) fun h : MonomialMap F (Fin n) =>
    call.comp ((input.fst.mul (.const g.matrix)).pair (input.snd.mul (.const h.matrix))).computes
  refine (fresh.mono (by linarith)).congr fun ⟨Y, V⟩ => ?_
  simp only [rank_mul_matrix, pairTest]
  split_ifs with first second
  · simp [acceptance, present, image_ofGenerator, echelon_ofGenerator ((rank_mul_matrix _ Y).trans first),
      echelon_ofGenerator ((rank_mul_matrix _ V).trans second), first, second]
  · simp [second]
  · simp [first]

/-- A distinguisher, or its negation, gives a test that accepts two copies of a matrix more often than two independent ones. -/
theorem exists_pairTest (le : k ≤ n) (hD : M.Computes D s) :
    ∃ δ, IsPairTest δ ∧ M.Estimates (fun x : Input F n k => δ x.1 x.2) (s + 5) ∧
      advantage D - (card F : ℝ) ^ k / (card F : ℝ) ^ n ≤ 𝔼 Y, δ Y Y - 𝔼 Y, 𝔼 V, δ Y V := by
  unfold advantage
  rcases abs_choice (((equivalentCodes F n k).pr fun pair => D (present k pair)) -
    (independentCodes F n k).pr fun pair => D (present k pair)) with sign | sign <;> rw [sign]
  · exact ⟨_, isPairTest_pairTest D, (estimates_pairTest hD).mono (by linarith), pairTest_gap D le⟩
  · have gap := pairTest_gap (fun x => !D x) le
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Law.pr_not] at gap
    exact ⟨_, isPairTest_pairTest fun x => !D x,
      (estimates_pairTest (hD.gate (fun b _ => !b) (.const true))).mono (by linarith), by linarith⟩

end Short

end SearchToDecision
