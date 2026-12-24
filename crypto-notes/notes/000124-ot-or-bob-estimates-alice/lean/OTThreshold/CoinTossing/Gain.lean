import OTThreshold.CoinTossing.Martingale

/-! # From forecasts to backup bits (Steps 2 and 4 of Theorem 13.2)

At one security parameter, good forecasts give a plan whose gain in terms of the real backup bits is `3 / (64 √R)`, up to the
error of the forecasts. The martingale is taken over Alice's copies of the forecasts. -/

noncomputable section
namespace OTThreshold.Coins
open Complexity

variable {Ω Z : Type} {R : ℕ}

/-- The party that sends the message after the first `k`. -/
def sender (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ two_pos⟩

/-- What the attack needs of an execution `ω`, in which `coin ω` is the outcome, `backup k ω` is the other party's output if
the sender quits after `k` messages, and `y p ω k` is party `p`'s copy of the forecast of that bit. -/
structure GoodForecasts (μ : Law Ω) (δ : ℝ) (value : Z → ℝ) (y : Fin 2 → Ω → Fin (R + 1) → Z) (backup : ℕ → Ω → F2)
    (coin : Ω → F2) : Prop where
  bounded : ∀ z, |value z| ≤ 1
  unbiased : |μ.ex fun ω => bitSign (coin ω)| ≤ δ
  /-- The two parties have the same forecasts. -/
  common : (μ.pr fun ω => y 0 ω ≠ y 1 ω) ≤ δ
  /-- Before the first message their copies are independent. -/
  start : ∀ φ : Z → ℝ, (μ.ex fun ω => φ (y 0 ω 0) * φ (y 1 ω 0)) = (μ.ex fun ω => φ (y 0 ω 0)) * μ.ex fun ω => φ (y 1 ω 0)
  /-- The last forecast is the outcome. -/
  finish : 1 - δ ≤ μ.ex fun ω => bitSign (coin ω) * value (y (sender R) ω (Fin.last R))
  /-- On any event that the sender can decide, the forecast is the mean of the backup bit. -/
  calibrated : ∀ (plan : Plan R Z) (k : Fin R), -δ ≤ μ.ex fun ω =>
    stake (plan.move k (y (sender k) ω)) * (bitSign (backup k ω) - value (y (sender k) ω k.castSucc))

/-- By how much the senders move the mean of the outcome, in the directions that they favour, if they follow the plan. -/
def Plan.gain (plan : Plan R Z) (μ : Law Ω) (y : Fin 2 → Ω → Fin (R + 1) → Z) (backup : ℕ → Ω → F2) (coin : Ω → F2) : ℝ :=
  ∑ k : Fin R, μ.ex fun ω => stake (plan.move k (y (sender k) ω)) * (bitSign (backup k ω) - bitSign (coin ω))

namespace GoodForecasts
variable {μ : Law Ω} {δ : ℝ} {value : Z → ℝ} {y : Fin 2 → Ω → Fin (R + 1) → Z} {backup : ℕ → Ω → F2} {coin : Ω → F2}
  (h : GoodForecasts μ δ value y backup coin)
include h

/-- Either party's forecasts may stand for the other's. -/
theorem swap (p q : Fin 2) {M : ℝ} (φ : Ω → (Fin (R + 1) → Z) → ℝ) (le : ∀ ω z, |φ ω z| ≤ M) :
    (μ.ex fun ω => φ ω (y p ω)) ≤ (μ.ex fun ω => φ ω (y q ω)) + 2 * M * δ := by
  have close : Close δ (μ.map fun ω => (ω, y p ω)) (μ.map fun ω => (ω, y q ω)) := by
    refine (close_map_map μ _ _).mono ((μ.pr_mono fun ω differ same => differ ?_).trans h.common)
    have all : ∀ p, y p ω = y 0 ω := Fin.forall_fin_two.2 ⟨rfl, same.symm⟩
    rw [all p, all q]
  have := (abs_le.1 (close.abs_ex_sub_le_mul (φ := fun p => φ p.1 p.2) (fun _ => (abs_le.1 (le _ _)).1)
    fun _ => (abs_le.1 (le _ _)).2)).2
  simp only [Law.ex_map] at this
  linarith

/-- The first forecast nearly always equals an independent copy, so it says next to nothing about the coin. -/
theorem adv₂_start : adv₂ (atTime (μ.map fun ω => (y 0 ω, coin ω)) 0) ≤ 3 * δ := by
  let ν := atTime (μ.map fun ω => (y 0 ω, coin ω)) 0
  let x (z : Z) : ℝ := condMean ν (known 0 fun _ => z)
  have first (z : Fin (R + 1) → Z) : condMean ν (known 0 z) = x (z 0) :=
    congrArg _ (known_eq_iff.2 fun j le => congrArg z (Fin.ext (Nat.le_zero.1 le)))
  have centered : |μ.ex fun ω => x (y 0 ω 0)| ≤ δ := by
    have total : (μ.ex fun ω => bitSign (coin ω) * 1) = μ.ex fun ω => condMean ν (known 0 (y 0 ω)) * 1 :=
      isCondMean_condMean ν fun _ => 1
    simp only [mul_one, first] at total
    exact total ▸ h.unbiased
  have := h.swap 0 1 (M := 1) (fun ω z => x (y 0 ω 0) * x (z 0)) fun _ _ =>
    (abs_mul _ _).trans_le (mul_le_one₀ (abs_condMean_le _ _) (abs_nonneg _) (abs_condMean_le _ _))
  have product : (μ.ex fun ω => x (y 0 ω 0)) * (μ.ex fun ω => x (y 1 ω 0)) ≤ δ :=
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      (mul_le_of_le_one_right (abs_nonneg _) (μ.abs_ex_le_const fun _ => abs_condMean_le _ _)).trans centered
  rw [h.start x] at this
  exact le_of_eq_of_le (μ.ex_congr fun ω => (sq _).trans (congrArg₂ _ (first _) (first _))) (this.trans (by linarith))

/-- The last forecast all but determines the coin. -/
theorem adv₂_finish : 1 - 6 * δ ≤ adv₂ (atTime (μ.map fun ω => (y 0 ω, coin ω)) R) := by
  have alice := h.swap (sender R) 0 (M := 1) (fun ω z => bitSign (coin ω) * value (z (Fin.last R))) fun _ _ => by
    simpa [abs_mul] using h.bounded _
  refine le_trans ?_ (le_adv₂ _ fun seen => (seen (Fin.last R)).elim 0 value)
  refine le_trans (b := μ.ex fun ω => 2 * (bitSign (coin ω) * value (y 0 ω (Fin.last R))) - 1) ?_ (μ.ex_mono fun ω => ?_)
  · rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const]
    linarith [h.finish]
  · have := (sq_le_one_iff_abs_le_one _).2 (h.bounded (y 0 ω (Fin.last R)))
    simp only [Law.ex_pure, known, Fin.val_last, le_refl, ite_true, Option.elim]
    linarith

/-- The plan that quits when a forecast is further than `d` from the martingale. Its gain is about `3 / (64 √R)` at
`d = 1 / (4 √R)`. -/
theorem exists_gain {d : ℝ} (hd : 0 ≤ d) :
    ∃ plan : Plan R Z, plan.QuitsOnce ∧ d / 4 - d ^ 3 * R - (9 / 4 * d + 5 * R) * δ ≤ plan.gain μ y backup coin := by
  obtain ⟨plan, once, gain⟩ := exists_plan (μ.map fun ω => (y 0 ω, coin ω)) value hd
  have each (k : Fin R) :
      (μ.ex fun ω => stake (plan.move k (y 0 ω)) * (value (y 0 ω k.castSucc) - bitSign (coin ω))) ≤
        (μ.ex fun ω => stake (plan.move k (y (sender k) ω)) * (bitSign (backup k ω) - bitSign (coin ω))) + 5 * δ := by
    have own := h.swap 0 (sender k) (M := 1 * (1 + 1))
      (fun ω z => stake (plan.move k z) * (value (z k.castSucc) - bitSign (coin ω))) fun _ _ =>
        (abs_mul _ _).trans_le <| mul_le_mul (abs_stake_le _)
          ((abs_sub _ _).trans (add_le_add (h.bounded _) (abs_bitSign _).le)) (abs_nonneg _) zero_le_one
    have real := h.calibrated plan k
    simp only [mul_sub, Law.ex_sub] at own real ⊢
    linarith
  have total := gain.trans (Finset.sum_le_sum fun k _ => each k)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  refine ⟨plan, once, ?_⟩
  rw [Plan.gain]
  linarith [mul_le_mul_of_nonneg_left h.adv₂_start hd, mul_le_mul_of_nonneg_left h.adv₂_finish hd]

end GoodForecasts
end OTThreshold.Coins
