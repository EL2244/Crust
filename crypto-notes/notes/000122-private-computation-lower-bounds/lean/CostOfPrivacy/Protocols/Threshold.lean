import CostOfPrivacy.Statements
import CostOfPrivacy.Counting.AlmostAll

/-!
# Large errors make privacy free (the remark after Theorem 10.2)

With probability `ε` the parties send their inputs, and otherwise they send a common random bit, which the referee
outputs. This has privacy error `ε` and correctness error `(1 - ε) / 2`.
-/

noncomputable section

namespace CostOfPrivacy

namespace Threshold

variable {n : ℕ} (f : Fn 2 n) {δ ε : ℝ}

private theorem mass_coin_clamp (p : ℝ) (b : Bool) :
    (coin p).mass b = if b then max 0 (min 1 p) else 1 - max 0 (min 1 p) := by
  rw [coin_eq_clamp, mass_coin (le_max_left _ _) (by simp)]

/-- Reveal the inputs with probability `ε`, and otherwise guess. -/
def revealOrGuess (ε : ℝ) : PSM 2 n where
  Msg _ := Str n ⊕ Bit
  Rand := Bool × Bit
  rand := (coin ε).prod (unif Bit)
  enc _ y r := if r.1 then .inl y else .inr r.2
  dec m := (m 0).elim (fun _ => f fun i => (m i).elim id 0) id

theorem correct (δ_nonneg : 0 ≤ δ) (large : 1 ≤ 2 * δ + ε) : (revealOrGuess f ε).Correct f δ := by
  intro x
  have guess : (unif Bit).pr (¬· = f x) = 1 / 2 := by rw [Law.pr_not, pr_unif_eq]; norm_num
  calc _ = ((coin ε).prod (unif Bit)).pr fun r => r.1 = false ∧ ¬r.2 = f x :=
        ((coin ε).prod (unif Bit)).pr_congr fun ⟨reveal, _⟩ => by cases reveal <;> simp [revealOrGuess]
    _ = (1 - max 0 (min 1 ε)) * (1 / 2) := by
        rw [Law.pr_prod_and _ _ (· = false) (¬· = f x), guess]
        exact congrArg (· * _) (mass_coin_clamp ε false)
    _ ≤ δ := by
        have : 1 - 2 * δ ≤ max 0 (min 1 ε) := le_max_of_le_right (le_min (by linarith) (by linarith))
        linarith

theorem privacy (ε_nonneg : 0 ≤ ε) : (revealOrGuess f ε).Private f ε := by
  let rand := (coin ε).prod (unif Bit)
  refine ⟨fun _ => rand.map fun r _ => .inr r.2, fun x => ((close_map_map rand _ _).mono ?_).statDist_le⟩
  calc _ ≤ rand.pr fun r => r.1 = true := rand.pr_mono fun ⟨reveal, _⟩ differ => by
        cases reveal
        exacts [absurd rfl differ, rfl]
    _ = (coin ε).mass true := congrArg (Law.mass · true) (Law.prod_map_fst (coin ε) (unif Bit))
    _ = max 0 (min 1 ε) := mass_coin_clamp ε true
    _ ≤ ε := max_le ε_nonneg (min_le_right _ _)

theorem length_le (i : Fin 2) : (revealOrGuess f ε).length i ≤ n + 2 := by
  have card : (Nat.card (Str n ⊕ Bit) : ℝ) = 2 ^ n + 2 := by simp
  have : Real.logb 2 (2 ^ n + 2) ≤ (n + 2 : ℕ) := (Real.logb_le_iff_le_pow one_lt_two (by positivity)).2 <| by
    rw [pow_add]; linarith [(one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ n)]
  rw [← card] at this
  exact this.trans_eq (by push_cast; rfl)

end Threshold

open Threshold in
theorem two_message_threshold : TwoMessageThreshold := by
  refine fun δ ε δ_nonneg ε_nonneg large n f => ⟨revealOrGuess f ε, correct f δ_nonneg large, privacy f ε_nonneg, ?_⟩
  rw [PSM.communication, Fin.sum_univ_two]
  linarith [length_le f (ε := ε) 0, length_le f (ε := ε) 1]

end CostOfPrivacy
