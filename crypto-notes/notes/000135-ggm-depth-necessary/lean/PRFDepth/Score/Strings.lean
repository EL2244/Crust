import PRFDepth.Score.Stability
import PRFDepth.Score.Soundness
import PRFDepth.Background.RandomFunctions
/-!
# The score of a construction

The two lemmas in the paper's terms: the oracle maps `k` bits to `m k`, and a lie at a relevant length `k` has the penalty
`2 ^ a k / 2 ^ k`. From here on the score is used only through its three properties.
-/
noncomputable section
namespace PRFDepth
open Cryptography

variable {m r w l : ℕ → ℕ} {G : Construction m} {n : ℕ}

/-- A score between 0 and 1 for every oracle and every pair of a public string and a target. True outputs have score 1. -/
structure Scoring (G : Construction m) (n : ℕ) where
  value : Oracle m → G.Domain n × Str (G.outputLength n) → ℝ
  nonneg : ∀ f u, 0 ≤ value f u
  le_one : ∀ f u, value f u ≤ 1
  true_output : ∀ f seed c, value f (c, G.eval n f seed c) = 1

/-- Planting a challenge `y` at a random seed of `k` bits moves a score by at most `β` on average. -/
def Scoring.StableAt (V : Scoring G n) (k : ℕ) (β : ℝ) : Prop :=
  ∀ f (y : Str (m k)) u, ((unif (Str k)).ex fun z => |V.value (Function.update f ⟨k, z⟩ y) u - V.value f u|) ≤ β

theorem Scoring.StableAt.mono {V : Scoring G n} {k : ℕ} {β β' : ℝ} (h : V.StableAt k β) (le : β ≤ β') : V.StableAt k β' :=
  fun f y u => (h f y u).trans le

/-- A uniform pair has mean score at most `δ`. -/
def Scoring.Sound (V : Scoring G n) (δ : ℝ) : Prop := ∀ f, (unif _).ex (V.value f) ≤ δ

open Classical in
/-- The penalty for a lie, which is `1 / θ k` in the paper. -/
def penalty (relevant : ℕ → Prop) (a : ℕ → ℝ) (p : Point) : ℝ := if relevant p.1 then 2 ^ a p.1 / 2 ^ p.1 else 0

variable {relevant : ℕ → Prop} {a : ℕ → ℝ}

theorem penalty_nonneg (p : Point) : 0 ≤ penalty relevant a p := by
  unfold penalty
  split_ifs <;> positivity

/-- The paper's score, for a construction with bounded rounds. -/
def Construction.Within.scoring (hG : G.Within r w l) (n : ℕ) (relevant : ℕ → Prop) (a : ℕ → ℝ) : Scoring G n where
  value f u := score (penalty relevant a) (fun seed => (hG n seed u.1).choose) u.2 f
  nonneg _ _ := score_nonneg penalty_nonneg ..
  le_one _ _ := min_le_left ..
  true_output f seed c := by
    have computes : (hG n seed c).choose.run f = G.eval n f seed c := (hG n seed c).choose_spec.2 f
    rw [← computes]
    exact score_run penalty_nonneg (fun seed => (hG n seed c).choose) seed

/-- **Lemma 5.1 (stability).** -/
theorem stability (hG : G.Within r w l) {k : ℕ} (hk : relevant k) :
    (hG.scoring n relevant a).StableAt k (r n * w n * (1 / 2 ^ k + 1 / 2 ^ a k)) := by
  intro f y u
  have pos : (0 : ℝ) < 2 ^ a k := by positivity
  have total := score_stable (R := fun p : Point => Str (m p.1)) (point := fun z : Str k => ⟨k, z⟩) (θ := 2 ^ k / 2 ^ a k)
    (fun _ => y) (penalty_nonneg (relevant := relevant) (a := a)) sigma_mk_injective (by positivity)
    (fun z => le_of_eq (by simp only [penalty, ite_eq_left hk]; field_simp))
    (fun seed => (hG n seed u.1).choose_spec.1) u.2 f
  rw [ex_unif, card_str]
  exact (div_le_div_of_nonneg_right total (by positivity)).trans_eq (by field_simp)

/-- The form in which it is used: with `2 ^ e / 2` calls, the score moves by at most `2 ^ e / 2 ^ a k`. -/
theorem stability_of_few_calls (hG : G.Within r w l) {k : ℕ} (hk : relevant k) {e : ℝ} (few : 2 * (r n * w n : ℝ) ≤ 2 ^ e)
    (ha : a k ≤ k) : (hG.scoring n relevant a).StableAt k (2 ^ (e - a k)) := by
  have mild : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ a k := one_div_le_one_div_of_le (by positivity)
    ((Real.rpow_le_rpow_of_exponent_le one_le_two ha).trans_eq (Real.rpow_natCast ..))
  refine (stability hG hk).mono ?_
  calc _ ≤ (r n * w n : ℝ) * (1 / 2 ^ a k + 1 / 2 ^ a k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (r n * w n : ℝ) / 2 ^ a k := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right few (by positivity)).trans_eq (Real.rpow_sub two_pos ..).symm

/-- **Lemma 5.2 (soundness).** The paper asks for `ρ ^ r (n + t + r)` bits of output. -/
theorem soundness (hG : G.Within r w l) {ρ e t : ℝ} (hρ : 1 ≤ ρ) (few : 2 * (r n * w n : ℝ) ≤ 2 ^ e)
    (costly : ∀ k ≤ l n, relevant k → m k ≤ ρ * (k - a k - e))
    (long : ρ ^ r n * (G.keyLength n + t) ≤ G.outputLength n) : (hG.scoring n relevant a).Sound (2 * 2 ^ (-t)) := by
  intro f
  have pos : 0 < ρ := by linarith
  have H : LiesAreCostly (fun p : Point => Str (m p.1)) (penalty relevant a) (fun p => m p.1) ρ (2 ^ (-e)) (·.1 ≤ l n) := by
    refine ⟨penalty_nonneg, hρ, by positivity, fun p => by simp, fun p hp => ?_⟩
    unfold penalty
    split_ifs with h
    · rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [(div_le_iff₀' pos).2 (costly _ hp h)])
    · rw [zero_mul]
      positivity
  have reserve : 2 * (r n * w n : ℕ) * (2 : ℝ) ^ (-e) ≤ 1 := by
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast few
  rw [ex_unif_pair]
  refine Law.ex_le_const _ fun c => (ex_score_le (ν := unif (Str (G.outputLength n))) H (G.outputLength n).cast_nonneg
    (fun y => ?_) reserve (fun seed => (hG n seed c).choose_spec.1) f).trans ?_
  · rw [mass_unif, card_str, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  · rw [card_str, mul_left_comm, ← Real.rpow_natCast 2, ← Real.rpow_add two_pos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) zero_le_two
    linarith [(le_div_iff₀' (pow_pos pos (r n))).2 long]

end PRFDepth
