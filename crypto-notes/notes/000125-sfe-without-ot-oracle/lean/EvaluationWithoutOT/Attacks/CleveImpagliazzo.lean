import EvaluationWithoutOT.Attacks.Independence

/-!
# The martingale argument of Cleve and Impagliazzo (Section 7.4, Steps 1 and 2)

Let `Z j` be the backup bit that is output if a party quits after `j` messages, so that the coin itself is `Z R`. A
*bet* is a decision to quit at some time, in order to push the coin in some direction. Call a moment *calm* if no bet
that is still open has an expected gain above `τ`. While things are calm, the expected backup bits of the two parties
both follow the expected coin. Being independent, they can then hardly move, and neither can it. But the coin does get
decided, so a good bet comes up with constant probability.

The paper bounds the probability of stopping. We compute the value of the best betting strategy by backward induction.
-/

noncomputable section
namespace EvaluationWithoutOT
open Function

/-- To quit after `time` messages, hoping for the output `direction`. -/
@[ext] structure Bet where
  time : ℕ
  direction : Bool
  deriving Inhabited

/-- How far the bet moves the output, in its own direction. -/
def Bet.gain (bet : Bet) (R : ℕ) (Z : ℕ → Bool) : ℝ :=
  (if bet.direction then 1 else -1) * ((Z bet.time).toNat - (Z R).toNat)

/-- This is 1 if the final outputs `Z R` and `Z (R + 1)` of the two parties differ, and otherwise 0. -/
def mismatch (R : ℕ) (Z : ℕ → Bool) : ℝ := ((Z R).toNat - (Z (R + 1)).toNat) ^ 2

/-- The gain of the bet, set against the uncertainty of the coin when it is forecast to be `x`, and allowing for the
case that the two final outputs differ. -/
def Bet.payoff (bet : Bet) (τ : ℝ) (R : ℕ) (Z : ℕ → Bool) (x : ℝ) : ℝ :=
  4 * bet.gain R Z + τ * mismatch R Z - τ * ((Z R).toNat - x) ^ 2

theorem Bet.abs_payoff_le (bet : Bet) {τ x : ℝ} (hτ : τ ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1) (R : ℕ) (Z : ℕ → Bool) :
    |bet.payoff τ R Z x| ≤ 5 := by
  have term {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : τ * (a - b) ^ 2 ∈ Set.Icc 0 1 :=
    unitInterval.mul_mem hτ ⟨sq_nonneg _, sq_sub_le_one ha hb⟩
  obtain ⟨_, _⟩ := term (toNat_mem_Icc (Z R)) (toNat_mem_Icc (Z (R + 1)))
  obtain ⟨_, _⟩ := term (toNat_mem_Icc (Z R)) hx
  obtain ⟨_, _⟩ := abs_le.1 (Real.dist_le_of_mem_Icc_01 (toNat_mem_Icc (Z bet.time)) (toNat_mem_Icc (Z R)))
  unfold payoff gain mismatch
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Backup bits `Z` and a growing record `σ`, given which the current bits of the two parties are independent up to the
error `δ`. All are random variables on the space `ν`. -/
structure Backups (Ω Rec : Type) where
  ν : Law Ω
  σ : ℕ → Ω → Rec
  Z : Ω → ℕ → Bool
  R : ℕ
  δ : ℝ
  grows : IsHistory σ
  indep : ∀ j k, k ≤ R → j ≤ k → k ≤ j + 1 → NearlyIndepGiven δ (ν.map fun ω => (σ k ω, Z ω j, Z ω (j + 1)))

namespace Backups
variable {Ω Rec : Type} (B : Backups Ω Rec) {τ : ℝ} {j k : ℕ} {h : Ω → ℝ} {ω ω' : Ω}

/-! ## Forecasts of the backup bits -/

/-- The expectation of `Z j` given the record at time `k`. -/
def forecast (k j : ℕ) : Ω → ℝ := B.ν.condEx (fun ω => (B.Z ω j).toNat) (B.σ k)

/-- The error of that forecast. -/
def surprise (k j : ℕ) (ω : Ω) : ℝ := (B.Z ω j).toNat - B.forecast k j ω

/-- The change in that forecast with the next message. -/
def jump (k j : ℕ) (ω : Ω) : ℝ := B.forecast (k + 1) j ω - B.forecast k j ω

/-- A weight that is known at time `k`, such as the indicator that no bet has been made yet. -/
structure Weight (k : ℕ) (h : Ω → ℝ) : Prop where
  known : FactorsThrough h (B.σ k)
  mem_Icc : ∀ ω, h ω ∈ Set.Icc 0 1

theorem weight_one : B.Weight k fun _ => 1 := ⟨fun _ _ _ => rfl, by simp⟩

variable {B} in
theorem Weight.succ (w : B.Weight k h) : B.Weight (k + 1) h :=
  ⟨fun _ _ e => w.known (B.grows k e), w.mem_Icc⟩

theorem forecast_mem_Icc (k j : ℕ) (ω : Ω) : B.forecast k j ω ∈ Set.Icc 0 1 := ex_mem_Icc _ fun _ => toNat_mem_Icc _

theorem forecast_congr (e : B.σ k ω = B.σ k ω') (j : ℕ) : B.forecast k j ω = B.forecast k j ω' :=
  B.ν.condEx_factorsThrough _ _ e

theorem surprise_sq_le : B.surprise k j ω ^ 2 ≤ 1 := sq_sub_le_one (toNat_mem_Icc _) (B.forecast_mem_Icc ..)

theorem ex_surprise (k j : ℕ) (g : Ω → ℝ) (known : FactorsThrough g (B.σ k)) :
    (B.ν.ex fun ω => g ω * B.surprise k j ω) = 0 :=
  ex_mul_sub_condEx _ g known _

/-- The current bits of the two parties are nearly uncorrelated given the record. -/
theorem covariance (w : B.Weight k h) (hk : k ≤ B.R) (le : j ≤ k) (le' : k ≤ j + 1) :
    |B.ν.ex fun ω => h ω * (B.surprise k j ω * B.surprise k (j + 1) ω)| ≤ 2 * B.δ := by
  refine le_trans (le_of_eq (congrArg abs (B.ν.ex_congr_support fun ω hω => ?_)))
    ((B.indep j k hk le le').covariance (g := fun z => (B.ν.cond (B.σ k · = z)).ex h)
      fun _ => (abs_of_nonneg (ex_mem_Icc _ w.mem_Icc).1).trans_le (ex_mem_Icc _ w.mem_Icc).2)
  exact congrArg (· * _) (B.ν.condEx_of_known w.known hω).symm

/-- The law of total covariance. -/
theorem total_covariance (w : B.Weight k h) (i j : ℕ) : (B.ν.ex fun ω => h ω * (B.surprise k i ω * B.surprise k j ω)) =
    (B.ν.ex fun ω => h ω * (B.surprise (k + 1) i ω * B.surprise (k + 1) j ω)) +
      B.ν.ex fun ω => h ω * (B.jump k i ω * B.jump k j ω) := by
  have orthogonal (i j : ℕ) := B.ex_surprise (k + 1) j (fun ω => h ω * B.jump k i ω) fun _ _ e => by
    simp only [jump, B.forecast_congr e, B.forecast_congr (B.grows k e), w.succ.known e]
  calc _ = B.ν.ex fun ω =>
          h ω * (B.surprise (k + 1) i ω * B.surprise (k + 1) j ω) + h ω * (B.jump k i ω * B.jump k j ω) +
          h ω * B.jump k i ω * B.surprise (k + 1) j ω + h ω * B.jump k j ω * B.surprise (k + 1) i ω :=
        B.ν.ex_congr fun ω => by simp only [surprise, jump]; ring
    _ = _ := by simp only [Law.ex_add, orthogonal, add_zero]

/-- Since the two current bits stay uncorrelated, their forecasts cannot move together. -/
theorem jumps_uncorrelated (w : B.Weight k h) (lt : k < B.R) :
    (B.ν.ex fun ω => h ω * (B.jump k k ω * B.jump k (k + 1) ω)) ≤ 4 * B.δ := by
  have before := (abs_le.1 (B.covariance (j := k) w lt.le le_rfl k.le_succ)).2
  have after := (abs_le.1 (B.covariance (j := k) w.succ lt k.le_succ le_rfl)).1
  linarith [B.total_covariance w k (k + 1)]

/-- At the end the coin is known, because the two independent outputs agree. -/
theorem coin_is_decided (w : B.Weight B.R h) :
    (B.ν.ex fun ω => h ω * B.surprise B.R B.R ω ^ 2) ≤ (B.ν.ex fun ω => mismatch B.R (B.Z ω)) + 4 * B.δ := by
  have uncorrelated := (abs_le.1 (B.covariance B.weight_one le_rfl le_rfl B.R.le_succ)).2
  let gap (ω : Ω) := B.forecast B.R B.R ω - B.forecast B.R (B.R + 1) ω
  have orthogonal (j : ℕ) := B.ex_surprise B.R j gap fun _ _ e => by simp only [gap, B.forecast_congr e]
  -- The difference of the outputs is that of the surprises plus that of the forecasts. Expand its square.
  have expand (ω : Ω) : h ω * B.surprise B.R B.R ω ^ 2 ≤
      mismatch B.R (B.Z ω) + 2 * (B.surprise B.R B.R ω * B.surprise B.R (B.R + 1) ω) -
        2 * (gap ω * B.surprise B.R B.R ω) + 2 * (gap ω * B.surprise B.R (B.R + 1) ω) := by
    refine (mul_le_of_le_one_left (sq_nonneg _) (w.mem_Icc ω).2).trans ?_
    have squares := add_nonneg (sq_nonneg (B.surprise B.R (B.R + 1) ω)) (sq_nonneg (gap ω))
    simp only [surprise, mismatch, gap] at squares ⊢
    linarith
  have average := B.ν.ex_mono expand
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const_mul, orthogonal, one_mul] at average uncorrelated
  linarith

/-! ## Calm moments -/

variable (τ) in
/-- No bet that is still open at time `k` has an expected gain above `τ`. The party who has just computed the message
`k` can still withhold it. -/
def Calm (k : ℕ) (ω : Ω) : Prop :=
  ∀ bet : Bet, k ≤ bet.time + 1 → B.ν.condEx (fun ω => bet.gain B.R (B.Z ω)) (B.σ k) ω ≤ τ

variable (τ) in
open Classical in
/-- What can still be won at time `k`, in units of `τ / 4`. At a calm moment it is the uncertainty of the coin. -/
def worth (k : ℕ) (ω : Ω) : ℝ := if B.Calm τ k ω then B.surprise k B.R ω ^ 2 else 4

theorem calm_congr (e : B.σ k ω = B.σ k ω') : B.Calm τ k ω ↔ B.Calm τ k ω' := by simp only [Calm, Law.condEx, e]

theorem surprise_sq_le_worth : B.surprise k B.R ω ^ 2 ≤ B.worth τ k ω := by
  unfold worth
  split_ifs
  exacts [le_rfl, B.surprise_sq_le.trans (by norm_num)]

/-- At a calm moment, the expected backup bits are near the expected coin. -/
theorem near_of_calm (calm : B.Calm τ k ω) (le : k ≤ j + 1) : |B.forecast k j ω - B.forecast k B.R ω| ≤ τ := by
  have up := calm ⟨j, true⟩ le
  have down := calm ⟨j, false⟩ le
  simp only [Law.condEx, Bet.gain, Law.ex_const_mul, Law.ex_sub, ite_true, Bool.false_eq_true, ite_false] at up down
  simp only [forecast, Law.condEx]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If the expected coin moves between two calm moments, then the two expected backup bits move together. -/
theorem jump_le (calm : B.Calm τ k ω) : B.surprise (k + 1) B.R ω ^ 2 + B.jump k B.R ω ^ 2 ≤
    B.worth τ (k + 1) ω + 8 * τ ^ 2 + 2 * (B.jump k k ω * B.jump k (k + 1) ω) := by
  unfold worth
  split_ifs with calm'
  · have follows (j : ℕ) (le : k ≤ j) : (B.jump k j ω - B.jump k B.R ω) ^ 2 ≤ (τ + τ) ^ 2 := by
      rw [jump, jump, sub_sub_sub_comm, ← sq_abs]
      gcongr ?_ ^ 2
      grw [abs_sub, B.near_of_calm calm' (by omega), B.near_of_calm calm (by omega)]
    linarith [follows k le_rfl, follows (k + 1) k.le_succ,
      sq_nonneg (B.jump k k ω + B.jump k (k + 1) ω - B.jump k B.R ω)]
  · have bounded (j : ℕ) : B.jump k j ω ^ 2 ≤ 1 :=
      sq_sub_le_one (B.forecast_mem_Icc ..) (B.forecast_mem_Icc ..)
    linarith [bounded k, bounded (k + 1), bounded B.R, B.surprise_sq_le (k := k + 1) (j := B.R) (ω := ω), sq_nonneg τ,
      sq_nonneg (B.jump k k ω + B.jump k (k + 1) ω)]

/-- **Little is lost by waiting at a calm moment.** This corresponds to one term of the paper's inequality (7.4). -/
theorem waiting (lt : k < B.R) (w : B.Weight k h) (calm : ∀ ω, ¬B.Calm τ k ω → h ω = 0) :
    (B.ν.ex fun ω => h ω * B.surprise k B.R ω ^ 2) ≤
      (B.ν.ex fun ω => h ω * B.worth τ (k + 1) ω) + (8 * τ ^ 2 + 8 * B.δ) := by
  have weighted (ω : Ω) : h ω * B.surprise (k + 1) B.R ω ^ 2 + h ω * B.jump k B.R ω ^ 2 ≤
      h ω * B.worth τ (k + 1) ω + 8 * τ ^ 2 + 2 * (h ω * (B.jump k k ω * B.jump k (k + 1) ω)) := by
    by_cases c : B.Calm τ k ω
    · linarith [mul_le_mul_of_nonneg_left (B.jump_le c) (w.mem_Icc ω).1,
        mul_le_mul_of_nonneg_left (w.mem_Icc ω).2 (sq_nonneg τ)]
    · rw [calm ω c]
      linarith [sq_nonneg τ]
  have average := B.ν.ex_mono weighted
  have variance := B.total_covariance w B.R B.R
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, ← sq] at average variance
  linarith [B.jumps_uncorrelated w lt]

/-! ## Betting -/

/-- A way of betting from time `k` on. The bet is known in time, to the party who has computed the message that is to
be withheld. -/
structure IsStrategy (k : ℕ) (bet : Ω → Bet) : Prop where
  late : ∀ ω, k ≤ (bet ω).time + 1
  inTime : ∀ ω ω', B.σ ((bet ω).time + 1) ω = B.σ ((bet ω).time + 1) ω' → bet ω = bet ω'

/-- The mean gain of a way of betting, with the weight `h`. -/
def earnings (bet : Ω → Bet) (h : Ω → ℝ) : ℝ := B.ν.ex fun ω => h ω * (bet ω).gain B.R (B.Z ω)

variable (τ) in
/-- Some way of betting from time `k` on earns what the position is worth, up to the loss `c`. -/
def Earns (k : ℕ) (c : ℝ) : Prop :=
  ∃ bet, B.IsStrategy k bet ∧
    ∀ h, B.Weight k h → τ * ((B.ν.ex fun ω => h ω * B.worth τ k ω) - c) ≤ 4 * B.earnings bet h

/-- At the moments that are not calm, a bet can be made at once that earns `τ`. -/
theorem exists_good_bet (τ : ℝ) (k : ℕ) : ∃ now, B.IsStrategy k now ∧
    ∀ h, B.Weight k h → (∀ ω, B.Calm τ k ω → h ω = 0) → τ * B.ν.ex h ≤ B.earnings now h := by
  have (z : Rec) : ∃ bet : Bet, k ≤ bet.time + 1 ∧
      ∀ ω, B.σ k ω = z → ¬B.Calm τ k ω → τ < B.ν.condEx (fun ω => bet.gain B.R (B.Z ω)) (B.σ k) ω := by
    by_cases some : ∃ bet : Bet, k ≤ bet.time + 1 ∧ τ < (B.ν.cond (B.σ k · = z)).ex fun ω => bet.gain B.R (B.Z ω)
    · exact some.imp fun bet h => ⟨h.1, by rintro ω rfl -; exact h.2⟩
    · refine ⟨⟨k, true⟩, k.le_succ, ?_⟩
      rintro ω rfl stormy
      exact absurd (fun bet le => not_lt.1 fun lt => some ⟨bet, le, lt⟩) stormy
  choose now late good using this
  refine ⟨fun ω => now (B.σ k ω), ⟨fun _ => late _, fun _ _ e => congrArg now (B.grows.of_le (late _) e)⟩,
    fun h w stormy => ?_⟩
  rw [earnings, ← B.ν.ex_mul_condEx w.known, ← Law.ex_const_mul]
  refine B.ν.ex_mono_support fun ω hω => ?_
  rw [B.ν.condEx_congr (X' := fun ω' => (now (B.σ k ω)).gain B.R (B.Z ω')) hω fun _ _ e => by rw [e]]
  by_cases calm : B.Calm τ k ω
  · simp [stormy ω calm]
  · linarith [mul_le_mul_of_nonneg_left (good _ ω rfl calm).le (w.mem_Icc ω).1]

/-- Take a good bet as soon as there is one, and otherwise bet `later`. -/
theorem earns_of_calm {c : ℝ} {later : Ω → Bet} (hl : B.IsStrategy k later)
    (earnsLater : ∀ h, B.Weight k h → (∀ ω, ¬B.Calm τ k ω → h ω = 0) →
      τ * ((B.ν.ex fun ω => h ω * B.surprise k B.R ω ^ 2) - c) ≤ 4 * B.earnings later h) : B.Earns τ k c := by
  classical
  obtain ⟨now, hn, earnsNow⟩ := B.exists_good_bet τ k
  let bet (ω : Ω) := if B.Calm τ k ω then later ω else now ω
  have late (ω : Ω) : k ≤ (bet ω).time + 1 := by
    simp only [bet]
    split_ifs
    exacts [hl.late ω, hn.late ω]
  refine ⟨bet, ⟨late, fun ω ω' e => ?_⟩, fun h w => ?_⟩
  · simp only [bet, ← B.calm_congr (B.grows.of_le (late ω) e)] at e ⊢
    split_ifs at e ⊢
    exacts [hl.inTime ω ω' e, hn.inTime ω ω' e]
  -- Split the weight into its calm part `h₀` and the rest `h₁`.
  let h₀ (ω : Ω) := if B.Calm τ k ω then h ω else 0
  let h₁ (ω : Ω) := if B.Calm τ k ω then 0 else h ω
  obtain ⟨w₀, w₁⟩ : B.Weight k h₀ ∧ B.Weight k h₁ := by
    constructor <;> exact ⟨fun _ _ e => by simp only [h₀, h₁, B.calm_congr e, w.known e],
      fun ω => by simp only [h₀, h₁]; split_ifs <;> simp only [w.mem_Icc ω, unitInterval.zero_mem]⟩
  have worths : (B.ν.ex fun ω => h ω * B.worth τ k ω) =
      (B.ν.ex fun ω => h₀ ω * B.surprise k B.R ω ^ 2) + B.ν.ex h₁ * 4 := by
    rw [← Law.ex_mul_const, ← Law.ex_add]
    exact B.ν.ex_congr fun ω => by simp only [worth, h₀, h₁]; split_ifs <;> simp
  have earned : B.earnings bet h = B.earnings later h₀ + B.earnings now h₁ := by
    rw [earnings, earnings, earnings, ← Law.ex_add]
    exact B.ν.ex_congr fun ω => by simp only [bet, h₀, h₁]; split_ifs <;> simp
  rw [worths, earned]
  linarith [earnsLater h₀ w₀ fun _ c => ite_eq_right c, earnsNow h₁ w₁ fun _ c => ite_eq_left c]

/-- The backward induction, when `n` messages remain. -/
theorem earns (pos : 0 ≤ τ) (n : ℕ) : ∀ k, k + n = B.R →
    B.Earns τ k ((B.ν.ex fun ω => mismatch B.R (B.Z ω)) + 4 * B.δ + n * (8 * τ ^ 2 + 8 * B.δ)) := by
  induction n with
  | zero =>
    rintro k (rfl : k = B.R)
    refine B.earns_of_calm (later := fun _ => ⟨B.R, true⟩) ⟨by simp, fun _ _ _ => rfl⟩ fun h w _ => ?_
    simpa [earnings, Bet.gain] using mul_le_mul_of_nonneg_left (sub_nonpos.2 (B.coin_is_decided w)) pos
  | succ n ih =>
    intro k remain
    obtain ⟨later, ⟨late, inTime⟩, earns⟩ := ih (k + 1) (by omega)
    refine B.earns_of_calm ⟨fun ω => k.le_succ.trans (late ω), inTime⟩ fun h w calm => ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ pos) (earns h w.succ)
    push_cast
    linarith [B.waiting (by omega) w calm]

/-- **There is a way of betting whose mean payoff is hardly negative.** This takes the place of inequality (7.6). -/
theorem exists_bet (pos : 0 ≤ τ) : ∃ bet, B.IsStrategy 0 bet ∧ -(τ * (4 * B.δ + B.R * (8 * τ ^ 2 + 8 * B.δ))) ≤
    B.ν.ex fun ω => (bet ω).payoff τ B.R (B.Z ω) (B.forecast 0 B.R ω) := by
  obtain ⟨bet, strategy, earns⟩ := B.earns pos B.R 0 (by omega)
  have total := earns _ B.weight_one
  have start : (B.ν.ex fun ω => ((B.Z ω B.R).toNat - B.forecast 0 B.R ω) ^ 2) ≤ B.ν.ex fun ω => B.worth τ 0 ω :=
    B.ν.ex_mono fun _ => B.surprise_sq_le_worth
  refine ⟨bet, strategy, ?_⟩
  simp only [earnings, Bet.payoff, Law.ex_add, Law.ex_sub, Law.ex_const_mul, one_mul] at total ⊢
  linarith [mul_le_mul_of_nonneg_left start pos]

end Backups
end EvaluationWithoutOT
