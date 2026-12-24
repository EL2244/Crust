import ConstantNoise.Coins.Credit
import Shared.Probability.Concentration.SubGaussian
import Shared.LinearAlgebra.Estimates

/-!
# Finding a good coin among many

Null coins have a probability on one side of `p₀`, and good coins one on the other side of `p₁`. A result is worth
u (heads - m), where m is close to the midpoint and u is the relative gap. This is nearly the logarithm of the likelihood
ratio. If a share t of the coins is good, then the search finds one after about 1 / (2 t I) tosses.
-/

noncomputable section
namespace ConstantNoise
open Real

/-! ## One toss -/

/-- What a result is worth. -/
def worth (u m : ℝ) (heads : Bool) : ℝ := u * ((if heads then 1 else 0) - m)

/-- Its exponential moment, for a coin whose probability is on the unfavourable side of `p`. -/
theorem ex_exp_worth_le {toss : Law Bool} {z p : ℝ} (m : ℝ) (small : |z| ≤ 0.01) (p0 : 0 ≤ p)
    (side : z * (toss.pr (· = true) - p) ≤ 0) :
    (toss.ex fun b => exp (worth z m b)) ≤ exp (z * (p - m) + 0.502 * (p * z ^ 2)) := by
  rw [ex_toss, worth, worth, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  generalize toss.pr (· = true) = q at side ⊢
  obtain ⟨-, hi⟩ := abs_le.1 small
  have taylor : exp z ≤ 1 + z + 0.502 * z ^ 2 := by
    rcases le_total z 0 with h | h
    · linarith [exp_le_quadratic_of_nonpos h, sq_nonneg z]
    · have : z ^ 2 / (2 * (1 - z / 3)) ≤ 0.502 * z ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg z), sq_nonneg z]
      linarith [exp_le_one_add_add_sq_div h (by linarith)]
  have side : (q - p) * (exp z - 1) ≤ 0 := by
    rcases lt_trichotomy z 0 with h | rfl | h
    · exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.2 (exp_le_one_iff.2 h.le))
    · simp
    · exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sub_nonneg.2 (one_le_exp h.le))
  calc _ = (q * (exp z - 1) + 1) * exp (z * (0 - m)) := by
        rw [show z * (1 - m) = z + z * (0 - m) by ring, exp_add]; ring
    _ ≤ exp (q * (exp z - 1)) * exp (z * (0 - m)) := mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_nonneg _)
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith [mul_le_mul_of_nonneg_left taylor p0]

/-- **A good coin gains credit.** Its probability is beyond `p`, where a result is worth a little more than 2 I on average. -/
theorem good_coin_gains {toss : Law Bool} {u m p I ν : ℝ} (small : |u| ≤ 0.01) (p0 : 0 ≤ p) (ν1 : ν ≤ 1 / 400)
    (side : 0 ≤ u * (toss.pr (· = true) - p)) (drift : 2.015 * I ≤ u * (p - m)) (variance : p * u ^ 2 ≤ 4 * I) :
    (toss.ex fun b => exp (worth (-1 * u) m b)) ≤ exp (-(ν * (1.97 * I))) := by
  have I0 : 0 ≤ I := by linarith only [variance, mul_nonneg p0 (sq_nonneg u)]
  refine (ex_exp_worth_le m (by simpa using small) p0 (by linarith only [side])).trans (exp_le_exp.2 ?_)
  linarith only [variance, drift, I0, mul_le_mul_of_nonneg_right ν1 I0]

/-- **A null coin loses credit.** Its probability is short of `p`, where a result is worth about -2 I on average. -/
theorem null_coin_loses {toss : Law Bool} {u m p I ν : ℝ} (small : |u| ≤ 0.01) (p0 : 0 ≤ p) (ν0 : 0 ≤ ν) (ν1 : ν ≤ 1 / 400)
    (side : u * (toss.pr (· = true) - p) ≤ 0) (drift : u * (p - m) ≤ -1.98 * I) (variance : p * u ^ 2 ≤ 4 * I) :
    (toss.ex fun b => exp (worth (ν * u) m b)) ≤ exp (-(ν * (1.97 * I))) := by
  have I0 : 0 ≤ I := by linarith only [variance, mul_nonneg p0 (sq_nonneg u)]
  have smaller : |ν * u| ≤ 0.01 := by
    rw [abs_mul, abs_of_nonneg ν0]
    exact (mul_le_of_le_one_left (abs_nonneg u) (by linarith only [ν1])).trans small
  have exponent : u * (p - m) + 0.502 * (ν * (p * u ^ 2)) ≤ -1.97 * I := by
    linarith only [drift, I0, mul_le_mul_of_nonneg_left variance ν0, mul_le_mul_of_nonneg_right ν1 I0]
  refine (ex_exp_worth_le m smaller p0 ?_).trans (exp_le_exp.2 ?_)
  · linarith only [mul_nonpos_of_nonneg_of_nonpos ν0 side]
  · linarith only [mul_le_mul_of_nonneg_left exponent ν0]

/-- Such a bound makes an exponential of the credit a shrinking potential. -/
theorem shrinks_exp {rule : SearchRule} {toss : Law Bool} {B : ℕ} {γ u m y rate shift : ℝ}
    (gain : ∀ b, γ * rule.gain b = worth u m b) (moment : (toss.ex fun b => exp (worth (y * u) m b)) ≤ exp (-rate))
    (dropped : ∀ (x : ℤ) b, 0 ≤ x → x + rule.gain b < 0 → B * rate ≤ y * (γ * (x + rule.gain b) + shift)) :
    Shrinks rule toss B (exp (-rate)) fun x => exp (y * (γ * x + shift)) where
  nonneg _ := exp_nonneg _
  mean x := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right moment (exp_nonneg _))
    rw [← Law.ex_mul_const]
    refine toss.ex_congr fun b => ?_
    rw [← exp_add, worth, mul_assoc, ← worth, ← gain]
    congr 1; push_cast; ring
  dropped x b x0 neg := by
    rw [← exp_nat_mul, ← exp_add]
    exact one_le_exp (by push_cast; linarith only [dropped x b x0 neg])

/-- The worth of a result and the credit `s` of a new coin can be made multiples of one unit `γ`. -/
theorem exists_searchRule {u m s : ℝ} (large : 1 / 2 ^ 150 ≤ |u|) (m0 : 0 ≤ m) (m1 : m ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 2) :
    ∃ (rule : SearchRule) (γ m' : ℝ), 0 ≤ γ ∧ |m' - m| ≤ 1 / 2 ^ 200 ∧ (∀ b, γ * rule.gain b = worth u m' b) ∧
      (∀ b, -|u| ≤ γ * rule.gain b) ∧ s ≤ γ * rule.start ∧ γ * rule.start ≤ s + |u| / 4 := by
  obtain ⟨sign, unit, signed⟩ : ∃ sign : ℤ, |sign| = 1 ∧ |u| * sign = u := by
    rcases le_total 0 u with h | h
    · exact ⟨1, rfl, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, rfl, by simp [abs_of_nonpos h]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = |u| / 2 ^ 200 := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ]; linarith
  obtain ⟨k, klo, khi⟩ : ∃ k : ℕ, k ≤ m * 2 ^ 200 ∧ m * 2 ^ 200 < k + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨start, lo, hi⟩ : ∃ start : ℕ, s ≤ γ * start ∧ γ * start ≤ s + γ := by
    refine ⟨⌈s / γ⌉₊, (div_le_iff₀' γ0).1 (Nat.le_ceil _), ?_⟩
    have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg s0 γ0.le)).le γ0.le
    rwa [mul_add, mul_div_cancel₀ _ γ0.ne', mul_one] at this
  have start_le : (start : ℝ) ≤ 2 ^ 360 := le_of_mul_le_mul_left (by linarith) γ0
  have k_le : k ≤ 2 ^ 200 := by exact_mod_cast (show (k : ℝ) ≤ 2 ^ 200 by linarith)
  let gain (b : Bool) : ℤ := sign * ((if b then 2 ^ 200 else 0) - k)
  have gain_le (b) : |gain b| ≤ 2 ^ 200 := by
    rw [abs_mul, unit, one_mul, abs_le]
    split <;> omega
  refine ⟨⟨start, gain, by exact_mod_cast start_le, gain_le⟩, γ, k / 2 ^ 200, γ0.le, abs_le.2 ⟨by linarith, by linarith⟩,
    fun b => ?_, fun b => ?_, lo, by dsimp only; linarith⟩
  · conv_rhs => rw [worth, ← signed]
    cases b <;> simp only [gain, hγ, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> ring
  · have : (-2 ^ 200 : ℝ) ≤ gain b := by exact_mod_cast (abs_le.1 (gain_le b)).1
    linarith [mul_le_mul_of_nonneg_left this γ0.le]

/-! ## The rule for two given probabilities -/

/-- The two probabilities have a relative gap of at most `ε`, and a toss has some information about which is which. -/
structure NarrowGap (p₀ p₁ ε : ℝ) : Prop where
  range₀ : 0 ≤ p₀ ∧ p₀ ≤ 1
  range₁ : 0 ≤ p₁ ∧ p₁ ≤ 1
  visible : 1 / 2 ^ 150 ≤ info p₀ p₁
  close : |p₁ - p₀| ≤ ε * max p₀ p₁
  narrow : ε ≤ 0.01

/-- In units of `γ`, the rule credits each result with its worth, and gives a new coin a little more than the credit `s`. -/
structure SearchRule.Credits (rule : SearchRule) (γ u m s ε : ℝ) : Prop where
  unit : 0 ≤ γ
  gain : ∀ b, γ * rule.gain b = worth u m b
  loss : ∀ b, -ε ≤ γ * rule.gain b
  le_start : s + ε / 4 ≤ γ * rule.start
  start_le : γ * rule.start ≤ s + ε / 2

variable {p₀ p₁ ε t ω s g ν : ℝ} {B : ℕ}

/-- For the larger probability P and the relative gap u, the information is P u² / 4. -/
theorem NarrowGap.exists_relative (gap : NarrowGap p₀ p₁ ε) : ∃ P u : ℝ, (0 < P ∧ p₀ ≤ P ∧ p₁ ≤ P) ∧ p₁ - p₀ = P * u ∧
    P * u ^ 2 = 4 * info p₀ p₁ ∧ |u| ≤ ε ∧ 4 * info p₀ p₁ ≤ ε * |u| := by
  have pos : 0 < max p₀ p₁ := (le_max_of_le_left gap.range₀.1).lt_of_ne fun e => by
    have visible := gap.visible
    rw [info, ← e] at visible
    norm_num at visible
  obtain ⟨u, hu⟩ : ∃ u, u = (p₁ - p₀) / max p₀ p₁ := ⟨_, rfl⟩
  have square : max p₀ p₁ * u ^ 2 = 4 * info p₀ p₁ := by rw [hu, info]; field_simp
  have small : |u| ≤ ε := by rw [hu, abs_div, abs_of_pos pos, div_le_iff₀ pos]; exact gap.close
  refine ⟨_, u, ⟨pos, le_max_left _ _, le_max_right _ _⟩, by rw [hu, mul_div_cancel₀ _ pos.ne'], square, small, ?_⟩
  calc _ ≤ u ^ 2 := square ▸ mul_le_of_le_one_left (sq_nonneg u) (max_le gap.range₀.2 gap.range₁.2)
    _ = |u| * |u| := by rw [abs_mul_abs_self, sq]
    _ ≤ ε * |u| := mul_le_mul_of_nonneg_right small (abs_nonneg u)

theorem NarrowGap.info_le (gap : NarrowGap p₀ p₁ ε) : 0 ≤ ε ∧ 4 * info p₀ p₁ ≤ ε * ε := by
  obtain ⟨-, u, -, -, -, small, le⟩ := gap.exists_relative
  have nonneg := (abs_nonneg u).trans small
  exact ⟨nonneg, le.trans (mul_le_mul_of_nonneg_left small nonneg)⟩

/-- There is a rule under which every coin beyond `p₁` gains credit, and every coin short of `p₀` loses it. -/
theorem NarrowGap.exists_rule (gap : NarrowGap p₀ p₁ ε) (s0 : 0 ≤ s) (s1 : s ≤ 1) (ν0 : 0 ≤ ν) (ν1 : ν ≤ 1 / 400) :
    ∃ (rule : SearchRule) (γ u m : ℝ), rule.Credits γ u m s ε ∧ ∀ toss : Law Bool,
      (0 ≤ (p₁ - p₀) * (toss.pr (· = true) - p₁) →
        (toss.ex fun b => exp (worth (-1 * u) m b)) ≤ exp (-(ν * (1.97 * info p₀ p₁)))) ∧
      ((p₁ - p₀) * (toss.pr (· = true) - p₀) ≤ 0 →
        (toss.ex fun b => exp (worth (ν * u) m b)) ≤ exp (-(ν * (1.97 * info p₀ p₁)))) := by
  obtain ⟨P, u, ⟨P0, le₀, le₁⟩, difference, square, uε, informative⟩ := gap.exists_relative
  obtain ⟨range₀, range₁, visible, -, narrow⟩ := gap
  generalize info p₀ p₁ = I at *
  have small : |u| ≤ 0.01 := uε.trans narrow
  have large : 1 / 2 ^ 150 ≤ |u| := by linarith only [informative, visible, mul_le_mul_of_nonneg_right narrow (abs_nonneg u)]
  have apart : u * (p₁ - p₀) = 4 * I := by rw [difference, ← square]; ring
  -- A result is compared with a point m that is a little nearer to p₀. Rounding it changes almost nothing.
  obtain ⟨rule, γ, m, γ0, near, gain, loss, lo, hi⟩ :=
    exists_searchRule (m := 0.504 * p₀ + 0.496 * p₁) (s := s + ε / 4) large (by linarith only [range₀.1, range₁.1])
      (by linarith only [range₀.2, range₁.2]) (by linarith only [s0, uε, large]) (by linarith only [s1, narrow])
  have rounding : |u * (m - (0.504 * p₀ + 0.496 * p₁))| ≤ 0.01 * (1 / 2 ^ 200) := by
    rw [abs_mul]; exact mul_le_mul small near (abs_nonneg _) (by norm_num)
  have variance {p} (le : p ≤ P) : p * u ^ 2 ≤ 4 * I := (mul_le_mul_of_nonneg_right le (sq_nonneg u)).trans_eq square
  refine ⟨rule, γ, u, m, ⟨γ0, gain, fun b => (neg_le_neg uε).trans (loss b), lo, by linarith only [hi, uε]⟩, fun toss => ?_⟩
  rw [difference]
  constructor <;> intro side
  · exact good_coin_gains small range₁.1 ν1 (le_of_mul_le_mul_left (by linarith only [side]) P0)
      (by linarith only [(abs_le.1 rounding).2, apart, visible]) (variance le₁)
  · exact null_coin_loses small range₀.1 ν0 ν1 (le_of_mul_le_mul_left (by linarith only [side]) P0)
      (by linarith only [(abs_le.1 rounding).1, apart, visible]) (variance le₀)

/-! ## The search -/

/-- The numbers that describe a search, for a relative gap of at most `ε`. -/
structure Tuning (ε t ω s g ν : ℝ) (B : ℕ) : Prop where
  /-- A share `t` of the coins is good, and a share of at most `ω t` is neither good nor null. -/
  shares : 0 ≤ t ∧ 0 ≤ ω
  /-- A new coin has the credit `s`. So it is dropped when its likelihood ratio falls below exp(-s). -/
  credit : s ≤ 1
  /-- Then a good coin is kept for ever with probability at least `g`. -/
  survival : 0 < g ∧ exp (-s) ≤ 1 - g
  /-- A dropped coin has used up a credit of about `s`, and a share of about t (g + ω) of the coins is kept. So the search
  settles at the rate `ν` for each unit of credit. -/
  rate : ν * (s + 2 * ε) ≤ t * (g + ω)
  slow : 0 ≤ ν ∧ ν ≤ 1 / 400
  /-- A new coin is drawn only between steps of `B` tosses, and these are short. -/
  short : B * ε ≤ 1

/-- **Sequential search.** The chance of holding a good coin tends to g / (g + ω). A toss of a null coin uses up a credit of
about twice its information, and this sets the speed. -/
theorem sequential_search (gap : NarrowGap p₀ p₁ ε) (tuning : Tuning ε t ω s g ν B) :
    ∃ rule, ∀ {C : Type} (draw : Law C) (toss : C → Law Bool) (good null : C → Prop) (N : ℕ),
      t ≤ draw.pr good → (draw.pr fun c => ¬good c ∧ ¬null c) ≤ ω * t →
      (∀ c, null c → (p₁ - p₀) * ((toss c).pr (· = true) - p₀) ≤ 0) →
      (∀ c, good c → 0 ≤ (p₁ - p₀) * ((toss c).pr (· = true) - p₁)) →
      g / (g + ω) * (1 - exp (-(1.97 * ν * info p₀ p₁ * (N * B)))) ≤ (search rule draw toss B N).pr good := by
  obtain ⟨⟨t0, ω0⟩, s1, ⟨g0, survival⟩, rate, ⟨ν0, ν1⟩, short⟩ := tuning
  obtain ⟨rule, γ, u, m, credits, drifts⟩ := gap.exists_rule (by linarith [one_sub_le_exp_neg s]) s1 ν0 ν1
  obtain ⟨ε0, faint⟩ := gap.info_le
  have I0 : 0 ≤ info p₀ p₁ := le_trans (by positivity) gap.visible
  generalize info p₀ p₁ = I at *
  have solvent {x : ℤ} (x0 : 0 ≤ x) : 0 ≤ γ * x := mul_nonneg credits.unit (by exact_mod_cast x0)
  -- A dropped coin idles to the end of its step, which is worth the credit `idle`.
  obtain ⟨idle, hidle, idle0, idle1⟩ : ∃ idle : ℝ, idle = B * (1.97 * I) ∧ 0 ≤ idle ∧ idle ≤ ε / 2 :=
    ⟨_, rfl, by positivity, by
      linarith only [mul_le_mul_of_nonneg_left faint B.cast_nonneg, mul_le_mul_of_nonneg_right short ε0, ε0]⟩
  -- For the likelihood ratio Z, the potential 1 / Z shrinks if the coin is good, and Z^ν if it is null.
  let Φ (x : ℤ) := exp (-1 * (γ * x + -(ν * idle)))
  let Ψ (x : ℤ) := exp (ν * (γ * x + (ε + idle)))
  refine ⟨rule, fun draw toss good null N often seldom ofNull ofGood => ?_⟩
  have forGood (c) (hc : good c) : Shrinks rule (toss c) B (exp (-(ν * (1.97 * I)))) Φ :=
    shrinks_exp credits.gain ((drifts _).1 (ofGood c hc)) fun x b _ dropped => by
      have : γ * (x + rule.gain b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos credits.unit (by exact_mod_cast dropped.le)
      rw [hidle]; linarith only [this]
  have forNull (c) (hc : null c) : Shrinks rule (toss c) B (exp (-(ν * (1.97 * I)))) Ψ :=
    shrinks_exp credits.gain ((drifts _).2 (ofNull c hc)) fun x b x0 _ => by
      have : 0 ≤ ν * (γ * (x + rule.gain b) + ε) := mul_nonneg ν0 (by linarith only [solvent x0, credits.loss b])
      rw [hidle]; linarith only [this]
  have survives : Φ rule.start ≤ 1 - g := le_trans (exp_le_exp.2 (by
    push_cast; linarith only [credits.le_start, mul_le_mul_of_nonneg_right ν1 idle0, idle1, idle0])) survival
  have brief : Ψ rule.start ≤ exp (t * (g + ω)) :=
    exp_le_exp.2 (le_trans (mul_le_mul_of_nonneg_left (by push_cast; linarith only [credits.start_le, idle1]) ν0) rate)
  have alive (x : ℤ) (x0 : 0 ≤ x) : 1 ≤ Ψ x := one_le_exp (by have := solvent x0; positivity)
  refine le_trans (le_of_eq ?_) (search_converges (A := g / (g + ω)) t0 ω0 g0.le (by linarith only [survival, exp_pos (-s)])
    (by positivity) ((div_le_one (by positivity)).2 (by linarith only [ω0])) (div_mul_cancel₀ _ (by positivity))
    (exp_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) often seldom survives brief alive forGood forNull N)
  rw [← exp_nat_mul, ← exp_nat_mul, mul_sub, mul_one]
  congr 3
  ring

end ConstantNoise
