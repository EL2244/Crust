import OTThreshold.Statements
import OTThreshold.Background.Rates
import OTThreshold.Interaction.Compile

/-! # Private XOR and AND by plain communication (Section 6.3)

Each party announces its input, flipped with a probability `q` just above `1 / (1 + e ^ ε)`. For XOR, the output is the XOR
of the announcements. For AND, it is `1` if both are `1`, and with probability `q` if exactly one is. -/

noncomputable section
namespace OTThreshold.Privacy
open Complexity Cryptography

variable {k : ℕ} {e : Str k → F2} {q ε ρ : ℝ}

/-- A party's noisy input, and a second bit of noise. -/
def announce (e : Str k → F2) (x : Str 1 × Str k × Str k) : F2 × F2 := (x.1 0 + e x.2.1, e x.2.2)

theorem ex_announce (rate : HasRate e q) (x : Str 1) (φ : F2 × F2 → ℝ) :
    ((unif (Str k × Str k)).ex fun r => φ (announce e (x, r))) =
      q * (q * φ (x 0 + 1, 1) + (1 - q) * φ (x 0 + 1, 0)) + (1 - q) * (q * φ (x 0, 1) + (1 - q) * φ (x 0, 0)) := by
  simp only [ex_unif_pair, announce, fun a => rate fun b => φ (a, b)]
  simpa only [add_zero] using rate fun a => q * φ (x 0 + a, 1) + (1 - q) * φ (x 0 + a, 0)

theorem announce_private (rate : HasRate e q) (nonneg : 0 ≤ q) (half : q ≤ 1 / 2) {l : ℝ} (hl : 1 ≤ l) (odds : 1 - q ≤ l * q)
    (x x' : Str 1) {φ : F2 × F2 → ℝ} (hφ : ∀ m, 0 ≤ φ m) :
    ((unif (Str k × Str k)).ex fun r => φ (announce e (x, r))) ≤
      l * (unif (Str k × Str k)).ex fun r => φ (announce e (x', r)) := by
  have rest : 0 ≤ 1 - q := by linarith
  have ψ (a : F2) : 0 ≤ q * φ (a, 1) + (1 - q) * φ (a, 0) := add_nonneg (mul_nonneg nonneg (hφ _)) (mul_nonneg rest (hφ _))
  -- Every announcement has a probability between `q` and `1 - q`.
  have bounds (a : F2) := And.intro (mul_le_mul_of_nonneg_right (show q ≤ 1 - q by linarith) (ψ a)) <|
    And.intro (mul_le_mul_of_nonneg_right odds (ψ a))
      (mul_le_mul_of_nonneg_right (show q ≤ 1 - q by linarith) (mul_nonneg (zero_le_one.trans hl) (ψ a)))
  rw [ex_announce rate, ex_announce rate]
  obtain ⟨_, _, _⟩ := bounds 0
  obtain ⟨_, _, _⟩ := bounds 1
  rcases F2.eq_zero_or_one (x 0) with h | h <;> rcases F2.eq_zero_or_one (x' 0) with h' | h' <;>
    simp only [h, h', zero_add, CharTwo.add_self_eq_zero] <;> linarith

/-- The protocol whose output is `rule` of the two announcements. -/
theorem privatelyComputable_of_rule (rate : HasRate e q) (nonneg : 0 ≤ q) (half : q ≤ 1 / 2) (hε : 0 ≤ ε)
    (odds : 1 - q ≤ Real.exp ε * q) {φ : Str 1 → Str 1 → F2} (rule : (F2 × F2) × F2 × F2 → F2)
    (accurate : ∀ x y, ρ ≤ (unif (Str k × Str k)).ex fun r => (unif (Str k × Str k)).ex fun s =>
      if rule (announce e (x, r), announce e (y, s)) = φ x y then 1 else 0) : PrivatelyComputable φ ε ρ := by
  have output : Efficient fun (_ : ℕ) (v : (Str 1 × Str k × Str k) × (F2 × F2) × F2 × F2) => rule v.2 := by
    efficient [ptime_table rule]
  have talks : Talks enc (fun _ => 1) fun (_ : ℕ) x y => (announce e x, announce e y) :=
    .exchange (ptime_table (announce e) .var) (ptime_table (announce e) .var)
  obtain ⟨π, tape, write, hπ, -, -, runs⟩ := talks.exists_protocol (inA := fun _ x => x) (inB := fun _ x => x) (by ptime)
    (by ptime) (.prod (.str (.const k)) (.str (.const k))) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) output output
  have views (κ : ℕ) := (runs κ).2.1
  have outputs (κ : ℕ) (x y : Str 1) (r s : Str k × Str k) := (runs κ).2.2 (x, r) (y, s)
  have privacy := @announce_private _ _ _ rate nonneg half _ (Real.one_le_exp hε) odds
  refine ⟨π, hπ, fun x y => ?_, fun x y => .of_forall fun κ => ?_, fun x y y' _ D _ => ⟨_, .zero, fun κ => ?_⟩,
    fun x x' y _ D _ => ⟨_, .zero, fun κ => ?_⟩⟩
  · simpa [views, outputs] using Negligible.zero
  · simpa only [views, Law.pr_eq, Law.ex_map, Law.ex_prod, outputs] using accurate x y
  · simp only [views, Law.pr_bind, Law.ex_map, Law.ex_prod, add_zero]
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun r => privacy y y'
      (φ := fun m => (D κ ⟨x, tape κ r, write κ (announce e (x, r), m)⟩).pr (· = 1)) fun _ => Law.pr_nonneg _ _
  · simp only [views, Law.pr_bind, Law.ex_map, Law.ex_prod', add_zero]
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun r => privacy x x'
      (φ := fun m => (D κ ⟨y, tape κ r, write κ (m, announce e (y, r))⟩).pr (· = 1)) fun _ => Law.pr_nonneg _ _

/-- A little more noise than privacy needs costs little accuracy. -/
theorem exists_noise (hε : 0 < ε) (accuracy : ℝ → ℝ) (continuous : Continuous accuracy)
    (lt : ρ < accuracy (1 / (Real.exp ε + 1))) :
    ∃ (k : ℕ) (e : Str k → F2) (q : ℝ), HasRate e q ∧ 0 ≤ q ∧ q ≤ 1 / 2 ∧ 1 - q ≤ Real.exp ε * q ∧ ρ ≤ accuracy q := by
  have pos : 0 < Real.exp ε + 1 := by positivity
  have half : 1 / (Real.exp ε + 1) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith [Real.one_lt_exp_iff.2 hε])
  obtain ⟨_, _, ⟨low, high⟩, near⟩ := ((continuous.tendsto _).eventually_const_le lt).exists_Ioo_subset
  obtain ⟨k, e, q, rate, above, below⟩ :=
    exists_rate_between (one_div_pos.2 pos).le (lt_min half high) ((min_le_left _ _).trans (by norm_num))
  rw [lt_min_iff] at below
  exact ⟨k, e, q, rate, ((one_div_pos.2 pos).trans above).le, below.1.le, by linarith [(div_lt_iff₀ pos).1 above],
    near ⟨low.trans above, below.2⟩⟩

end Privacy

open Complexity Cryptography Privacy in
theorem privacy_for_free : PrivacyForFree := fun ε ρ hε => by
  have pos := Real.exp_pos ε
  have both {k : ℕ} {e : Str k → F2} {q : ℝ} (rate : HasRate e q) (x y : Str 1) (φ : (F2 × F2) × F2 × F2 → ℝ) :=
    ((unif _).ex_congr fun r => ex_announce rate y fun m => φ (announce e (x, r), m)).trans
      (ex_announce rate x fun m => q * (q * φ (m, y 0 + 1, 1) + (1 - q) * φ (m, y 0 + 1, 0)) +
        (1 - q) * (q * φ (m, y 0, 1) + (1 - q) * φ (m, y 0, 0)))
  refine ⟨fun lt => ?_, fun lt => ?_⟩
  · obtain ⟨k, e, q, rate, nonneg, half, odds, le⟩ := exists_noise hε (fun q => (1 - q) ^ 2 + q ^ 2) (by fun_prop)
      (lt.trans_eq (by rw [xorAccuracy]; field_simp; ring))
    refine privatelyComputable_of_rule rate nonneg half hε.le odds (fun m => m.1.1 + m.2.1) fun x y =>
      le_of_le_of_eq ?_ (both rate x y fun m => if m.1.1 + m.2.1 = XOR x y then 1 else 0).symm
    rcases F2.eq_zero_or_one (x 0) with h | h <;> rcases F2.eq_zero_or_one (y 0) with h' | h' <;>
      simp [XOR, h, h', CharTwo.add_self_eq_zero] <;> linarith
  · obtain ⟨k, e, q, rate, nonneg, half, odds, le⟩ := exists_noise hε (fun q => (1 - q) ^ 2 + 2 * (1 - q) * q ^ 2)
      (by fun_prop) (lt.trans_eq (by rw [andAccuracy]; field_simp; ring))
    let rule (m : (F2 × F2) × F2 × F2) : F2 := if m.1.1 = m.2.1 then m.1.1 else m.1.2
    refine privatelyComputable_of_rule rate nonneg half hε.le odds rule fun x y =>
      le_of_le_of_eq ?_ (both rate x y fun m => if rule m = AND x y then 1 else 0).symm
    rcases F2.eq_zero_or_one (x 0) with h | h <;> rcases F2.eq_zero_or_one (y 0) with h' | h' <;>
      simp [AND, rule, h, h', CharTwo.add_self_eq_zero] <;>
      linarith [mul_nonneg nonneg (mul_nonneg (sub_nonneg.2 half) (show 0 ≤ 1 - q by linarith))]

end OTThreshold
