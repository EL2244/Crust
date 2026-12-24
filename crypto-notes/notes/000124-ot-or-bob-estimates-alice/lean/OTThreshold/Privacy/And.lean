import OTThreshold.Privacy.OneBit

/-! # AND with nearly optimal accuracy (Proposition 15.4)

Each party chooses the input `0` with a small probability `w`, and only executions with the output `0` count. For a party
with the input `1`, that output already changes the odds on the other input by nearly the full factor `l`, so the rest of its
view adds next to nothing. Yet given that output the two inputs are negatively correlated. -/

namespace OTThreshold.Privacy
open Complexity Cryptography

variable {V : Type} [Coded V] {l : ℚ} {ρ : ℝ} {k : ℕ} {t : Estimate}

/-- The paper's `g(y) · 1[C = 0]`. -/
def score (t : Estimate) (y c : F2) : ℚ := if c = 0 then if y = 0 then -1 else t.val else 0

theorem abs_score_le (t : Estimate) (y c : F2) : |score t y c| ≤ 1 := by
  rw [score]
  split_ifs <;> simp [t.abs_le_one]

/-- The mean of a party's sign. Bob takes `s = 0` and Alice `s = 1`. -/
def signedScore (t : Estimate) (s y c : F2) : Estimate :=
  ⟨(Estimate.ofBit s).val * score t y c,
    abs_le.1 <| (abs_mul _ _).trans_le (mul_le_one₀ (Estimate.abs_le_one _) (abs_nonneg _) (abs_score_le t y c))⟩

theorem cast_signedScore (t : Estimate) (s y c : F2) :
    ((signedScore t s y c).val : ℝ) = bitSign s * ((if y = 0 then -1 else t.val : ℝ) * if c = 0 then 1 else 0) := by
  rw [signedScore, Rat.cast_mul, Estimate.cast_ofBit, score]
  split_ifs <;> simp

theorem gain_le_of_le {G t : ℝ} (le : G ≤ t) (f : ℝ) : 2 * G * f - f ^ 2 ≤ t * G - G * max (t - 2 * f) 0 := by
  rcases le_total 0 (t - 2 * f) with h | h
  · rw [max_eq_left h]
    linarith [sq_nonneg f]
  · rw [max_eq_right h]
    linarith [sq_nonneg (f - t), mul_nonneg (sub_nonneg.2 le) (neg_nonneg.2 h)]

/-- The value `t` is chosen so that by privacy the score has a nonnegative mean on every event that the party can decide.
Then the mean-square advantage is at most `t` times the mean of the score, which is `w * D`. -/
theorem IsPrivate.gainLE_and {view : ℕ → F2 → Law V} (hview : IsPrivate l view) (hl : 0 ≤ l) {out : ℕ → V → F2}
    (hout : Efficient out) (nonneg : (0 : ℝ) ≤ t.val) (ht : (1 - 1 / 2 ^ k) * (t.val : ℝ) = l * (1 / 2 ^ k)) (s : F2) {D : ℝ}
    (hD : LimsupLE .univ (fun κ => l * (view κ 1).pr (out κ · = 0) - (view κ 0).pr (out κ · = 0)) D) :
    GainLE (inputs k) view out (signedScore t s) (t.val * (1 / 2 ^ k) * D) := fun h => by
  let shortfall (c : F2) (f : Estimate) : ℚ := if c = 0 then max (t.val - 2 * ((Estimate.ofBit s).val * f.val)) 0 / 3 else 0
  have range (c : F2) (f : Estimate) : 0 ≤ shortfall c f ∧ shortfall c f ≤ 1 := by
    have signed := (abs_mul _ _).trans_le (mul_le_one₀ (Estimate.ofBit s).abs_le_one (abs_nonneg _) f.abs_le_one)
    simp only [shortfall]
    split_ifs
    · exact ⟨div_nonneg (le_max_right _ _) (by norm_num),
        (div_le_one (by norm_num)).2 (max_le (by linarith [(abs_le.1 signed).1, t.2.2]) (by norm_num))⟩
    · norm_num
  have privacy := hview.test_predictor hl hout h shortfall (by unfold shortfall; ptime) range 0 1
  have pointwise (y c : F2) (f : Estimate) : 2 * ((signedScore t s y c).val : ℝ) * f.val - f.val ^ 2 ≤
      (if y = 0 then -1 else t.val : ℝ) * (t.val * (if c = 0 then 1 else 0) - 3 * shortfall c f) := by
    by_cases zero : c = 0
    · have := gain_le_of_le (G := if y = 0 then -1 else t.val) (t := t.val) (by split_ifs <;> linarith) (bitSign s * f.val)
      rw [mul_pow, bitSign_sq] at this
      simp only [cast_signedScore, shortfall, ite_eq_left zero]
      push_cast [Estimate.cast_ofBit]
      linarith
    · simpa [cast_signedScore, shortfall, zero] using sq_nonneg (f.val : ℝ)
  refine ((hD.const_mul (c := t.val * (1 / 2 ^ k)) (by positivity)).add
    (privacy.const_mul (c := 3 * (1 / 2 ^ k)) (by positivity))).mono (fun κ => ?_) (by simp)
  refine ((inputs k).ex_mono fun y => (view κ y).ex_mono fun v => (h.run κ v).ex_mono (pointwise y (out κ v))).trans_eq ?_
  rw [ex_inputs]
  simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_const, ← Law.pr_eq, ite_true, one_ne_zero, ite_false]
  rw [← mul_assoc (1 - 1 / 2 ^ k : ℝ), ht]
  ring

/-- A party's mean-square advantage, from the chance `1 - ρ` of an error. At optimal accuracy `d` is `0`. -/
theorem gainLE_and {view : ℕ → F2 → F2 → Law V} (hview : ∀ x, IsPrivate l (view · x)) (hl : 0 ≤ l) {out : ℕ → V → F2}
    (hout : Efficient out) (nonneg : (0 : ℝ) ≤ t.val) (ht : (1 - 1 / 2 ^ k) * (t.val : ℝ) = l * (1 / 2 ^ k)) (s : F2) {d : ℝ}
    (hd : (l + 1) * (1 - ρ) - 1 ≤ d) (accurate : ∀ y, LimsupLE .univ (fun κ => (view κ 1 y).pr (out κ · ≠ y)) (1 - ρ))
    (x : F2) : GainLE (inputs k) (view · x) out (signedScore t s) (t.val * (1 / 2 ^ k) * if x = 0 then (l : ℝ) else d) := by
  have hl' : (0 : ℝ) ≤ l := mod_cast hl
  refine (hview x).gainLE_and hl hout nonneg ht s ?_
  rcases F2.eq_zero_or_one x with rfl | rfl
  · exact .of_eventually (.of_forall fun κ =>
      (sub_le_self _ (Law.pr_nonneg _ _)).trans (mul_le_of_le_one_right hl' (Law.pr_le_one _ _)))
  · refine ((((accurate 1).const_mul hl').add (accurate 0)).add (.const (-1))).mono (fun κ => ?_)
      (by rw [ite_eq_right one_ne_zero]; linarith)
    simp only [F2.ne_one_iff]
    linarith [(view κ 1 0).pr_not (out κ · = 0)]

namespace OneBit
variable (P : OneBit V l ρ (· * ·))

/-- Accuracy bounds three of the four chances of the output `0`, and privacy bounds the fourth. -/
theorem correlation_and (hl : 1 ≤ l) (ht : (1 - 1 / 2 ^ k) * (t.val : ℝ) = l * (1 / 2 ^ k)) {d : ℝ} (nonneg : 0 ≤ d)
    (hd : (l + 1) * (1 - ρ) - 1 ≤ d) :
    LimsupLE .univ (fun κ => P.mean k κ fun x y v =>
      -((signedScore t 1 x (P.outA κ v.1)).val * (signedScore t 0 y (P.outA κ v.1)).val))
      (-((1 / 2 ^ k) ^ 2 * ((l - 1) ^ 2 / l - (l + 1) * d))) := by
  have hl : (1 : ℝ) ≤ l := mod_cast hl
  have pos : (0 : ℝ) < l := by linarith
  let error (x y : F2) (κ : ℕ) : ℝ := (P.views κ x y).pr fun v => P.outA κ v.1 ≠ x * y
  have accurate (x y : F2) : LimsupLE .univ (error x y) (1 - ρ) := P.accurateA x y
  have privacy : LimsupLE .univ (fun κ => error 0 1 κ - l * error 0 0 κ) 0 := by
    have one (c : F2) : c ≠ 0 ↔ c = 1 := by decide +revert
    simp only [error, zero_mul, one]
    exact P.alice 0 (fun κ v => .pure (P.outA κ v)) (by efficient [P.efficientA.call]) 1 0
  have total := (((((LimsupLE.const (1 - 2 * l)).add (privacy.const_mul (inv_pos.2 pos).le)).add
    ((accurate 0 1).const_mul (sub_nonneg.2 ((inv_le_one_of_one_le₀ hl).trans hl)))).add
    ((accurate 1 0).const_mul pos.le)).add ((accurate 1 1).const_mul (sq_nonneg (l : ℝ)))).const_mul
    (sq_nonneg (1 / 2 ^ k : ℝ))
  refine total.mono (fun κ => le_of_eq ?_) ?_
  · have product (x y c : F2) : -(((signedScore t 1 x c).val : ℝ) * (signedScore t 0 y c).val) =
        (if x = 0 then -1 else t.val : ℝ) * ((if y = 0 then -1 else t.val : ℝ) * if c = 0 then 1 else 0) := by
      simp only [cast_signedScore, bitSign_zero, bitSign_one]
      split_ifs <;> ring
    have weigh (φ : F2 → ℝ) : ((inputs k).ex fun y => (if y = 0 then -1 else t.val : ℝ) * φ y) =
        1 / 2 ^ k * (l * φ 1 - φ 0) := by
      rw [ex_inputs, ite_eq_left rfl, ite_eq_right one_ne_zero]
      linear_combination φ 1 * ht
    simp only [mean, product, Law.ex_const_mul, ← Law.pr_eq, weigh, error, mul_zero, mul_one, F2.ne_one_iff]
    simp only [Law.pr_not]
    field_simp
    ring
  · rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have inverse := mul_inv_cancel₀ pos.ne'
    have small := inv_le_one_of_one_le₀ hl
    rw [show (l - 1 : ℝ) ^ 2 / l = l - 2 + (l : ℝ)⁻¹ by field_simp; ring]
    linarith [mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ l + 1 - (l : ℝ)⁻¹ by linarith),
      mul_nonneg (inv_pos.2 pos).le nonneg, congrArg (· * ρ) inverse]

/-- **Proposition 15.4.** -/
theorem otExists_and {Z : Set (ℕ → Advice)} (resists : ∀ z ∈ Z, P.Resists z) (hl : 1 < l)
    (accurate : nearlyBestAccuracy l < ρ) : OTExistsAgainst Z .univ := by
  have hl' : (1 : ℝ) < l := mod_cast hl
  have pos : (0 : ℝ) < l := by linarith
  -- The paper's margin (15.4), with `d = (l + 1) γ`.
  obtain ⟨d, nonneg, hd, margin⟩ : ∃ d : ℝ, 0 ≤ d ∧ (l + 1) * (1 - ρ) - 1 ≤ d ∧ d < (l - 1) ^ 2 / l / (2 * l + 1) := by
    refine ⟨max 0 _, le_max_left _ _, le_max_right _ _, max_lt (by have := sub_pos.2 hl'; positivity) ?_⟩
    refine lt_of_lt_of_eq (b := (l + 1) * (1 - nearlyBestAccuracy l) - 1) (by nlinarith) ?_
    rw [nearlyBestAccuracy]
    field_simp
    ring
  rw [lt_div_iff₀ (by positivity), ← sub_pos] at margin
  -- A small enough `w = 2⁻ᵏ`, and `t = l w / (1 - w)`.
  obtain ⟨k, large⟩ := pow_unbounded_of_one_lt (1 + max (l : ℝ) (l * l / ((l - 1) ^ 2 / l - d * (2 * l + 1)))) one_lt_two
  rw [← lt_sub_iff_add_lt', max_lt_iff] at large
  have room : (0 : ℝ) < 2 ^ k - 1 := pos.trans large.1
  let t : Estimate := .clip (l / (2 ^ k - 1))
  have value : (t.val : ℝ) = l / (2 ^ k - 1) := by
    rw [Estimate.cast_clip_of_abs_le] <;> push_cast
    · rfl
    · rw [abs_of_pos (div_pos pos room)]
      exact (div_le_one room).2 large.1.le
  have t_nonneg : (0 : ℝ) ≤ t.val := value ▸ (div_pos pos room).le
  have ht : (1 - 1 / 2 ^ k) * (t.val : ℝ) = l * (1 / 2 ^ k) := by rw [value]; field_simp
  have small : (t.val : ℝ) * l < (l - 1) ^ 2 / l - d * (2 * l + 1) := by
    rw [value, div_mul_eq_mul_div]
    exact (div_lt_comm₀ room margin).2 large.2
  refine P.otExists k _ _ _ ?_ (P.correlation_and hl.le ht nonneg hd)
    (fun z hz => gainLE_and (view := fun κ x y => (P.views κ x y).map fun v => (v.1, z κ)) (resists z hz).alice
      (by linarith) (by efficient [P.efficientA.call]) t_nonneg ht 0 hd
      fun y => by simpa only [one_mul, Law.pr_map] using P.accurateA 1 y)
    (fun z hz => gainLE_and (view := fun κ y x => (P.views κ x y).map fun v => (v.2, z κ)) (resists z hz).bob
      (by linarith) (by efficient [P.efficientB.call]) t_nonneg ht 1 hd
      fun x => by simpa only [mul_one, Law.pr_map] using P.accurateB x 1)
  have mean : ((inputs k).ex fun x => t.val * (1 / 2 ^ k) * if x = 0 then (l : ℝ) else d) =
      (1 / 2 ^ k) ^ 2 * (t.val * l + l * d) := by
    rw [ex_inputs, ite_eq_left rfl, ite_eq_right one_ne_zero]
    linear_combination 1 / 2 ^ k * d * ht
  rw [mean, abs_of_nonneg (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

end OneBit
end OTThreshold.Privacy
