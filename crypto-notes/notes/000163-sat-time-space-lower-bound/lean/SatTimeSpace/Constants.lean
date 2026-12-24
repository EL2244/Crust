import SatTimeSpace.Statements
/-!
# The four constants

Each constant is the point where a polynomial turns from negative to positive. In terms of
d = c - 1 the coefficients of these polynomials change sign once, so by Descartes' rule there is only
one such point above 1.
-/
namespace SatTimeSpace

/-- From 1 on, the function `p` is negative below `r`, zero at `r` and positive above. -/
structure Threshold (p : ℝ → ℝ) (r : ℝ) : Prop where
  root : p r = 0
  neg_iff : ∀ {c}, 1 ≤ c → (p c < 0 ↔ c < r)
  pos_iff : ∀ {c}, 1 ≤ c → (0 < p c ↔ r < c)

/-- A polynomial of degree at most 5 in d = c - 1, whose coefficients change sign next to d². -/
def OneSignChange (p : ℝ → ℝ) : Prop :=
  ∃ a₅ a₄ a₃ a₂ a₁ a₀ : ℝ, (0 ≤ a₅ ∧ 0 ≤ a₄ ∧ 0 ≤ a₃ ∧ 0 ≤ a₁ ∧ 0 < a₀) ∧
    ∀ d, p (1 + d) = a₅ * d ^ 5 + a₄ * d ^ 4 + a₃ * d ^ 3 + a₂ * d ^ 2 - a₁ * d - a₀

variable {p : ℝ → ℝ} {r x y : ℝ}

/-- Descartes' rule: p(1 + d) / d² increases with d. -/
theorem OneSignChange.stays_positive (h : OneSignChange p) (hx : 1 ≤ x) (hxy : x < y)
    (nonneg : 0 ≤ p x) : 0 < p y := by
  obtain ⟨a₅, a₄, a₃, a₂, a₁, a₀, ⟨h₅, h₄, h₃, h₁, h₀⟩, expand⟩ := h
  obtain ⟨d, rfl⟩ : ∃ d, x = 1 + d := ⟨x - 1, by ring⟩
  have hd : 0 < d := lt_of_le_of_ne (by linarith) (by rintro rfl; linarith [expand 0])
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ y = 1 + (1 + s) * d :=
    ⟨(y - (1 + d)) / d, div_pos (by linarith) hd, by field_simp; ring⟩
  calc 0 < (1 + s) ^ 2 * (p (1 + d) + s * d ^ 3 *
        (a₅ * d ^ 2 * (3 + 3 * s + s ^ 2) + a₄ * d * (2 + s) + a₃)) +
        a₁ * d * s * (1 + s) + a₀ * s * (2 + s) := by positivity
    _ = _ := by rw [expand, expand]; ring

theorem OneSignChange.threshold (h : OneSignChange p) (hr : 1 ≤ r) (root : p r = 0) :
    Threshold p r := by
  have above : ∀ c, r < c → 0 < p c := fun c hc => h.stays_positive hr hc root.ge
  have below : ∀ c, 1 ≤ c → c < r → p c < 0 := fun c h1 hc =>
    not_le.1 fun nonneg => (h.stays_positive h1 hc nonneg).ne' root
  refine ⟨root, fun {c} h1 => ⟨fun sign => ?_, below c h1⟩, fun {c} h1 => ⟨fun sign => ?_, above c⟩⟩
  · rcases lt_trichotomy c r with hc | rfl | hc
    exacts [hc, absurd root sign.ne, absurd (above c hc) (lt_asymm sign)]
  · rcases lt_trichotomy c r with hc | rfl | hc
    exacts [absurd (below c h1 hc) (lt_asymm sign), absurd root sign.ne', hc]

theorem OneSignChange.threshold_largestRoot (h : OneSignChange p) (continuous : Continuous p)
    (signs : p 1 ≤ 0 ∧ 0 ≤ p 2) : Threshold p (largestRoot p) := by
  obtain ⟨r, ⟨hr, -⟩, root⟩ := intermediate_value_Icc one_le_two continuous.continuousOn signs
  have largest : IsGreatest {c | p c = 0} r :=
    ⟨root, fun c zero => not_lt.1 fun hc => (h.stays_positive hr hc root.ge).ne' zero⟩
  rw [largestRoot, largest.csSup_eq]
  exact h.threshold hr root

open Real in
/-- The equation for 2 cos(π/7) comes from cos(4π/7) = -cos(3π/7). -/
theorem threshold_c₀ : Threshold (fun c => c ^ 3 - c ^ 2 - 2 * c + 1) c₀ := by
  have large : 1 / 2 < cos (π / 7) := cos_pi_div_three ▸
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  have symmetric : cos (2 * (2 * (π / 7))) = -cos (3 * (π / 7)) := by
    rw [← cos_pi_sub]; congr 1; ring
  rw [cos_two_mul, cos_two_mul, cos_three_mul] at symmetric
  refine OneSignChange.threshold ⟨0, 0, 1, 2, 1, 1, by norm_num, fun d => by ring⟩
    (by unfold c₀; linarith) (mul_left_cancel₀ (a := cos (π / 7) + 1) (ne_of_gt (by linarith)) ?_)
  unfold c₀
  linear_combination symmetric

theorem threshold_cHidden : Threshold (fun c => c ^ 4 - 2 * c ^ 3 + c - 1) cHidden :=
  OneSignChange.threshold_largestRoot ⟨0, 1, 2, 0, 1, 1, by norm_num, fun d => by ring⟩
    (by fun_prop) (by norm_num)

theorem threshold_c₁ : Threshold (fun c => c ^ 3 + c ^ 2 - 5 * c - 1) c₁ :=
  OneSignChange.threshold_largestRoot ⟨0, 0, 1, 4, 0, 4, by norm_num, fun d => by ring⟩
    (by fun_prop) (by norm_num)

theorem threshold_cStar : Threshold (fun c => c ^ 2 * (c - 1) ^ 3 - c * (c - 1) - 1) cStar :=
  OneSignChange.threshold_largestRoot ⟨1, 2, 1, -1, 1, 1, by norm_num, fun d => by ring⟩
    (by fun_prop) (by norm_num)

/-! ## Their values -/

theorem Threshold.between (h : Threshold p r) (signs : 1 ≤ x ∧ 1 ≤ y ∧ p x < 0 ∧ 0 < p y) :
    x < r ∧ r < y :=
  ⟨(h.neg_iff signs.1).1 signs.2.2.1, (h.pos_iff signs.2.1).1 signs.2.2.2⟩

theorem value_c₀ : 1.80193 < c₀ ∧ c₀ < 1.80194 := threshold_c₀.between (by norm_num)

theorem value_cHidden : 1.86676 < cHidden ∧ cHidden < 1.86677 :=
  threshold_cHidden.between (by norm_num)

theorem value_c₁ : 1.90321 < c₁ ∧ c₁ < 1.90322 := threshold_c₁.between (by norm_num)

theorem value_cStar : 1.90879 < cStar ∧ cStar < 1.90880 := threshold_cStar.between (by norm_num)

theorem values : Values := ⟨value_c₀, value_cHidden, value_c₁, value_cStar⟩

end SatTimeSpace
