import OneHardCode.Objects.Conditions
import OneHardCode.Ring.Exponents
import Shared.LinearAlgebra.GrowthTactic

/-!
# The parameters of Step 2

With a constant `C`, lists have `2 ^ (C * s)` entries and relations have the length `2 ^ cost C s`, which is `2 ^ o(s)`. A stage
of the proof multiplies the exponent of that length by a constant or by the number of segments, and a larger `C` absorbs either.
This file has all the comparisons of growth rates that Step 2 needs.
-/

noncomputable section
namespace OneHardCode.Planting
open Filter

/-! ## The length of a relation -/

/-- The logarithm of `few s`. -/
def fewBits (s : ℕ) : ℕ := s / (Nat.log 2 s).sqrt

/-- The logarithm of the length of a relation. -/
def cost (C s : ℕ) : ℕ := C * (segments s + 1) ^ C * fewBits s

variable {C C' s : ℕ}

theorem mul_cost_le (k : ℕ) (le : k * C ≤ C' := by omega) (le' : C ≤ C' := by omega) : k * cost C s ≤ cost C' s := by
  simp only [cost, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul le (Nat.pow_le_pow_right (Nat.succ_pos _) le'))

theorem cost_le (le : C ≤ C' := by omega) : cost C s ≤ cost C' s := by simpa using mul_cost_le (s := s) 1 (by simpa using le) le

theorem size_le (le : C ≤ C' := by omega) : C * s ≤ C' * s := Nat.mul_le_mul_right s le

theorem segments_mul_cost_le (k C s : ℕ) (pos : 0 < k) : k * ((segments s + 1) * cost C s) ≤ cost (k * (C + 1)) s := by
  refine (Nat.mul_le_mul_left k ?_).trans (mul_cost_le k le_rfl (Nat.le_mul_of_pos_left _ pos))
  simp only [cost, pow_succ]
  linarith [Nat.zero_le ((segments s + 1) ^ C * (segments s + 1) * fewBits s)]

/-- What holds for all large `s`. -/
structure Large (C s : ℕ) : Prop where
  hundred : 100 ≤ cost C s
  sublinear : cost C s ≤ s
  cheap : cost C s ≤ C * s
  fewBits_le : fewBits s ≤ cost C s
  address : C * s ≤ few s
  key : segments s * s ≤ few s
  segments_pos : 0 < segments s
  segments_le : 2 * segments s ≤ s

theorem Large.few_le (large : Large C s) : few s ≤ 2 ^ cost C s := Exponent.mono le_rfl large.fewBits_le

theorem Large.self_le (large : Large C s) : s ≤ 2 ^ cost C s :=
  ((Nat.le_mul_of_pos_left s large.segments_pos).trans large.key).trans large.few_le

theorem Large.few_succ_le (large : Large 1 s) (le : 2 ≤ C) : few s + 1 ≤ 2 ^ cost C s := by
  have := large.few_le
  have := large.hundred
  exact Exponent.mono (a := 2 * cost 1 s) (by count_bits) (mul_cost_le 2)

theorem eventually_large (C : ℕ) (pos : 0 < C := by omega) : ∀ᶠ s in atTop, Large C s := by
  replace pos : 0 < C := pos
  have h₁ : ∀ᶠ s in atTop, 100 ≤ fewBits s := by unfold fewBits; growth
  have h₂ : ∀ᶠ s in atTop, cost C s ≤ s := by unfold cost fewBits segments; growth
  have h₃ : ∀ᶠ s in atTop, s * s ≤ few s := by unfold few; growth
  have h₄ : ∀ᶠ s in atTop, 1 ≤ segments s ∧ 2 * segments s ≤ s := by unfold segments; growth
  filter_upwards [h₁, h₂, h₃, h₄, eventually_ge_atTop C] with s h₁ h₂ h₃ h₄ h₅
  have le : fewBits s ≤ cost C s := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨h₁.trans le, h₂, h₂.trans (Nat.le_mul_of_pos_left s pos), le, (Nat.mul_le_mul_right s h₅).trans h₃,
    (Nat.mul_le_mul_right s (by omega)).trans h₃, h₄.1, h₄.2⟩

/-- The relations have the length `2 ^ o(s)`. -/
theorem eventually_cost_le (C : ℕ) {M : ℕ} (pos : 0 < M) : ∀ᶠ s in atTop, 2 * cost C s ≤ s / M :=
  (eventually_large (2 * M * C + C + 1)).mono fun s large =>
    (Nat.le_div_iff_mul_le pos).2 ((mul_right_comm _ _ _).trans_le (le_trans (mul_cost_le (2 * M)) large.sublinear))

/-! ## Reducing the number of shares -/

/-- The numbers allow `2 ^ (t + 1)` shares to be reduced to `2 ^ t'`, with keys of `k` bits and at the cost `2 ^ c`. Two keys are
shared among `t + r` blocks of `h` bits. Any `r` blocks have enough bits to hide them, each such set of blocks makes two new
shares, and there are at most `2 ^ c` monomials of degree `t + 1` in all the bits. -/
def Reducible (k t t' c : ℕ) : Prop :=
  ∃ r h j m, t + r ≤ 2 ^ j ∧ 2 * k + r * j < r * h ∧ r * j + 3 ≤ t' ∧ (t + r) * h ≤ 2 ^ m * t ∧ (m + 2) * (t + 1) ≤ c

/-- The first reduction leaves `2 ^ (s / log² s)` shares. It has `r = s / log⁴ s` and blocks of `log⁵ s` bits. -/
theorem reducible_first (C : ℕ) (pos : 0 < C) :
    ∀ᶠ s in atTop, Reducible (segments s * s) (cost C s) (s / Nat.log 2 s ^ 2 + 1) (cost (16 * (C + 1)) s) := by
  have spare : ∀ᶠ s in atTop, s / Nat.log 2 s ^ 4 + 1 ≤ fewBits s := by unfold fewBits; growth
  have hides : ∀ᶠ s in atTop,
      2 * (segments s * s) + s / Nat.log 2 s ^ 4 * (Nat.log 2 s + 2) < s / Nat.log 2 s ^ 4 * Nat.log 2 s ^ 5 := by
    unfold segments; growth
  have shares : ∀ᶠ s in atTop, s / Nat.log 2 s ^ 4 * (Nat.log 2 s + 2) + 3 ≤ s / Nat.log 2 s ^ 2 + 1 := by growth
  filter_upwards [spare, hides, shares, eventually_large C] with s spare hides shares large
  have twice : cost C s + s / Nat.log 2 s ^ 4 ≤ 2 * cost C s := by have := large.fewBits_le; omega
  have blocks : 2 * cost C s ≤ 2 ^ (Nat.log 2 s + 2) :=
    (Nat.mul_le_mul_left 2 (large.sublinear.trans (Nat.lt_pow_succ_log_self one_lt_two s).le)).trans (pow_succ' 2 _).ge
  have log : Nat.log 2 s ≤ 2 ^ (segments s + 1) := (Nat.lt_pow_succ_log_self one_lt_two _).le
  have block : 2 * Nat.log 2 s ^ 5 ≤ 2 ^ (5 * segments s + 7) := by count_bits
  refine ⟨_, _, _, 5 * segments s + 7, twice.trans blocks, hides, shares, ?_, le_trans ?_ (segments_mul_cost_le 16 C s (by omega))⟩
  · exact (Nat.mul_le_mul_right _ twice).trans ((mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ block))
  · have := large.hundred
    linarith [Nat.le_mul_of_pos_right (segments s) (show 0 < cost C s by omega), Nat.zero_le (segments s)]

/-- The second reduction leaves `2 ^ (log² s)` shares. It has `r = 1` and blocks of `s²` bits. -/
theorem reducible_second : ∀ᶠ s in atTop, Reducible (segments s * s) (s / Nat.log 2 s ^ 2) (Nat.log 2 s ^ 2 + 2) (cost 1 s) := by
  have pos : ∀ᶠ s in atTop, 1 ≤ s / Nat.log 2 s ^ 2 := by growth
  have hides : ∀ᶠ s in atTop, 2 * (segments s * s) + 1 * (Nat.log 2 s + 1) < 1 * s ^ 2 := by unfold segments; growth
  have shares : ∀ᶠ s in atTop, 1 * (Nat.log 2 s + 1) + 3 ≤ Nat.log 2 s ^ 2 + 2 := by growth
  have cheap : ∀ᶠ s in atTop, (3 * (Nat.log 2 s + 1) + 2) * (s / Nat.log 2 s ^ 2 + 1) ≤ fewBits s := by unfold fewBits; growth
  filter_upwards [pos, hides, shares, cheap, eventually_large 1] with s pos hides shares cheap large
  have log := Nat.lt_pow_succ_log_self one_lt_two s
  have blocks : s / Nat.log 2 s ^ 2 + 1 ≤ 2 ^ (Nat.log 2 s + 1) := (Nat.div_le_self _ _).trans_lt log
  exact ⟨_, _, _, _, blocks, hides, shares, (Exponent.mono (Exponent.mul blocks (Exponent.pow log.le)) (by omega)).trans
    (Nat.le_mul_of_pos_right _ pos), cheap.trans large.fewBits_le⟩

/-- The sharing along lines has few enough shares from the start. -/
theorem room_for_lines (C : ℕ) : ∀ᶠ s in atTop, (C * s) ^ 4 + 4 ≤ 2 ^ (Nat.log 2 s ^ 2 + 2) := by growth

/-! ## The input of a garbling -/

/-- The scale of the MinRank instance whose secret is the input of a garbling. -/
def hintBits (s : ℕ) : ℕ := s / Nat.log 2 s ^ 3

theorem tendsto_hintBits : Tendsto hintBits atTop atTop := by unfold hintBits; growth

theorem hintBits_fit : ∀ᶠ s in atTop, 100 ≤ hintBits s ∧ segments s * s ≤ 2 ^ hintBits s ∧ 1 ≤ Nat.log 2 s ^ 2 ∧
    Nat.log 2 s ^ 2 ≤ hintBits s ∧ 40 * hintBits s * (Nat.log 2 s ^ 2 + 2) ≤ fewBits s := by
  unfold hintBits segments fewBits
  growth

/-- Hardness slightly beyond every polynomial at this scale is polynomial hardness in `2 ^ s`. -/
theorem negligible_hint {e : ℝ} (pos : 0 < e) : Negl fun s => beyondPolynomial e (hintBits s) := negl_iff.2 fun c => by
  have : ∀ᶠ s : ℕ in atTop, (c : ℝ) * s ≤ (hintBits s : ℝ) ^ (1 + e) := by unfold hintBits; growth
  filter_upwards [this] with s h
  rw [beyondPolynomial, abs_of_pos (by positivity), one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

/-! ## Negligible errors -/

/-- A reduction from two hardness claims, with a feasible loss. -/
theorem reduce {P Q R : ℕ → ℝ → Prop} (hP : Negligibly P) (hQ : Negligibly Q) {loss : ℕ → ℕ} (linear : AtMostLinear loss)
    (H : ∀ᶠ s in atTop, ∀ ε δ δ', δ ≤ ε → δ' ≤ ε → P s δ → Q s δ' → R s (2 ^ loss s * ε)) : Negligibly R := by
  obtain ⟨δ, small, hP⟩ := hP
  obtain ⟨δ', small', hQ⟩ := hQ
  refine ⟨_, (small.abs.add small'.abs).feasible_mul (.two_pow linear), ?_⟩
  filter_upwards [H, hP, hQ] with s H hP hQ
  exact H _ _ _ (by linarith [le_abs_self (δ s), abs_nonneg (δ' s)]) (by linarith [le_abs_self (δ' s), abs_nonneg (δ s)]) hP hQ

end OneHardCode.Planting
