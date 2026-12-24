import RangeAvoidance.Checksums.Definitions
import RangeAvoidance.Checksums.Translates

/-!
# Finding the right scale

A set with too many changes could mislead Arthur. So he works upward from the smallest set, and stops at the first that
shows him `μ` changes. The sets grow by a factor of at most 4, so he stops before the changes become too many to
recover (Section 3.1).

In the paper the algorithm names a scale, and Arthur checks that the smaller scales are sparse. Letting him choose the
scale gives an estimate that needs no prior bound on the number of changes.
-/

noncomputable section

namespace RangeAvoidance.Checksum

open Complexity Finset

variable {h : ℕ} {V : Type}

/-- The first scale at which `μ` changes are found, or else the last scale. -/
def stop (μ : ℕ) (found : ℕ → Finset (Change h V)) : ℕ := Nat.find (⟨h, .inl rfl⟩ : ∃ r, r = h ∨ μ ≤ #(found r))

theorem stop_le (μ : ℕ) (found : ℕ → Finset (Change h V)) : stop μ found ≤ h := Nat.find_min' _ (.inl rfl)

/-- The changes found at this scale, each standing for as many as the density of the set makes likely. -/
def climb (μ : ℕ) (found : ℕ → Finset (Change h V)) : Sample h V := (h - 2 * (stop μ found + 1), found (stop μ found))

/-- Let `part r` be the changed positions that lie in the set of the scale `r`. If all these parts are typical, and those of
at most `12 μ` positions are recovered, then the sample is fair. -/
theorem climb_estimates [DecidableEq V] {w w' : Str h → V} {g : Change h V → ℝ} {δ : ℝ} {μ : ℕ}
    {found : ℕ → Finset (Change h V)} (part : ℕ → Finset (Str h)) (hδ : 0 ≤ δ) (quarter : δ ≤ 1 / 4) (hμ : 1 ≤ μ)
    (last : part h = differences w w')
    (recovered : ∀ r ≤ h, #(part r) ≤ 12 * μ → found r = (part r).image fun a => (a, w a, w' a))
    (count : ∀ r ≤ h, Typical δ μ (1 / 2 ^ (h - 2 * (r + 1))) (differences w w') (part r) fun _ => 1)
    (total : ∀ r ≤ h, Typical δ μ (1 / 2 ^ (h - 2 * (r + 1))) (differences w w') (part r) fun a => g (a, w a, w' a)) :
    (climb μ found).Estimates w w' g (4 * δ) := by
  have injective : Function.Injective fun a => (a, w a, w' a) := fun _ _ eq => (Prod.mk.inj eq).1
  have one : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  -- The number of changes that one expects at the scale `r`.
  let load (r : ℕ) : ℝ := 1 / 2 ^ (h - 2 * (r + 1)) * #(differences w w')
  have nonneg (r : ℕ) : 0 ≤ load r := by positivity
  have near (r : ℕ) (hr : r ≤ h) : |#(part r) - load r| ≤ 1 / 4 * (load r + μ) := by
    have := count r hr
    simp only [Typical, sum_const, nsmul_eq_mul, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right quarter (by positivity))
  have grows {k : ℕ} (r : ℕ) (le : k ≤ h - 2 * (r + 1) + 2) : load r ≤ 4 * (1 / 2 ^ k * #(differences w w')) := by
    have : (2 : ℝ) ^ k ≤ 2 ^ (h - 2 * (r + 1) + 2) := pow_le_pow_right₀ one_le_two le
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_add] at this
    linarith
  have right (r : ℕ) (hr : r ≤ h) (light : load r ≤ 8 * μ) : found r = (part r).image fun a => (a, w a, w' a) :=
    recovered r hr (by
      have := (abs_le.1 (near r hr)).2
      exact_mod_cast (by linarith : (#(part r) : ℝ) ≤ 12 * μ))
  have top := stop_le μ found
  have light (r : ℕ) (hr : r ≤ stop μ found) : load r ≤ 8 * μ := by
    induction r with
    | zero =>
      have : (#(differences w w') : ℝ) ≤ 2 ^ h := by exact_mod_cast (card_le_univ _).trans_eq (by simp)
      have : (1 / 2 ^ h * #(differences w w') : ℝ) ≤ 1 := by rwa [one_div_mul_eq_div, div_le_one (by positivity)]
      linarith [grows (k := h) 0 (by omega)]
    | succ r ih =>
      have few := not_le.1 (not_or.1 (Nat.find_min _ hr)).2
      rw [right r (by omega) (ih (by omega)), card_image_of_injective _ injective] at few
      have few : (#(part r) : ℝ) < μ := by exact_mod_cast few
      have : load (r + 1) ≤ 4 * load r := grows (r + 1) (by omega)
      linarith [(abs_le.1 (near r (by omega))).1]
  have stopped : stop μ found = h ∨ μ ≤ #(found (stop μ found)) := Nat.find_spec (p := fun r => r = h ∨ μ ≤ #(found r)) _
  have sample := right _ top (light _ le_rfl)
  simp only [Sample.Estimates, climb]
  generalize stop μ found = r at *
  rw [sample, card_image_of_injective _ injective] at stopped
  rw [sample, sum_image injective.injOn]
  rcases stopped with rfl | many
  · rw [last, Nat.sub_eq_zero_of_le (by omega), pow_zero, one_mul, sub_self, abs_zero]
    positivity
  · have many : (μ : ℝ) ≤ #(part r) := by exact_mod_cast many
    have heavy : load r + μ ≤ 4 * load r := by linarith [(abs_le.1 (near r top)).2]
    have error := (total r top).trans (mul_le_mul_of_nonneg_left heavy hδ)
    have pos : (0 : ℝ) < 2 ^ (h - 2 * (r + 1)) := by positivity
    have scaled := mul_le_mul_of_nonneg_left error pos.le
    dsimp only [load] at scaled
    generalize (2 : ℝ) ^ (h - 2 * (r + 1)) = K at pos scaled
    refine (le_of_eq ?_).trans (scaled.trans_eq ?_)
    · conv_rhs => rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
      congr 1
      field_simp
    · field_simp

end RangeAvoidance.Checksum
