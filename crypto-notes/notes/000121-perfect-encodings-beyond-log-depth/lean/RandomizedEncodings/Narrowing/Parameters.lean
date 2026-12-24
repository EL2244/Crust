import RandomizedEncodings.Narrowing.Scales

/-! # The choice of parameters (the end of Section 11)

Take `u ≈ t ^ (s + 6)` for a large constant `s`, and `c = 1 / (s + 6)`. A circuit of depth `u ^ (1 + c) ≈ t u` then has
`t³` slices. Up to factors `log t`, they take `u / t³` links of rate `2 ^ t²`, and so a total rate of `2 ^ (u / t)`. -/

noncomputable section

namespace RandomizedEncodings.Narrowing

open Complexity Filter

/-- Every large `u` is within a constant factor of `(2 ^ l) ^ p` for a large `l`. -/
theorem exists_scale {P : ℕ → Prop} {p : ℕ} (hp : p ≠ 0) (h : ∀ᶠ l in atTop, P l) :
    ∀ᶠ u in atTop, ∃ l, P l ∧ u < (2 ^ l) ^ p ∧ (2 ^ l) ^ p ≤ 2 ^ p * u := by
  obtain ⟨l₀, h⟩ := eventually_atTop.1 h
  have base : 1 < 2 ^ p := Nat.one_lt_two_pow hp
  filter_upwards [eventually_ge_atTop ((2 ^ p) ^ l₀), eventually_gt_atTop 0] with u hu hpos
  refine ⟨Nat.log (2 ^ p) u + 1, h _ ((Nat.le_log_of_pow_le base hu).trans (Nat.le_succ _)), ?_⟩
  rw [pow_right_comm]
  exact ⟨Nat.lt_pow_succ_log_self base u,
    by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hpos.ne')⟩

theorem floor_rpow_le {u t p : ℕ} (hp : p ≠ 0) (h : u ≤ t ^ p) : ⌊(u : ℝ) ^ (1 + 1 / (p : ℝ))⌋₊ ≤ t ^ (p + 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  refine Nat.floor_le_of_le ?_
  calc (u : ℝ) ^ (1 + 1 / (p : ℝ)) ≤ ((t : ℝ) ^ p) ^ (1 + 1 / (p : ℝ)) :=
        Real.rpow_le_rpow u.cast_nonneg (by exact_mod_cast h) (by positivity)
    _ = _ := by rw [← Real.rpow_natCast_mul t.cast_nonneg, mul_one_add, mul_one_div_cancel hp]; norm_cast

theorem le_rpow {r u t a p : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ht : 1 ≤ t) (hr : r ≤ t ^ a) (hu : t ^ p ≤ u)
    (h : (a : ℝ) ≤ p * δ) : (r : ℝ) ≤ (u : ℝ) ^ δ :=
  calc (r : ℝ) ≤ (t : ℝ) ^ (a : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hr
    _ ≤ (t : ℝ) ^ (p * δ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) h
    _ = ((t : ℝ) ^ p) ^ δ := Real.rpow_natCast_mul t.cast_nonneg p δ
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) hδ

/-- For a circuit of size `2 ^ u` and depth `u ^ (1 + c)`, a chain of width `2 ^ O(u)` and total rate at most `2 ^ u`
leads from the outputs to linear forms. It consists of `r ≤ u ^ δ` groups of `g` links, each of depth below `u`. -/
theorem chain_of_circuit {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ c < δ ∧ ∃ C : ℕ, ∀ᶠ u : ℕ in atTop,
    ∃ ϰ ρ r g : ℕ, 1 ≤ ϰ ∧ 1 ≤ r ∧ 1 ≤ g ∧ (r : ℝ) ≤ (u : ℝ) ^ δ ∧ g * ϰ + 2 ≤ u ∧ g * ρ * r ≤ u ∧
      ∀ (ℓ k : ℕ) (f : Str ℓ → Str k), HasSizeDepth f (2 ^ u) ((u : ℝ) ^ (1 + c)) →
        Chain ϰ ρ (C * u) (r * g) (Set.range (outputBit f)) (linearForms ℓ) := by
  obtain ⟨C, wide⟩ := crosses_wide
  obtain ⟨σ, hσ⟩ := exists_nat_gt ((C + 1) / δ)
  rw [div_lt_iff₀ hδ] at hσ
  have hC : (0 : ℝ) ≤ C := C.cast_nonneg
  have hCδ := mul_nonneg hC hδ.le
  obtain ⟨s, hs⟩ : ∃ s, s = C + 1 + σ := ⟨_, rfl⟩
  obtain ⟨A, hA, crossing⟩ := wide s (by omega)
  refine ⟨1 / (s + 6 : ℕ), by positivity, ?_, 1 + 2 * A * 2 ^ (s + 6), ?_⟩
  · rw [div_lt_iff₀ (by positivity), hs]
    push_cast
    linarith
  filter_upwards [exists_scale (p := s + 6) (by omega) (crossing.and ((eventually_gt_atTop 0).and
    (eventually_mul_pow_le (2 ^ (s + 7) * A ^ (s + 1)) (s + 2))))] with u hu
  obtain ⟨l, ⟨cross, hl, logs⟩, below, above⟩ := hu
  replace cross := cross _ rfl
  generalize 2 ^ l = t at cross logs below above
  -- `Q` collects the logarithmic factors in the number of links.
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (A * l) ^ s := ⟨_, rfl⟩
  have hA : 0 < A := hA
  have hQ2 : 2 ≤ Q := hQ ▸ Nat.le_mul_of_pos_right 2 (by positivity)
  replace logs : 2 ^ (s + 6) * (A * l ^ 2) * Q ≤ t := le_trans (le_of_eq (by rw [hQ]; ring)) logs
  have hQt : Q ≤ t := (Nat.le_mul_of_pos_left Q (by positivity)).trans logs
  have ht : 0 < t := by omega
  have hQ0 : 0 < Q := by omega
  have rate : A * l ^ 2 * Q * t ^ (s + 5) ≤ u := Nat.le_of_mul_le_mul_left
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left (t ^ (s + 5)) logs).trans above)) (Nat.two_pow_pos (s + 6))
  have hu : t ^ (s + 5) ≤ u := (Nat.le_mul_of_pos_left _ (by positivity)).trans rate
  refine ⟨t ^ (C + 1), A * l ^ 2 * t ^ 2, t ^ C * Q, t ^ (σ + 4), Nat.pow_pos ht, Nat.mul_pos (Nat.pow_pos ht) hQ0,
    Nat.pow_pos ht, ?_, ?_, le_trans (le_of_eq (by rw [hs]; ring)) rate, fun ℓ k f hf => ?_⟩
  · exact le_rpow (a := C + 1) hδ.le ht (Nat.mul_le_mul_left _ hQt) hu (by rw [hs]; push_cast; linarith)
  · have : t ≤ t ^ (s + 4) := Nat.le_self_pow (by omega) t
    have : t ^ (s + 4) * 2 ≤ t ^ (s + 5) := Nat.mul_le_mul_left _ (hQ2.trans hQt)
    rw [← pow_add, show σ + 4 + (C + 1) = s + 4 by omega]
    omega
  · refine (cross.circuit (j := t ^ 3) hf (below.trans_eq (by ring)) (Nat.pow_pos ht)
      ((floor_rpow_le (by omega) below.le).trans_eq (by ring)) ?_).mono ?_ subset_rfl
    · calc _ < 2 * (t ^ 3 * (A * l * t) ^ s) := lt_two_mul_self (by positivity)
        _ = _ := by rw [hQ, hs]; ring
    · linarith [Nat.mul_le_mul_left A above]

end RandomizedEncodings.Narrowing
