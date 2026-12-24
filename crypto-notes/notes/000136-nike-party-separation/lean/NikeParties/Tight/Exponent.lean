import NikeParties.Tight.Tightness

/-! # Theorem 5.3 would be false with any smaller exponent -/

namespace NikeParties

open Complexity Filter

/-- **The exponent is the best possible,** as the protocol with a constant `q` and lists of one key shows. -/
theorem exponentOptimal : ExponentOptimal := by
  intro O M k d _ e hd hdk he nike
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (k + d + 1) := ⟨_, rfl⟩
  have large : k + d + 1 < q := hq ▸ Nat.lt_two_pow_self
  obtain ⟨P, efficient, size, agreement, secure⟩ := tightness O M k d d (fun _ => q) hd hdk le_rfl
    (PTime.const q).polyTime (fun _ => ⟨_, hq⟩) (.inr fun _ => by omega) nike
  simp only [Nat.sub_self, pow_zero] at size
  have q1 : (1 : ℝ) < q := Nat.one_lt_cast.2 (by omega)
  have q0 := one_pos.trans q1
  -- In the limit, the bound is `(q ^ (-d)) ^ e` and Eve succeeds with probability at most `q ^ (-k)`.
  have inverse (j : ℕ) : 1 / (q : ℝ) ^ j = (q : ℝ) ^ (-j : ℝ) := by rw [Real.rpow_neg q0.le, Real.rpow_natCast, one_div]
  have lt : 1 / (q : ℝ) ^ k < (1 / (q : ℝ) ^ d) ^ e := by
    rw [inverse, inverse, ← Real.rpow_mul q0.le, Real.rpow_lt_rpow_left_iff q1]
    linarith [(lt_div_iff₀ (Nat.cast_pos.2 hd)).1 he]
  obtain ⟨δ, pos, lt⟩ : ∃ δ > 0, 1 / (q : ℝ) ^ k + δ < (1 / (q : ℝ) ^ d) ^ e :=
    ⟨((1 / (q : ℝ) ^ d) ^ e - 1 / (q : ℝ) ^ k) / 2, by linarith, by linarith⟩
  have loses (E) (hE : PPT O M.attackers E) : ∀ᶠ n in atTop, (P n).success (E n) ≤ (P n).agreement ^ e - δ := by
    obtain ⟨ε, small, loses⟩ := secure E hE
    have limit := ((tendsto_sub_nhds_zero_iff.1 (tendsto_of_negligible agreement)).rpow_const (p := e)
      (.inl (by positivity))).sub (tendsto_of_negligible small)
    filter_upwards [limit.eventually_const_lt (lt.trans_eq (sub_zero _).symm)] with n close
    linarith [loses n]
  refine ⟨fun attack => ?_, P, δ, pos, efficient, size, loses⟩
  obtain ⟨Eve, hEve, -, wins⟩ := attack P _ 1 efficient size
  obtain ⟨n, ⟨wins, loses⟩, small⟩ :=
    ((wins.and (loses Eve hEve)).and (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const pos)).exists
  simp only [Nat.cast_one, div_one, pow_one] at wins
  linarith

end NikeParties
