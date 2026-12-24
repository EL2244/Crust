import AnyHardCode.LargeField.Shapes
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.Logb

/-! # What graph isomorphism costs

By Babai's theorem, the solver's one question about graphs adds only a quasi-polynomial term to its size. -/

namespace AnyHardCode
open Filter Real Shared

/-- Since `log n` is at least `log 3 > 1`, a further power of it absorbs any constant. -/
theorem _root_.Shared.QuasiPolyBounded.le_two_rpow {f : ℕ → ℕ} (h : QuasiPolyBounded f) :
    ∀ᶠ C : ℕ in atTop, ∀ n ≥ 3, (f n : ℝ) ≤ 2 ^ logb 2 n ^ C := by
  obtain ⟨c, le⟩ := h
  have above : 1 < logb 2 3 := (lt_logb_iff_rpow_lt one_lt_two three_pos).2 (by norm_num)
  obtain ⟨j, large⟩ := pow_unbounded_of_one_lt (1 + c : ℝ) above
  filter_upwards [eventually_ge_atTop (j + c)] with C hC n three
  have base : logb 2 3 ≤ logb 2 n := logb_two_le_logb_two three_pos (mod_cast three)
  have one : 1 ≤ logb 2 n := above.le.trans base
  have exponent := calc ((Nat.log 2 n ^ c + c : ℕ) : ℝ)
    _ ≤ logb 2 n ^ c + c := by push_cast; grw [natLog_two_le_logb]
    _ ≤ (1 + c) * logb 2 n ^ c := by nlinarith [one_le_pow₀ (n := c) one]
    _ ≤ logb 2 n ^ (j + c) := by grw [pow_add, large, base]
    _ ≤ logb 2 n ^ C := pow_le_pow_right₀ one hC
  grw [← exponent, rpow_natCast]
  exacts [mod_cast le n, one_le_two]

/-- One quasi-polynomial size is enough for the graphs of all codes whose prime is at most `B`. -/
theorem Babai.exists_bound (babai : Babai) :
    ∃ G, QuasiPolyBounded G ∧ ∀ (s : Shape) (B : ℕ), s.p ≤ B → ∀ v ≤ 3 * (s.n * s.p) ^ 2, IsoCircuit v (G B) := by
  obtain ⟨c, babai⟩ := babai
  refine ⟨fun B => 2 ^ (Nat.log 2 (3 * (B * B) ^ 2) + 2) ^ c, by fun_prop, fun s B le v few =>
    (babai v).imp fun _ circuit => circuit.mono ?_⟩
  grw [few, s.n_lt_p, le] <;> norm_num

/-- A larger exponent absorbs that size, and any constant factor `k`. -/
theorem Babai.exists_exponent (babai : Babai) (k C : ℕ) :
    ∃ C' : ℕ, ∀ s : Shape, ∃ G, (∀ v ≤ 3 * (s.n * s.p) ^ 2, IsoCircuit v G) ∧
      ∀ (S : ℕ) (η : ℝ), k * (S * s.p ^ C / η ^ 2 + G) ≤ S * s.p ^ C' / η ^ 2 + 2 ^ logb 2 s.p ^ C' := by
  obtain ⟨G, growth, circuits⟩ := babai.exists_bound
  obtain ⟨C', small, larger⟩ := (((QuasiPolyBounded.const k).mul growth).le_two_rpow.and (eventually_ge_atTop (k + C))).exists
  refine ⟨C', fun s => ⟨G s.p, circuits s _ le_rfl, fun S η => ?_⟩⟩
  have three := s.three_le_p
  have power : k * s.p ^ C ≤ s.p ^ C' := calc
    _ ≤ s.p ^ (k + C) := by grw [pow_add, ← Nat.lt_pow_self (n := k) (by omega)]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) larger
  calc _ = S * (k * s.p ^ C : ℕ) / η ^ 2 + (k * G s.p : ℕ) := by push_cast; ring
    _ ≤ _ := by grw [power, small _ three, Nat.cast_pow]

end AnyHardCode
