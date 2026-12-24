import PermutablePRP.Quantum.Generator.Extraction
import PermutablePRP.Quantum.Generator.FreshBits
import Shared.Cryptography.OneWay.Construction

/-! # A test of the generator gives an inverter that consults it -/

noncomputable section
namespace PermutablePRP.BlackBox
open Complexity Cryptography Hill

variable {Y : Type} [Bits Y] {D : Y → Law F2} {n m S : ℕ} {f : Str n → Str m} {ε : ℝ}

/-- The size of the inverter, not counting its runs of the test, when that test has advantage `1 / S`. -/
def inverterSize (n m S : ℕ) : ℕ :=
  S + columns n * (yield n * (2 * height n)) + yield n * height n + glSize (m + n) 0 (accuracy n S) + (3 * n + 1) * (m + n)

/-- **The reduction.** If consulting `D` does not help to invert `f`, then the generator that is built from `f` fools `D`.
Both `inverterSize` and `loss` are polynomials in `n`, `m` and `S`. -/
theorem Withstands.fools_generator (h : Withstands f D (inverterSize n m S) ε) (hS : 0 < S) (small : loss n m S * ε ≤ 1) :
    Fools (accepts D) S (1 / S) (law (generator f)) (unif _) := by
  -- The hardness of `f` leaves `k` bits to spare.
  obtain ⟨k, lower, upper⟩ : ∃ k, margin n m S ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * (margin n m S + 1) :=
    ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le,
      (pow_succ' 2 _).trans_le (Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 _))⟩
  have hε : ε ≤ 1 / (2 ^ k) ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left upper 2)
      (le_trans (by positivity) h.guess)).trans small
  have hk : k ≤ n := by
    have le := le_of_one_div_le_one_div (by positivity) (h.guess.trans hε)
    rw [← pow_mul, pow_le_pow_iff_right₀ one_lt_two] at le
    omega
  have tall : 0 < height n := by unfold height copies; positivity
  have wide : 0 < columns n := Nat.zero_lt_succ _
  have fresh := (h.mono hε).fools_stream (by unfold accuracy; positivity)
  refine (fools_staircase (good := fun i w => Fresh f k i w.2) (fun _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩) fresh
    (pr_few_fresh_le f hk)).mono le_rfl ?_
  calc _ = 1 / (2 * S) + margin n m S / 2 ^ k * (1 / (2 * S) : ℝ) := by
        rw [← Nat.cast_mul, ← height]
        simp only [glError, margin, accuracy]
        push_cast
        field_simp
        ring
    _ ≤ 1 / (2 * S) + 1 * (1 / (2 * S)) := by
        gcongr
        exact div_le_one_of_le₀ (by exact_mod_cast lower) (by positivity)
    _ = 1 / S := by ring

end PermutablePRP.BlackBox
