import MaxCutOneWay.Function.Parameters

/-!
# The parameters for cliques of a constant size

The `n` vertices of a part are split into `a` groups of `b ≈ n ^ σ`. The tables then have about `n ^ (2 σ)` entries
however large the clique is, while the number `b ^ k` of secrets grows with `k`.

For constant `k`, any base `B` that tends to infinity slowly makes the carries cheap. We take `B ≈ log n`, where the
paper takes `2 ^ √(log n)`.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

attribute [local instance] Scale.polynomial

/-- The parameters for cliques of `3 (h + 1)` vertices. There are about `log² n` copies. -/
def cliqueParameters (σ : ℚ) (h n : ℕ) : Parameters where
  k := 3 * (h + 1)
  a := n / approxPow n σ + 1
  b := approxPow n σ
  B := logScale n + 1
  copies := repetitions n

namespace cliqueParameters
variable {σ : ℚ} (h : ℕ)

instance (n : ℕ) : (cliqueParameters σ h n).Valid where
  thirds := ⟨_, rfl⟩
  three_le := show 3 ≤ 3 * (h + 1) by omega
  a_pos := Nat.succ_pos _
  base := Nat.succ_le_succ (Nat.succ_pos _)
  copies_pos := repetitions_pos n

/-- The groups cover the vertices of a part. -/
theorem covers (n : ℕ) : n ≤ (cliqueParameters σ h n).a * (cliqueParameters σ h n).b :=
  ((Nat.lt_mul_div_succ n (NeZero.pos (approxPow n σ))).trans_eq (mul_comm ..)).le

variable (nonneg : (0 : ℝ) ≤ σ) (le_one : (σ : ℝ) ≤ 1)
include nonneg

theorem grows_b : Grows (fun n => (cliqueParameters σ h n).b) σ := grows_approxPow nonneg

include le_one

theorem grows_a : Grows (fun n => (cliqueParameters σ h n).a) (1 - σ) :=
  have : Grows (fun n => n / approxPow n σ) (1 - σ) :=
    Grows.length.div_of_rpow_le le_one (.of_forall (rpow_le_approxPow nonneg))
  (.infer : Grows (fun n => n / approxPow n σ + 1) (1 - σ))

/-- The retries and the carries cost next to nothing, and there are enough copies against any polynomial. -/
theorem sizes {θ : ℝ} (pos : 0 < θ) (y : ℝ) :
    Parameters.Exponents (cliqueParameters σ h) σ ((h + 1) * (1 - σ)) (3 * (h + 1) * σ) 0 θ y where
  vertices := grows_b h nonneg
  pieces := ((grows_a h nonneg le_one).pow (3 * (h + 1) / 3)).mono
    (by rw [Nat.mul_div_cancel_left _ three_pos, Nat.cast_succ])
  secrets := ((grows_b h nonneg).pow (3 * (h + 1))).mono (by rw [Nat.cast_mul, Nat.cast_succ h, Nat.cast_ofNat])
  retries c := MerklePuzzles.Small.grows (m := fun n => (c * logScale n) ^ (3 * (h + 1)))
  carries := by
    obtain ⟨B₀, large⟩ := eventually_atTop.1 (eventually_le_rpow ((3 * (h + 1)).choose 2) pos)
    exact ⟨pos, (eventually_le_logScale B₀).mono fun n le => large (logScale n + 1) (Nat.le_succ_of_le le)⟩
  copies := Negligible.pow_repetitions (p := 7 / 8) (by norm_num) (by norm_num) y

theorem tame [Model] : Parameters.Tame (cliqueParameters σ h) :=
  have sizes := sizes h nonneg le_one one_pos 0
  have b : Param fun n => approxPow n σ := param_approxPow nonneg
  { param_k := inferInstanceAs (Param fun _ => 3 * (h + 1))
    param_a := inferInstanceAs (Param fun n => n / approxPow n σ + 1)
    param_b := b
    param_B := inferInstanceAs (Param fun n => logScale n + 1)
    param_copies := inferInstanceAs (Param repetitions)
    small_k := ⟨.const (3 * (h + 1))⟩
    small_B := inferInstanceAs (MerklePuzzles.Small fun n => logScale n + 1)
    small_copies := inferInstanceAs (MerklePuzzles.Small repetitions)
    pieces := sizes.pieces.poly
    secrets := sizes.secrets.poly }

end cliqueParameters
end MaxCutOneWay
