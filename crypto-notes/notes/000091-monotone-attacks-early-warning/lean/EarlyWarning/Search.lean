import EarlyWarning.Definitions.Hardness
import EarlyWarning.Search.Integration
import EarlyWarning.Search.Success
import EarlyWarning.Search.Time

/-!
# From a distinguisher to a decoder (Section 9.2)

In general the advantage of a distinguisher is squared when it is turned into a decoder. The loss is smaller for one that rarely
accepts, and the right measure is the change in the *square root* of its acceptance probability.

For each `θ`, the `decoder` of Search/Decoder.lean finds the error vectors that change this square root by at least `θ`
(`decoder_succeeds`), in the time of about `2 ^ 15 / θ²` runs of the distinguisher (`decoder_runsIn`). So under the assumption
these vectors are rare.
-/

noncomputable section
namespace EarlyWarning
open Matrix Search

variable {ops : Set (ℕ → ℕ → ℕ)} {D : TopRows → Law Bool} {T : ℝ}

/-- `γ(e)`, the amount by which the syndrome of `e` raises the square root of the acceptance probability. -/
def Search.gain (D : TopRows → Law Bool) (e : ErrorVector) : ℝ := max 0 (√(acceptsSyndrome D e) - √(acceptsUniform D))

theorem Search.gain_le_one (e : ErrorVector) : gain D e ≤ 1 :=
  max_le zero_le_one ((sub_le_self _ (Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_one.2 (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)))

/-- **Equation (9.1).** Large gains are rare, or else the decoder would refute the assumption. -/
theorem Search.pr_gain_le (hard : DecodingCosts ops (2 ^ 162)) (time : RunsIn ops D T) (long : 2 ^ 38 ≤ T) (θ : ℝ) (pos : 0 < θ)
    (large : T / 2 ^ 147 ≤ θ ^ 2) (small : θ ≤ 1) : (χ t).pr (θ ≤ gain D ·) ≤ T / 2 ^ 147 / θ ^ 2 := by
  replace large : 1 / 2 ^ 109 ≤ θ ^ 2 := by linarith
  have succeeds : 0.9 * (χ t).pr (θ ≤ gain D ·) ≤ decodes (decoder D θ) := by
    rw [decodes, Law.ex_comm, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono_support _ fun e he => ?_
    split_ifs with h
    · have gap := le_sub_iff_add_le'.1 ((le_max_iff.1 h).resolve_left pos.not_ge)
      exact (mul_one _).trans_le (decoder_succeeds (hammingNorm_le_of_mem_support he) pos large gap)
    · exact (mul_zero _).trans_le (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
  have fast := decoder_runsIn time long large (pow_le_one₀ pos.le small)
  exact le_of_mul_le_mul_left (succeeds.trans ((hard _ _ fast).trans_eq (by ring))) (by norm_num)

/-- **Lemma 9.3.** `√α₁ ≤ √α₀ + √(77 T / 2 ^ 147)`. -/
theorem sqrt_accepts_le {ops} (hard : DecodingCosts ops (2 ^ 162)) {D : TopRows → Law Bool} {T : ℝ} (time : RunsIn ops D T)
    (long : 2 ^ 38 ≤ T) : √((χ t).ex (acceptsSyndrome D)) ≤ √(acceptsUniform D) + √(77 * T / 2 ^ 147) := by
  have second_moment : ((χ t).ex fun e => gain D e ^ 2) ≤ 77 * (T / 2 ^ 147) :=
    ex_sq_le_of_tail (fun _ => le_max_left _ _) gain_le_one (by linarith) (pr_gain_le hard time long)
  calc √((χ t).ex (acceptsSyndrome D)) ≤ √(acceptsUniform D) + √((χ t).ex fun e => gain D e ^ 2) :=
        sqrt_ex_le_add (Real.sqrt_nonneg _) fun _ => sub_le_iff_le_add'.1 (le_max_right _ _)
    _ ≤ _ := by grw [second_moment, mul_div_assoc]

end EarlyWarning
