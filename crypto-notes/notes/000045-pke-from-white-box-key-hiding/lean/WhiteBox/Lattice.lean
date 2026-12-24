import WhiteBox.Background.Indistinguishable
import WhiteBox.Lattice.Assumption
import WhiteBox.Lattice.Correctness
import WhiteBox.Lattice.Gaussian
import WhiteBox.Statements

/-!
# A compiler from LWE (Section 9)

The cipher just sums one entry of each table into a word `y`, at addresses that encode the vector `u = A r`, where `r` is a
long string of input bits (`Lattice/Cipher`). The compiler masks the tables so that the masks at such addresses add up to
about `⟨z, u⟩`, and publishes `p = z A + e` (`Lattice/Compiler`). This is the dual form of Regev's encryption in disguise.

* On a real input the program knows `r`, and removes the masks with `⟨p, r⟩`. A small error remains. The cipher does
  everything twice, with two nearly equal moduli, so that the program can make this error once with each sign
  (`errors_cancel`, in `Lattice/Correctness`).
* The addresses are almost uniform, by the leftover hash lemma (`addressBias_le`, in `Lattice/Access`).
* At the leaked addresses the sum of the masks is one more LWE sample, so `z` stays hidden, and with it the key
  (`success_leakage_le`, in `Lattice/Reduction`).

Those files give bounds at one size, and count the sampling errors that the paper ignores. Here we put in the paper's sizes.
The compiler draws its noise from fair coins, by a law `χ'` that is negligibly close to the law `χ` of the assumption.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Generator

namespace Lattice
variable {χ χ' : ℕ → Law ℤ} {r : ℕ → ℕ} {seed : ∀ t, Str (r t) → Seed (sizes t)}

private theorem negligible_noise (close : Negligible fun t => statDist (χ t) (χ' t)) :
    Negligible fun t => ((sizes t).N + 1 : ℕ) * statDist (χ t) (χ' t) :=
  close.poly_mul (polyBounded_of_pbound psizes.N.succ.pbound)

/-- **Correctness.** -/
theorem compiler_is_correct (samples : ∀ t, law (seed t) = seedLaw _ (χ' t))
    (close : Negligible fun t => statDist (χ t) (χ' t)) {c : ℕ} (small : ∀ t, ∀ e ∈ (χ t).support, e.natAbs ≤ t ^ c + c) :
    IsCorrect fun t => compiler (seed t) := by
  have words := negligible_div_two_pow (m := fun t => 4 * (sizes t).M + 2 + ((sizes t).N + 1) * (t ^ c + c))
    (by have := psizes; ptime)
  refine ((words.add negligible_slack).add (negligible_slack.add (negligible_noise close))).of_le (.of_forall fun t => ?_)
  have never : (χ t).pr (t ^ c + c < ·.natAbs) = 0 := Law.pr_eq_zero_iff.2 fun e mem => not_lt.2 (small t e mem)
  have rare : (χ' t).pr (t ^ c + c < ·.natAbs) ≤ statDist (χ t) (χ' t) :=
    ((close_statDist _ _).symm.pr_le _).trans_eq (by rw [never, zero_add])
  exact (abs_of_nonneg (Law.pr_nonneg ..)).trans_le ((error_le (samples t) (t ^ c + c)).trans (by gcongr))

/-- **The access pattern** is statistically uniform. -/
theorem compiler_has_uniform_access : HasUniformAccess fun t => compiler (seed t) := by
  simpa only [HasUniformAccess, statDist_access] using negligible_addressBias

/-- **Unbreakability under leakage:** an efficient adversary has negligible probability of finding the key. -/
theorem compiler_hides_the_key (samples : ∀ t, law (seed t) = seedLaw _ (χ' t))
    (close : Negligible fun t => statDist (χ t) (χ' t)) {s : Setting} (hard : SearchLWE s χ)
    {A : ∀ t, View (sizes t) → Law (Key (sizes t).params)} (hA : s.Adversary A) :
    Negligible fun t => success (A t) (compiler (seed t)).leakage := by
  refine ((negligible_solver hard hA).add ((negligible_slack.poly_mul (.const 8)).add (negligible_noise close))).of_le
    (.of_forall fun t => ?_)
  exact (abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)).trans_le (success_leakage_le (A t) (χ t) (samples t))

end Lattice

open Lattice

/-- **Theorem 9.1,** for any small noise. -/
theorem compiler_from_lwe_with_any_noise : CompilerFromLWEWithAnyNoise := by
  rintro s χ ⟨⟨c, small⟩, χ', samplable, close⟩ hard
  obtain ⟨r, seed, hr, hseed, samples⟩ := psample_seedLaw psizes (samplable_iff.1 samplable)
  replace samples (t : ℕ) := (samples t).symm
  have efficient : IsEfficient s fun t => compiler (seed t) := isEfficient_iff.2 (pgenerator_compiler psizes hr hseed _)
  have unbreakable : UnbreakableUnderLeakage s (fun t => compiler (seed t)) fun t => 1 / t ^ 1 := fun A hA => by
    filter_upwards [(compiler_hides_the_key samples close hard hA).abs_le_inv_pow 1, eventually_ge_atTop 2] with t rare large
    have half : (1 / t : ℝ) ≤ 1 / 2 := by exact_mod_cast one_div_natCast_le two_pos large
    rw [pow_one] at rare ⊢
    linarith [le_of_abs_le rare]
  have secure : IsSecure s fun t => compiler (seed t) :=
    { correct := compiler_is_correct samples close small
      pseudorandom := Setting.indistinguishable_of_statDist compiler_has_uniform_access
      unbreakable := ⟨1, unbreakable⟩ }
  exact ⟨_, _, efficient, secure, compiler_has_uniform_access,
    fun t => ⟨isCompiler _, rfl, rfl, rfl, fun _ => isModular_operation (sizes t).b_pos _⟩⟩

/-- **Theorem 9.1.** -/
theorem compiler_from_lwe : CompilerFromLWE := fun s => compiler_from_lwe_with_any_noise s _ isSmallNoise_gaussian

end WhiteBox
