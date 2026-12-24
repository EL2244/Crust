import PlantedXor.ChosenCiphertexts
import PlantedXor.Levels
import PlantedXor.Lookup
import PlantedXor.Sanity
import PlantedXor.Scheme
import PlantedXor.Scheme.NoiseLaw
import PlantedXor.Variants.Conditions
import PlantedXor.Variants.Independent
import PlantedXor.Variants.LinearTests
import Shared.Cryptography.Strings

/-!
# Public-key encryption from planted XOR

The proof, from the top down:

* this file: Theorem 1.1 is the reduction from search to decision (`Variants`), followed by the security of the scheme;
* `Scheme`: the scheme is secure, and MinRank is hard, because noisy sums of rows look uniform;
* `NoisyRows`: they do, because a decomposition of a uniform family can be garbled into a code with fresh noise
  (`FreshNoise`), and such a code turns short strings into long families;
* `IdentityFactor`, `Shortening`, `Factoring`: every family has a decomposition, because a key can be shortened;
* `Lookup`: a key can be shortened, because a lookup has low degree up to an error of low rank.

`Hybrids` and `Masking` are the language in which all this is said, and `Attackers` translates it into statements about
circuits and algorithms. `ChosenCiphertexts` builds the second scheme, and `Levels` draws corollaries from the concrete bounds.

Below `Scheme`, sizes are counted in *digits*, that is, as powers of one large number `q`. `Hybrids/Setting` explains this.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

/-- **Theorem 1.1.** -/
theorem gives_encryption : GivesEncryption := by
  intro δ pos lt
  obtain ⟨α, -, hα, half, -, -, J, t, r, secret, runs, -, secure, -⟩ := chosen_plaintext_security δ pos lt
  have suffice := sufficient_conditions δ α hα half lt
  exact ⟨α, hα, J, t, r, secret, runs, fun k few hard => secure (suffice.search k few hard)⟩

/-- **The assumption of Christ and Gunn suffices.** -/
theorem christ_gunn_suffices : ChristGunnSuffices := by
  intro δ' pos lt hard
  obtain ⟨δ, pos, below⟩ := exists_rat_btwn pos
  obtain ⟨α, hα, half, p, s, c, E, efficient, correct, -, secure⟩ := chosen_ciphertext_security δ pos (below.trans lt)
  have suffice := sufficient_conditions δ α hα half (below.trans lt)
  exact ⟨p, s, c, E, efficient, correct, secure (suffice.christGunn δ' below.le lt ⟨δ, rfl⟩ hard)⟩

/-- The conclusion in the form in which the shared library, and so the other papers, state it. -/
theorem encryption_exists {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < δ / 2 ∧ (Assumption δ α → EncryptionExists Polynomially) := by
  obtain ⟨α, -, hα, half, -, -, J, t, r, secret, runs, -, secure, -⟩ := chosen_plaintext_security δ pos lt
  have hJ : PTime enc J := ((samplable_iff.1 runs.efficient.gen).map (f := fun _ keys => keys.2) PTime.var.snd).length
  refine ⟨α, hα, half, fun hard => .of_scheme runs.efficient fun c => ?_⟩
  filter_upwards [secure hard c, eventually_gt_atTop 0] with n secure pos
  exact ⟨fun μ => (runs.correct n pos μ).trans (by positivity), secure.hides⟩

/-- The case of `log M` summands, in which there is no exponent `α` to choose. -/
theorem encryption_exists_of_log_summands {δ : ℝ} (pos : 0 < δ) (lt : δ < 1)
    (hard : Polynomially fun M => SearchHard ⌊(M : ℝ) ^ δ⌋₊ M (Nat.clog 2 M)) : EncryptionExists Polynomially := by
  obtain ⟨α, hα, half, encryption⟩ := encryption_exists pos lt
  exact encryption ((sufficient_conditions δ α hα half lt).search (Nat.clog 2) (by growth) hard)

end PlantedXor
