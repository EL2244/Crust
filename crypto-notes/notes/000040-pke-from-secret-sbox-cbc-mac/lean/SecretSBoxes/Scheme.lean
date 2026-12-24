import SecretSBoxes.Scheme.Setting
import ThreeXors.ExplicitGeneralTheorem
import ThreeXors.Paper.Translation.Conclusions
import ThreeXors.Paper.Translation.GateLists

/-!
# The two requirements give public keys (Section 7)

Nothing here mentions S-boxes. The general construction of *Three XORs and an AND Gate* has three hypotheses: (Pads),
(Shallow) and (Hint). We import two theorems from that paper, with their proofs: `pads_give_public_keys` is Fact 6.13, and
`matrix_gives_pads` is Fact 6.14.

* `Scheme/Copies` and `Scheme/PseudorandomSum`: many copies of an unpredictable sum of products add up to a pseudorandom one.
* `Scheme/LookupMatrix`: with fresh tables for each row it is a lookup matrix, which gives (Pads).
* `Scheme/ShallowFunction`: with unit vectors for pointers it has low depth, which gives (Shallow).
* `Scheme/Hint`: the labels give (Hint).
* `Scheme/Setting` and `Scheme/Scales` choose the constants and the word lengths.
-/

namespace SecretSBoxes
open Filter Generic Scheme

/-- **The two requirements give public keys,** if the sum of products withstands the `C K ^ ε`-th power of its length in
examples. -/
theorem requirements_give_public_keys {ε : ℝ} (pos : 0 < ε) (c : ℕ) : ∃ C > (0 : ℝ), ∀ (K t : ℕ) (ρ : ℝ), 0 < K → 0 < t →
    C * t * (K : ℝ) ^ ε ≤ ρ → GivesPublicKeys (Requirements K t c) ρ := by
  -- Choose a setting that allows `K` factors.
  obtain ⟨x, fine⟩ := exists_nat_gt (1 / ε)
  have x_pos : 0 < x := Nat.cast_pos.1 ((one_div_pos.2 pos).trans fine)
  obtain ⟨κ, c₀, ⟨κ_pos, -⟩, -, construction, -⟩ := ThreeXors.pads_give_public_keys
  obtain ⟨j₀, settings⟩ := ThreeXors.matrix_gives_pads κ c₀ x κ_pos x_pos
  obtain ⟨C, choose_setting⟩ := exists_setting κ j₀ ((div_le_iff₀' pos).1 fine.le)
  obtain ⟨ρ₀, labels⟩ := labels_supply c
  refine ⟨35 * C + ρ₀ + 1, by positivity, fun K t ρ K_pos t_pos enough => ?_⟩
  obtain ⟨j, large, factors, ω_le, U_le⟩ := choose_setting K K_pos
  obtain ⟨setting, z₀, pads⟩ := settings j large
  obtain ⟨for_sums, for_labels⟩ := enough_samples pos K_pos t_pos U_le enough
  -- The requirements supply its three hypotheses.
  let W := x * (E κ * j + 4)
  have sums := sums_supply (W := W) c K_pos t_pos factors (Nat.mul_lt_mul_of_pos_left (by omega) x_pos)
    (le_trans (by omega) (Nat.le_mul_of_pos_left _ x_pos)) j.two_pow_pos ω_le for_sums
  replace labels := labels K t W ρ for_labels
  have hypotheses {L : ℕ → ℕ}
      (sums : ∀ᶠ z in atTop, LookupMatrix (U κ j * z) K z z (L z + 2 ^ j * z) ∧ ShallowWeakPrf (U κ j * z) (W * z) W (L z))
      (labels : ∀ᶠ z in atTop, HintIsHard ((W + 1) * z) (L z)) : ∃ z₁, ∀ z ≥ z₁, Hypothesis κ W j z (L z) :=
    eventually_atTop.1 <| ((sums.and labels).and (eventually_ge_atTop z₀)).mono
      fun z ⟨⟨⟨matrix, shallow⟩, hint⟩, large⟩ => ⟨pads z large K (L z) factors matrix, shallow, hint⟩
  -- The construction does the rest.
  obtain ⟨polynomial, subexponential⟩ := construction _ j setting
  refine ⟨fun hard => ?_, fun hard => ?_⟩
  · exact Bridges.encryption_polynomial (polynomial fun q => hypotheses (sums.polynomial hard q) (labels.polynomial hard q)).1
  · obtain ⟨r, r_pos, sums, labels⟩ :=
      ((eventually_gt_atTop 0).and ((sums.subexponential hard).and (labels.subexponential hard))).exists
    obtain ⟨encryption, -, -, obfuscation⟩ := subexponential r r_pos (hypotheses sums labels)
    exact ⟨Bridges.encryption_exponential encryption, obfuscation.onDescriptions.for_gate_lists⟩

open Cryptography ThreeXors.Paper in
/-- The obfuscator also meets the shared library's definition, which asks for correctness only circuit by circuit. -/
theorem GivesPublicKeys.obfuscationExists {hard : (w M Z : ℕ) → Prop} {ρ : ℝ} (gives : SecretSBoxes.GivesPublicKeys hard ρ)
    (isHard : SubexponentiallyHard hard ρ) : ObfuscationExists (AtSize fun t => 2 ^ t) :=
  Attackers.GateListObfuscatorExists.obfuscationExists (V := circuits) (gives.subexponential isHard).2

end SecretSBoxes
