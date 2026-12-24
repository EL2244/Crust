import CipherToDecoding.Attacks
import CipherToDecoding.Encryption
import CipherToDecoding.FixedMatrices
import CipherToDecoding.LowerBound
import CipherToDecoding.LowerBound.Tight
import CipherToDecoding.NoisyCode
import CipherToDecoding.Reduction
import CipherToDecoding.Sanity
import CipherToDecoding.Search
import CipherToDecoding.Seeds.FewPairs
import CipherToDecoding.Seeds.Marked

/-!
# The theorems

Section 15.3. Key recovery gives pseudorandomness, the cipher at a second block length gives a seed, and the reduction
of `Reduction.lean` does the rest. What remains here is to choose the exponents. All of this is done for any ensemble of
matrices, that is, for any distribution in which the last matrix is random.

The other statements are proved in `Encryption`, `NoisyCode`, `Attacks`, `LowerBound` and `Sanity`.
-/

namespace CipherToDecoding
open Complexity Cryptography Filter

namespace Family
variable {y : ℝ} (E : Family y) (𝓛 : ∀ i, (E.member i).Ensemble)

/-- The argument for Theorem 7.4. The seed consists of the marked bits of a key. -/
theorem decodingHard_of_one_exponent : (E.HardAtOneExponent fun i => (𝓛 i).matrices) → LowNoiseDecodingHard := by
  rintro ⟨⟨y_lower, y_upper⟩, γ, ⟨γ_lower, γ_upper⟩, hard⟩
  obtain ⟨α, α_lower, α_upper⟩ := exists_between (lt_min γ_lower (show (1 + 2 * y) / 5 < y by linarith))
  obtain ⟨α_γ, α_y⟩ := lt_min_iff.1 α_upper
  have pos : 0 < α := by linarith
  have random := E.pseudorandomOnDense 𝓛 hard pos α_γ γ_upper
  have room : max 1 ((1 + y - 2 * α) / α) < 3 - y / α := by
    refine max_lt ?_ ?_
    · linarith [(div_lt_iff₀ pos).2 (show y < 2 * α by linarith)]
    · rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ pos]
      linarith
  obtain ⟨ξ, ξ_lower, ξ_upper⟩ := exists_between room
  obtain ⟨one_lt, marked⟩ := max_lt_iff.1 ξ_lower
  exact E.lowNoiseDecodingHard random pos (α_γ.trans γ_upper) α_y.le one_lt.le (by linarith)
    (E.seed_of_marked_bits random (by linarith) α_y.le (α_γ.trans γ_upper) marked)

/-- The argument for Corollary 16.3(b). The distinguisher works for every instance, so no dense distribution resists
it. -/
theorem eventually_finds_key {γ δ : ℝ} (y_pos : 0 < y) (γ_lower : min y ((1 + y) / 3) < γ) (γ_upper : γ < 1)
    (δ_pos : 0 < δ) : ∀ᶠ i in atTop,
      ¬Unpredictable ((E.member i).keyRecovery (𝓛 i).matrices (subexp γ (E.member i).n)) (subexp γ (E.member i).n)
        (1 - δ) := by
  obtain ⟨α, α_lower, α_γ⟩ := exists_between γ_lower
  have pos : 0 < α := (lt_min y_pos (by linarith)).trans α_lower
  obtain ⟨C, dense⟩ := E.eventually_dense 𝓛 δ_pos pos α_γ γ_upper
  have attack := known_pairs_can_be_distinguished y α α E pos le_rfl (α_γ.trans γ_upper)
    (lt_max_iff.2 ((min_lt_iff.1 α_lower).imp id fun _ => by linarith))
  filter_upwards [dense, attack] with i dense ⟨D, size, known, uniform⟩ hard
  obtain ⟨μ, -, random⟩ := dense hard
  have advantage := random (fun v => D v.2) (size.comp_proj IsProj.id.snd)
  simp only [Law.pr_bind, Law.pr_map, known, Law.ex_const] at advantage
  have two : 2 ≤ subexp α (E.member i).n := le_trans (by simp [subexp]) (subexp_mono pos.le _)
  linarith [(abs_le.1 advantage).2, one_div_le_one_div_of_le (two_pos (α := ℝ)) (Nat.ofNat_le_cast.2 two)]

/-- So the assumption is false at these exponents. -/
theorem not_keyRecoveryHard {γ : ℝ} (y_pos : 0 < y) (γ_lower : min y ((1 + y) / 3) < γ) (γ_upper : γ < 1) :
    ¬KeyRecoveryHard E.member (subexp γ) (subexp γ) fun i => (𝓛 i).matrices := fun ⟨_, δ_pos, hard⟩ =>
  let ⟨_, found, hard⟩ := ((E.eventually_finds_key 𝓛 y_pos γ_lower γ_upper δ_pos).and hard).exists
  found hard

/-- The argument for Theorem 7.5. The seed is a whole key, at a block length a little above `s ^ (1 / β)`. -/
theorem decodingHard_of_two_exponents : (E.HardAtTwoExponents fun i => (𝓛 i).matrices) → LowNoiseDecodingHard := by
  rintro ⟨y_pos, α, ⟨α_pos, α_upper⟩, β, ⟨β_pos, β_upper⟩, budget, many, few⟩
  have α_y : α ≤ y := not_lt.1 fun h => E.not_keyRecoveryHard 𝓛 y_pos ((min_le_left _ _).trans_lt h) α_upper many
  have slack : 0 < 3 - 1 / β := by linarith [div_pos y_pos α_pos]
  obtain ⟨α₀, lower, upper⟩ := exists_between
    ((div_lt_iff₀' slack).2 ((div_lt_iff₀ α_pos).1 (by linarith : y / α < 3 - 1 / β)))
  have pos : 0 < α₀ := (div_pos y_pos slack).trans lower
  have room : y / α₀ < 3 - 1 / β := (div_lt_iff₀' pos).2 ((div_lt_iff₀ slack).1 lower)
  obtain ⟨ξ, ξ_lower, ξ_upper⟩ := exists_between (show 1 / β < 3 - y / α₀ by linarith)
  exact E.lowNoiseDecodingHard (E.pseudorandomOnDense 𝓛 many pos upper α_upper) pos (upper.trans α_upper) (by linarith)
    (((one_lt_div β_pos).2 β_upper).trans ξ_lower).le (by linarith)
    (E.seed_of_few_pairs 𝓛 few β_pos β_upper ξ_lower (by linarith [(one_lt_div pos).2 (upper.trans_le α_y)]))

end Family

/-- **Theorem 7.4.** -/
theorem key_recovery_makes_decoding_hard : KeyRecoveryMakesDecodingHard := fun _ E =>
  E.decodingHard_of_one_exponent fun _ => .uniform

/-- **Theorem 1.1.** -/
theorem simple_cipher_makes_decoding_hard : SimpleCipherMakesDecodingHard := fun h => by
  have hard := key_recovery_makes_decoding_hard 1 simpleFamily
    ⟨⟨by norm_num, by norm_num⟩, 0.61, ⟨by norm_num, by norm_num⟩, 1 / 10, by norm_num,
      h.mono fun _ h => Unpredictable.mono h le_rfl (by norm_num)⟩
  exact ⟨hard, decoding_gives_encryption hard⟩

/-- **Theorem 7.5.** -/
theorem two_amounts_of_data_make_decoding_hard : TwoAmountsOfDataMakeDecodingHard := fun _ E =>
  E.decodingHard_of_two_exponents fun _ => .uniform

/-- **Theorem 7.6.** -/
theorem almost_all_fixed_matrices_serve : AlmostAllFixedMatricesServe := fun y E =>
  E.ae_assumptions.mono fun _ ⟨one, two⟩ hard =>
    hard.elim (key_recovery_makes_decoding_hard y E ∘ one) (two_amounts_of_data_make_decoding_hard y E ∘ two)

/-- **One random matrix is enough.** -/
theorem one_random_matrix_is_enough : OneRandomMatrixIsEnough := fun _ E others hard =>
  hard.elim (E.decodingHard_of_one_exponent fun i => .ofOthers (others i))
    (E.decodingHard_of_two_exponents fun i => .ofOthers (others i))

/-- **Corollary 16.3(b).** -/
theorem key_can_be_recovered : KeyCanBeRecovered := fun _ _ _ E y_pos ⟨lower, upper⟩ δ_pos =>
  E.eventually_finds_key (fun _ => .uniform) y_pos lower upper δ_pos

/-- By Lemma 9.1, exhaustive search finds the key. -/
theorem few_pairs_determine_key : FewPairsDetermineKey := fun _ E => E.exhaustive_search

end CipherToDecoding
