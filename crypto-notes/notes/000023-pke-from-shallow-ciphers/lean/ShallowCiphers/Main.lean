import ShallowCiphers.CircularSecurity
import ShallowCiphers.Formulas.Universal
import ShallowCiphers.Learning
import ShallowCiphers.LowRank.CipherTables
import ShallowCiphers.Networks
import ShallowCiphers.Prediction
import ShallowCiphers.Prediction.Pseudorandomness
import ShallowCiphers.PseudorandomFunctions
import ShallowCiphers.PublicKeys

/-! # Public-key encryption from shallow block ciphers

The proof has the three parts of the paper's introduction.

1. `LowRank`: low depth is a kind of structure. Shallow tables that look random have hidden low rank.
2. `PublicKeys`: such tables give public keys, if the hint problem is hard.
3. `CircularSecurity`: a solver for the hint problem of size t searches for witnesses of almost (log t)² bits. So hardness
   beyond 2^√v makes the hint problem hard.

The cipher supplies both the shallow tables (`Formulas`) and the hard witnesses, which are its keys (`Prediction`,
`Learning`). Beside the main line, `Networks` shows that ciphers designed like AES qualify, `Oracle` that no proof can
treat the cipher as a black box, and `OtherHypotheses` what else can replace the hint problem. `Examples` tests the
definitions. -/

namespace ShallowCiphers
open Complexity Cryptography Filter

/-! ## The main theorem -/

theorem cipher_meets_both_hypotheses : Statements.CipherMeetsBothHypotheses := by
  intro E s shallow keys pos hard
  have learning {σ : ℝ} (pos : 0 < σ) (lt : σ < s) : LearningIsHard σ :=
    learning_is_hard shallow le_rfl keys hard pos (by linarith)
  exact ⟨(learning (half_pos pos) (half_lt_self pos)).formulas (half_pos pos), fun σ σ_pos σ_lt =>
    (learning (σ := (σ + s) / 2) (by linarith) (by linarith)).shortWitnesses σ_pos.le (by linarith)⟩

theorem any_shallow_cipher : Statements.AnyShallowCipher := by
  intro E s shallow keys half_lt hard β β_lt
  -- Choose exponents with max(1, β) < γ < 2σ < 2s.
  obtain ⟨γ, above, γ_lt⟩ := exists_between (max_lt (show 1 < 2 * s by linarith) β_lt)
  obtain ⟨one_lt_γ, β_lt_γ⟩ := max_lt_iff.1 above
  obtain ⟨σ, γ_lt', σ_lt⟩ := exists_between (show γ / 2 < s by linarith)
  obtain ⟨formulas, witnesses⟩ := cipher_meets_both_hypotheses E s shallow keys (by linarith) hard
  -- Low depth is a kind of structure.
  have lowRank : LowRankCanLookRandom := hidden_low_rank formulas
  -- Enough hardness gives circular security.
  have hints : HintProblemIsHard γ :=
    circular_security_from_hardness formulas σ (by linarith) (witnesses σ (by linarith) σ_lt) γ (by linarith)
  -- Together they give public keys.
  exact encryption_from_low_rank lowRank γ one_lt_γ hints β β_lt_γ

/-! ## The general theorem -/

/-- Parts 1 and 2: the two requirements give encryption (Section 3). -/
theorem encryption_of_requirements {γ β : ℝ} (formulas : PseudorandomFormulasExist)
    (hints : ∀ γ' < γ, HintProblemIsHard γ') (one_lt : 1 < γ) (β_lt : β < γ) : PKE β :=
  let ⟨γ', above, below⟩ := exists_between (max_lt one_lt β_lt)
  encryption_from_low_rank (hidden_low_rank formulas) γ' (max_lt_iff.1 above).1 (hints γ' below) β (max_lt_iff.1 above).2

theorem scheme_from_hint_problem : Statements.SchemeFromHintProblem := fun formulas hints β =>
  encryption_of_requirements (γ := max 1 β + 1) formulas (fun γ _ => hints γ)
    (by linarith [le_max_left 1 β]) (by linarith [le_max_right 1 β])

theorem scheme_from_key_dependent_messages : Statements.SchemeFromKeyDependentMessages :=
  fun formulas γ one_lt secure _ β_lt =>
    encryption_of_requirements formulas (circular_security_from_kdm formulas one_lt secure) one_lt β_lt

/-- All three parts. The threshold 1/2 is where the exponent 2σ of the hint problem passes 1. -/
theorem scheme_from_short_witnesses : Statements.SchemeFromShortWitnesses := fun formulas σ half_lt witnesses _ β_lt =>
  encryption_of_requirements formulas (circular_security_from_hardness formulas σ half_lt witnesses) (by linarith) β_lt

theorem scheme_from_program_witnesses : Statements.SchemeFromProgramWitnesses := fun none σ half_lt witnesses _ β_lt =>
  have formulas := formulas_iff_no_natural_properties.2 none
  encryption_of_requirements formulas (circular_security_from_program_witnesses formulas half_lt witnesses)
    (by linarith) β_lt

theorem scheme_from_universal_hints : Statements.SchemeFromUniversalHints := fun formulas γ one_lt hints _ β_lt =>
  encryption_of_generalized_hints (hidden_low_rank formulas) (hints.generalized (by linarith)) one_lt β_lt

/-! ## Keyed functions, and longer keys -/

theorem any_function_that_is_hard_to_learn : Statements.AnyFunctionThatIsHardToLearn := by
  intro σ half_lt hard β β_lt
  obtain ⟨σ', above, below⟩ := exists_between (max_lt half_lt (show β / 2 < σ by linarith))
  obtain ⟨half_lt', β_lt'⟩ := max_lt_iff.1 above
  have formulas : PseudorandomFormulasExist := hard.formulas (by linarith)
  have witnesses : ShortWitnessesAreHard σ' := hard.shortWitnesses (by linarith) below
  exact scheme_from_short_witnesses formulas σ' half_lt' witnesses β (by linarith)

theorem any_key_length : Statements.AnyKeyLength := by
  intro E α s shallow one_le keys s_large hard β β_lt
  have α_pos : 0 < α := by linarith
  rw [mul_div_assoc] at β_lt
  obtain ⟨σ, above, below⟩ := exists_between <|
    max_lt ((lt_div_iff₀ α_pos).2 (by linarith) : 1 / 2 < s / α) (show β / 2 < s / α by linarith)
  obtain ⟨half_lt, β_lt'⟩ := max_lt_iff.1 above
  have learning : LearningIsHard σ := learning_is_hard shallow one_le keys hard (by linarith) ((lt_div_iff₀ α_pos).1 below)
  exact any_function_that_is_hard_to_learn σ half_lt learning β (by linarith)

theorem any_pseudorandom_function : Statements.AnyPseudorandomFunction := by
  intro F c s half_lt secure
  have formulas : PseudorandomFormulasExist := formulas_of_pseudorandom_function (by linarith) secure
  have witnesses : ShortWitnessesAreHard s := short_witnesses_of_pseudorandom_function secure
  exact scheme_from_short_witnesses formulas s half_lt witnesses

/-! ## Security in the usual sense -/

theorem stronger_than_polynomial_security : Statements.StrongerThanPolynomialSecurity :=
  fun _ one_lt scheme => scheme.publicKeyEncryptionExists one_lt

theorem one_secure_cipher_suffices : Statements.OneSecureCipherSuffices := by
  rintro s half_lt ⟨E, shallow, keys, secure⟩
  obtain ⟨s', above, below⟩ := exists_between (lt_min half_lt one_half_lt_one)
  obtain ⟨lt, lt_one⟩ := lt_min_iff.1 below
  have hard : E.HardToPredict s' := secure.hardToPredict (by linarith) lt lt_one
  have scheme : PKE (s' + 1 / 2) := any_shallow_cipher E s' shallow keys above hard _ (by linarith)
  exact scheme.publicKeyEncryptionExists (by linarith)

theorem every_cipher_is_broken_in_minicrypt : Statements.EveryCipherIsBrokenInMinicrypt := by
  intro minicrypt E shallow keys (unbroken : ∀ᶠ _ in atTop, _)
  have hard : E.HardToPredict (51 / 100) := unbroken.mono fun _ => not_and.1
  have scheme : PKE (101 / 100) := any_shallow_cipher E _ shallow keys (by norm_num) hard _ (by norm_num)
  exact minicrypt (scheme.publicKeyEncryptionExists (by norm_num))

theorem encryption_from_complexity_theory : Statements.EncryptionFromComplexityTheory := by
  intro noNaturalProofs threeSat
  have scheme : PKE (101 / 100) := scheme_from_short_witnesses (formulas_iff_no_natural_properties.2 noNaturalProofs) _
    (by norm_num) (short_witnesses_of_three_sat threeSat) _ (by norm_num)
  exact scheme.publicKeyEncryptionExists (by norm_num)

end ShallowCiphers
