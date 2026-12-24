import OwnKey.CounterMode
import OwnKey.MixedCipher
import OwnKey.Scheme
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Notions

/-! # A shallow cipher that can encrypt its own key gives public-key encryption

The scheme of the companion paper (note 000023) has two requirements (`Scheme`). The first is that no efficient test recognizes the
truth tables of shallow functions, and any subexponentially secure shallow cipher meets it. The second is that a certain
puzzle, the *hint problem*, is hard. This is a form of circular security. To meet it we need a supply of *labels*, which
are blocks K ⊕ bk for bits b that we know, and we have two sources for them.

* `CounterMode`: encryptions of the key and of zero are labels.
* `MixedCipher`: the carry of an addition lets us make labels from known plaintexts. This gives Theorem 1.3
  (`kdm_from_key_recovery`), which needs neither low depth nor the companion paper.

In the proofs, `IsProj f` says that f only copies bits and constants, so that it needs no gates, and `Close ε μ ν`
bounds a statistical distance. The tactics `monomial_bound` and `growth` do the routine estimates of sizes. No attempt
is made to keep the exponents small. -/

namespace OwnKey

/-! ## With a circular assumption -/

/-- **Theorem 1.1.** -/
theorem encryption_from_counter_mode : Statements.EncryptionFromCounterMode := by
  intro N m E c s pos size shallow secure
  -- A natural property would tell encryptions of zeros from encryptions of a uniform message.
  have first : ¬NaturalPropertiesExist := no_natural_properties_of_counter_mode pos shallow secure
  -- A solver for the hint problem would find the key.
  have second : HintProblemIsHard := hint_problem_is_hard_of_counter_mode pos size secure
  exact encryption_from_hint_problem first second

/-- **Corollary 8.3.** Use H(x ⊕ k) as the cipher. -/
theorem encryption_from_hash_function : Statements.EncryptionFromHashFunction := by
  intro N H c s pos shallow robust
  obtain ⟨size, shallow, secure⟩ := hashCipher_qualifies pos shallow robust
  exact encryption_from_counter_mode N (fun _ => 1) (fun n => hashCipher (H n)) _ _ (by positivity) size shallow secure

/-! ## Without one -/

/-- **Corollary 9.5.** -/
theorem encryption_from_key_recovery : Statements.EncryptionFromKeyRecovery := by
  intro function N P c γ one_lt size hard β β_lt
  obtain ⟨γ', above, below⟩ := exists_between (max_lt one_lt β_lt)
  obtain ⟨one_lt', β_lt'⟩ := max_lt_iff.1 above
  -- The shallow function meets the first requirement.
  have first : ¬NaturalPropertiesExist := function.no_natural_properties
  -- Theorem 1.3 gives a scheme that can encrypt the bits of its key, and this meets the second.
  obtain ⟨d, δ, δ_pos, scheme⟩ := kdm_from_key_recovery N P c _ (superpolynomial_quasiPolynomial one_lt) size hard
  exact encryption_from_kdm first one_lt' (kdm_at_every_size (one_pos.trans one_lt') below δ_pos scheme) β β_lt'

/-- **Theorem 1.2.** A pseudorandom mixed cipher meets both hypotheses of Corollary 9.5, for every γ. -/
theorem encryption_from_mixed_cipher : Statements.EncryptionFromMixedCipher := by
  intro N P c s pos size shallow secure β
  obtain ⟨γ, above⟩ := exists_gt (max 1 β)
  obtain ⟨one_lt, β_lt⟩ := max_lt_iff.1 above
  -- Related keys lower the advantage from 1/3 to a subexponentially small one.
  obtain ⟨s', pos', random⟩ := ciphertexts_look_random pos secure
  -- The one bit without a carry is a shallow pseudorandom function.
  have function : ShallowPseudorandomFunctionExists := low_bit_is_pseudorandom pos' random shallow
  -- The key is hard to find, since a candidate for it can be tested.
  have hard := key_recovery_is_hard pos' random (size.mono fun _ => And.left) one_lt
  exact encryption_from_key_recovery function N P c γ one_lt size hard β β_lt

/-! ## The conclusion, in the usual words -/

theorem public_key_encryption_in_the_usual_sense : Statements.PublicKeyEncryptionInTheUsualSense :=
  fun _ one_lt scheme => ⟨(scheme.polynomially one_lt).encryptionExists, scheme.polynomially one_lt⟩

/-- So the conclusion cannot be had for free: it gives one-way functions. -/
theorem PKE.oneWayFunctionExists {β : ℝ} (scheme : PKE β) (one_lt : 1 < β) :
    Cryptography.OneWayFunctionExists Cryptography.Polynomially :=
  (scheme.polynomially one_lt).encryptionExists.oneWayFunctionExists

end OwnKey
