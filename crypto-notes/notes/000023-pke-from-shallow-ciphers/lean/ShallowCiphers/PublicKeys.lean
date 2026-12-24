import ShallowCiphers.Imported.Scheme
import ShallowCiphers.Statements

/-! # Part 2: from low rank to public keys

The scheme is that of the companion paper (note 000018) (`Imported.Scheme`). Its public key is an obfuscated program, and its obfuscator
adds and multiplies random tables that ignore groups of variables. For security, a short sum of products of *independent*
such tables has to look random. Hidden low rank says that *some* short sum of products does. The proof makes the factors
independent by adding masks, the cross terms then behave like the gates of a garbled circuit, and an instance of the hint
problem supplies the labels of its inputs. -/

namespace ShallowCiphers
open Complexity Cryptography Filter

/-- A test that rejects all tables of low rank would tell those that look random from uniform ones. -/
theorem no_test_for_low_rank (hidden : LowRankCanLookRandom) (c : ℕ) : NoTestForLowRank c := by
  obtain ⟨p, α, α_lt, random⟩ := hidden (c + 1)
  refine ⟨p, α, α_lt, ?_⟩
  have large : ∀ᶠ μ : ℕ in atTop, 2 ^ μ ^ c ≤ 2 ^ μ ^ (c + 1) ∧ (1 : ℝ) / 2 ^ μ ^ (c + 1) < 1 / 2 := by growth
  filter_upwards [random, large] with μ ⟨D, lowRank, random⟩ ⟨fits, tiny⟩ A size rejects
  have never : D.pr (A · = 1) = 0 := Law.pr_eq_zero_iff.2 fun f drawn => F2.ne_one_iff.2 (rejects f (lowRank f drawn))
  linarith [(abs_le.1 (random A (size.mono fits))).1]

/-- Part 2, for a hint problem whose map may also read a public parameter. -/
theorem encryption_of_generalized_hints {γ β : ℝ} (hidden : LowRankCanLookRandom) (hints : GeneralizedHintProblemIsHard γ)
    (one_lt : 1 < γ) (β_lt : β < γ) : PKE β :=
  encryption_of_no_test (no_test_for_low_rank hidden) hints one_lt β_lt

theorem encryption_from_low_rank : Statements.EncryptionFromLowRank := fun hidden _ one_lt hints _ β_lt =>
  encryption_of_generalized_hints hidden hints.generalized one_lt β_lt

end ShallowCiphers
