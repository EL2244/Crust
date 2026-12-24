import ShallowCiphers.LowRank.Counting
import ShallowCiphers.Oracle.Cipher
import ShallowCiphers.Oracle.Eavesdroppers
import ShallowCiphers.Oracle.NoEncryption
import ShallowCiphers.Oracle.Schemes
import ShallowCiphers.Statements.Oracle

/-! # The theorem fails relative to an oracle

The oracle `join R H` has a random part R and a helper H. The cipher consists of three Feistel rounds whose round
functions are read from R. The helper does the computation of the eavesdroppers. It is chosen first, so it knows nothing
about R.

Three things can go wrong at a length n: a small circuit predicts the cipher (`Cipher`), a small protocol has no
eavesdropper (`Eavesdroppers`), or the table of R has low rank. Each has probability at most 2^-n. So for some R each
happens only finitely often. -/

namespace ShallowCiphers
open Complexity Cryptography Filter
open Oracle (Rare)

/-- f has a rank 2^Λ that almost no table has. -/
def HasUnusualRank {μ : ℕ} (f : Table μ) : Prop := ∃ Λ : Fin (μ + 1),
  (unif (Table μ)).pr (IsSumOfProducts (groups μ) Λ) ≤ 1 / 2 ^ 2 ^ (μ - 1) ∧ IsSumOfProducts (groups μ) Λ f

/-- **Proposition 12.4(c).** The table of R at the length μ rarely has such a rank. -/
theorem rank_is_rarely_unusual : ∀ᶠ μ in atTop, Rare (fun R => HasUnusualRank (R.ask μ)) (1 / 2 ^ μ) := by
  have large : ∀ᶠ μ : ℕ in atTop, μ + μ ≤ 2 ^ (μ - 1) := by growth
  refine large.mono fun μ large => .of_length ((Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ 2 ^ (μ - 1))
    fun Λ => ?_).trans ?_)
  · by_cases few : (unif (Table μ)).pr (IsSumOfProducts (groups μ) Λ) ≤ 1 / 2 ^ 2 ^ (μ - 1)
    exacts [(Law.pr_mono _ fun _ h => h.2).trans few, (Law.pr_eq_zero _ fun _ h => few h.1).trans_le (by positivity)]
  · rw [Fintype.card_fin, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (mul_le_pow_add (Nat.succ_le_of_lt Nat.lt_two_pow_self) le_rfl).trans
      (Nat.pow_le_pow_right two_pos large)

/-- A single query is shallow. -/
theorem hasDepth_one_query (R H : Oracle) {μ : ℕ} (large : 4 ≤ μ) : (Oracle.join R H).HasDepth (R.ask μ) (2 * μ.log2) := by
  have two : 2 ≤ μ.log2 := (Nat.le_log2 (by omega)).2 large
  have longer : (μ + 1).log2 ≤ μ.log2 + 1 := by simpa using log2_mono (Nat.succ_le_of_lt (Nat.lt_log2_self (n := μ)))
  have wires : IsProj fun z : Str μ => (Fin.cons 0 z : Str (μ + 1)) := by fun_prop
  exact ((Oracle.HasDepth.query (d := 0) fun i => .leaf (wires ⟨i, ()⟩)).mono (by omega)).congr
    fun z => (Oracle.join_zero R H μ z).symm

/-- **Theorem 12.1.** -/
theorem fails_relative_to_an_oracle : Statements.FailsRelativeToAnOracle := by
  obtain ⟨H, protocols⟩ := protocols_are_rarely_secure
  obtain ⟨R, good⟩ := Oracle.borel_cantelli (c := 3) <|
    (((cipher_is_rarely_predicted H).and protocols).and rank_is_rarely_unusual).mono fun n rare =>
      ((rare.1.1.or rare.1.2).or rare.2).mono (fun _ h => h) (le_of_eq (by ring))
  simp only [not_or, eventually_and] at good
  obtain ⟨⟨unpredicted, insecure⟩, usualRank⟩ := good
  have broken : (Oracle.join R H).BreaksAllProtocols := Oracle.breaksAllProtocols_of insecure
  refine ⟨Oracle.join R H, ?cipher, fun β one_lt scheme => broken.no_encryption (scheme.encryptionExists one_lt),
    broken.no_encryption, broken, ?rank⟩
  case cipher =>
    exact ⟨feistelCipher R, fun _ => rfl, feistelCipher_bijective R, feistelCipher_shallow (Oracle.join_zero R H),
      fun s => hardToPredict_of_exponential (unpredicted.mono fun n no even predicted => no ⟨even, predicted⟩)⟩
  case rank =>
    intro α α_lt
    filter_upwards [usualRank, random_tables_have_high_rank α α_lt, eventually_ge_atTop 4,
      show ∀ᶠ μ : ℕ in atTop, ⌊(μ : ℝ) ^ α⌋₊ < μ + 1 by growth] with μ usual few large small
    exact ⟨R.ask μ, hasDepth_one_query R H large, fun low => usual ⟨⟨_, small⟩, few, low⟩⟩

end ShallowCiphers
