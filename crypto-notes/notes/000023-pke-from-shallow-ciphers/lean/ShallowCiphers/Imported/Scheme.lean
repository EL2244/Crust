import ShallowCiphers.Imported.Hints
import ShallowCiphers.Imported.SumsOfProducts
import ShallowCiphers.CircularSecurity.GeneralizedHints
import BlockCiphers.SchemeSecurity
import BlockCiphers.Standard.Translation.Encryption

/-! # The scheme

The construction of the companion paper (note 000018), with its running time, is carried out for tables of low rank in
`BlockCiphers.SchemeSecurity`. Here we meet its three hypotheses. The paper takes the second, (Shallow), from the
pseudorandom formulas (Lemma 9.12). We take it from the tables of low rank, so that depth is not mentioned. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter
open BlockCiphers.SchemeSecurity (shallow_weak_function general_construction)

/-- No test of size 2^(μ^c) rejects all tables of low rank and accepts half of all tables. -/
def NoTestForLowRank (c : ℕ) : Prop := ∃ p : ℕ, ∃ α < (1 : ℝ), ∀ᶠ μ : ℕ in atTop, ∀ A : Table μ → F2,
  HasCirc A (2 ^ μ ^ c) → (∀ f, IsSumOfProducts (μ.log2 ^ p) ⌊(μ : ℝ) ^ α⌋₊ f → A f = 0) →
    (unif (Table μ)).pr (A · = 1) < 1 / 2

variable {c : ℕ} {β γ : ℝ}

private theorem noPropertyAgainstSums (noTest : NoTestForLowRank c) : ThreeXors.NoPropertyAgainstSums c 1 := by
  obtain ⟨p, α, α_lt, noTest⟩ := noTest
  obtain ⟨k, α_le⟩ : ∃ k : ℕ, α ≤ (k : ℝ) / (k + 1 : ℕ) := by
    simpa using ((tendsto_natCast_div_add_atTop (1 : ℝ)).eventually_const_le α_lt).exists
  refine ⟨p, k, eventually_atTop.1 ?_⟩
  filter_upwards [noTest, eventually_ge_atTop 1] with μ noTest pos
  have few := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) α_le)
  refine ⟨_, (le_floor_rpow_iff k.succ_pos).1 few, fun size small test => ?_⟩
  obtain ⟨A, circuit, dense, rejects⟩ := natural_iff.1 test
  exact dense.not_gt <| noTest A (circuit.mono (Nat.pow_le_pow_right two_pos (by simpa using small)))
    fun f low => rejects f (isSumOfProducts_iff.1 low)

private theorem hardAt (hints : GeneralizedHintProblemIsHard γ) : Pke.WeakPrfs.HardAt γ :=
  hints.imp fun _ hard => hard.mono fun _ ⟨r, v, ψ, q, two, short, few, size, hard⟩ =>
    ⟨r, v, ψ, q, two, short, few, BlockCiphers.Standard.hasCirc_iff.2 size, mt HintSolved.of_uniform_coins hard⟩

/-- If no test detects low rank and the hint problem is hard at the exponent γ, then PKE(β) holds for all β < γ. -/
theorem encryption_of_no_test (noTest : ∀ c, NoTestForLowRank c) (hints : GeneralizedHintProblemIsHard γ) (one_lt : 1 < γ)
    (β_lt : β < γ) : PKE β := by
  obtain ⟨c, γ_lt⟩ := exists_nat_gt γ
  -- (Pads) Minimax gives a whole array of tables of low rank that looks random in size 2^(n^γ).
  obtain ⟨w, ⟨α, α_lt, few⟩, tables⟩ := Pke.WeakPrfs.tableAt'_of_noNatural (a := c) (b := 1) one_pos one_lt
    (by rwa [Nat.cast_one, div_one]) (noPropertyAgainstSums (noTest c))
  -- (Shallow) The same tables give a weak pseudorandom function of small multiplicative depth.
  obtain ⟨w', α', depth, α'_lt, few', w_le, weakFunction⟩ := shallow_weak_function tables few α_lt one_lt
  -- (Hint) is our hypothesis.
  refine BlockCiphers.Standard.pke_of_fractions (fun a b pos lt => ThreeXors.Bridge.encryption pos ?_) (by linarith) β_lt
  exact general_construction (tables.mono w_le) weakFunction (hardAt hints) few' α'_lt one_lt lt one_lt lt

/-- For β > 1 the size 2^((log t)^β) is above every polynomial. -/
theorem PKE.publicKeyEncryptionExists (h : PKE β) (one_lt : 1 < β) : PublicKeyEncryptionExists :=
  BlockCiphers.Standard.PKE.polynomially h one_lt

end ShallowCiphers
