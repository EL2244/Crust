import BlockCiphers.LargeSBoxes.CircularSecurity.AllLengths
import BlockCiphers.LargeSBoxes.CircularSecurity.Generator
import BlockCiphers.LargeSBoxes.CircularSecurity.HintInstance
import BlockCiphers.LargeSBoxes.CircularSecurity.OneLength
import BlockCiphers.LargeSBoxes.CircularSecurity.Stretch
import BlockCiphers.LargeSBoxes.Encryption.Machines
import BlockCiphers.LargeSBoxes.Encryption.Parameters
import BlockCiphers.LargeSBoxes.Equations.AllLengths
import BlockCiphers.LargeSBoxes.Equations.Assumption
import BlockCiphers.LargeSBoxes.Equations.CircuitSizes
import BlockCiphers.LargeSBoxes.Equations.RunBackwards
import BlockCiphers.LargeSBoxes.PseudorandomTable.Construction
import BlockCiphers.LargeSBoxes.PseudorandomTable.ForTheScheme
import BlockCiphers.LargeSBoxes.PseudorandomTable.XorLemma
import BlockCiphers.LargeSBoxes.SumOfProducts.CutChain
import BlockCiphers.LargeSBoxes.Unpredictability.AllLengths
import BlockCiphers.LargeSBoxes.Unpredictability.HardKeys
import BlockCiphers.LargeSBoxes.Unpredictability.SomeBit
import BlockCiphers.LargeSBoxes.Unpredictability.Sorting
import BlockCiphers.Statements.LargeSBoxes

/-! # Large secret S-boxes: CBC-MAC

Both requirements of the scheme can be read off from CBC-MAC over a secret table of N = 2^w words. A message and its tag
give an equation that consists of one lookup in the table, plus a shorter chain.

* Cut into about √r segments, the shorter chain is a short sum of products. It must be somewhat hard to predict, since
  otherwise the equations would reveal the table entry by entry. So an XOR of such chains is pseudorandom.
* The single lookup lets the reduction turn unused equations into an instance of the hint problem whose hidden bits
  determine the table.

The notions below are defined in `BlockCiphers.LargeSBoxes.Notions`. `V w` is the type of words of w bits, and
`HasCirc f s` says that f has size s. `AnyPredicate.Lock n J T s`, from the companion project (note 000018), says that some
distribution of instances of the hint problem is hard: it has n hidden bits, strings indexed by J and a map of size T,
and circuits of size s find all hidden bits with probability at most 3/4.

A bound 2^(cτ + c) stands for a polynomial in the quantities that are at most 2^τ. `polynomialSize c` allows the sizes
up to N^c, and `subexponentialSize s` those up to 2^(N^(1/s)). -/

set_option synthInstance.maxSize 4096
namespace BlockCiphers.LargeSBoxes
open Pke Goldreich Classical
open ThreeXors (polynomialSize subexponentialSize HintHardPolynomially HintHardSubexponentially)
open ThreeXors (EncryptionExists ObfuscatorExists ObfuscatorWithSetupExists)

/-! ## From tags to equations -/

/-- Run the chain backwards. For T = S⁻¹, a message of R + 1 words with the tag y satisfies

    last word = T(y) + (the tag of the first R words under T⁻¹),

where y and the first R words are uniform. So if it is hard to fit a permutation to M tags, then it is hard to list N³
candidates for T from M such equations. The paper isolates the first lookup of the chain; this is its mirror image. -/
theorem run_backwards : ∃ c, ∀ w R M size τ, w ≤ τ → R ≤ 2 ^ τ → M ≤ 2 ^ τ →
    HardToFit w (R + 1) M (size + 2 ^ (c * τ + c)) → HardToList (equations (backwardChain w R) M) (3 * w) size :=
  backwardStep circuitSizeStep

/-- Cut a chain of at most K² words into K segments, and sum over the values that it may have at the cuts. Each bit of
the tag becomes a sum of N^K products of K lookups in tables of N^K entries. -/
theorem cut_the_chain : ∀ w R K (j : Fin w), 0 < K → R ≤ K * K →
    IsSumOfProducts (fun (S : SBox w) (x : Fin R → V w) => cbcChain S x j) K (K * w) 0 :=
  cutChainStep

/-- Together: N^ρ equations T(e) + Q(T, a), where the bits of Q are such sums of products, are hard to solve. The rest
of the proof uses nothing else about CBC-MAC. -/
theorem equations_are_hard : ∃ c, ∀ R K ρ, 0 < K → R ≤ K * K → 0 < ρ →
    ((∀ j, KeyRecoveryIsHard (R + 1) ρ (polynomialSize j)) → ∀ j, HardEquations K K ρ c (polynomialSize j)) ∧
    ∀ s, 0 < s → KeyRecoveryIsHard (R + 1) ρ (subexponentialSize s) → HardEquations K K ρ c (subexponentialSize (2 * s)) :=
  hardEquations_allLengths assumptionStep circuitSizeStep run_backwards cut_the_chain

/-! ## The first requirement: a pseudorandom sum of products -/

/-- If all bits of Q could be predicted with small error, then subtracting the predictions from the equations would
reveal the table. So some bit j of Q cannot be predicted from M examples with error below 1/l, for l ≥ 8Nw. -/
theorem some_bit_is_hard_to_predict : ∃ c, ∀ (w : ℕ) (Ω A : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A]
    [Nonempty A] (key : Ω → SBox w) (Q : SBox w × A → V w) (G M l size τ : ℕ),
    0 < w → w ≤ τ → M ≤ 2 ^ τ → M + 1 ≤ G → 8 * (2 ^ w * w) ≤ l → KeyIsHidden key Q G ((size + 1) * 2 ^ (c * τ + c)) →
    ∃ j, HardToPredict (fun ω a => Q (key ω, a) j) M l size :=
  unpredictableBitStep

/-- So some short sum of products is somewhat hard to predict from a number of examples that is the ρ'-th power of its
length. The proof first passes to a hard distribution of keys and sorts the equations by the word e. -/
theorem sums_are_hard_to_predict {K ρ ρ' c : ℕ} (K_pos : 0 < K) (enough : 4 * K * ρ' + 3 ≤ ρ) :
    ((∀ j, HardEquations K K ρ c (polynomialSize j)) → ∀ j, UnpredictableSums K ρ' c (polynomialSize j)) ∧
    ∀ s, 0 < s → HardEquations K K ρ c (subexponentialSize s) →
      UnpredictableSums K ρ' c (subexponentialSize (2 * K * (2 * s))) :=
  unpredictableSums_allLengths (unpredictableSumStep hardKeysStep sortEquationsStep some_bit_is_hard_to_predict)
    K_pos enough

/-- By the XOR lemma, an XOR of such bits under independent keys is pseudorandom at 2^n ≤ M random points. It is still a
short sum of products, with 2^(3z) terms in place of 2^z. -/
theorem xor_is_pseudorandom : ∃ c, ∀ K z n M γ E L L', 0 < K → K ≤ 2 ^ z → z ≤ n → 2 ^ n ≤ M → E + 2 * n + 3 ≤ 2 ^ z →
    L + c * (E + n + 1) ≤ L' → UnpredictableSumAt K z M (2 ^ L') (2 ^ γ) →
    PseudorandomSum n z K (3 * z) (2 ^ L) (γ + c * (n + 1)) (1 / 2 ^ E) :=
  pseudorandomSumStep xorLemmaStep

/-! ## The second requirement: circular security -/

/-- The hidden bits are the Nw bits of the differences T(e) + T(0). For each of them the reduction draws two uniform
strings, indexed by J. At each position it takes an unused equation, which looks up e if the strings differ there and 0
otherwise. It publishes a, and one bit of the value plus the bit of the first string. The string that the hidden bit
selects is then a known function of the table and the public data, and the other one is independent of them. So a
circuit that finds the hidden bits from this instance would find the table. -/
theorem equations_give_hint_instance : ∃ c, ∀ (w : ℕ) (Ω A J : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A]
    [Nonempty A] [Fintype J] (key : Ω → SBox w) (Q : SBox w × A → V w) (G size τ : ℕ),
    w ≤ τ → len A ≤ 2 ^ τ → HasCirc Q (2 ^ τ) → Fintype.card J ≤ 2 ^ τ → 2 * (2 ^ w * w * Fintype.card J) ≤ G →
    KeyIsHidden key Q G ((size + 1) * 2 ^ (c * τ + c)) → AnyPredicate.Lock (2 ^ w * w) J (2 ^ (c * τ + c)) size :=
  hintInstanceStep

/-- So the hint problem is hard. The XOR lemma makes one hidden bit hard to predict, and a generator that is built from
the unpredictable bit above lengthens the strings. -/
theorem hint_problem_is_hard (c : ℕ) : ∃ ρ₀, ∀ K t ρ, ρ₀ ≤ ρ →
    ((∀ j, HardEquations K t ρ c (polynomialSize j)) → HintHardPolynomially) ∧
    ∀ s, 0 < s → HardEquations K t ρ c (subexponentialSize s) → ∃ s', 0 < s' ∧ HintHardSubexponentially s' :=
  hardHints_allLengths (hardHintsStep hardKeysStep sortEquationsStep some_bit_is_hard_to_predict
    equations_give_hint_instance (keyedGeneratorStep xorLemmaStep) longStringsStep) c

/-! ## The theorem -/

/-- The scheme of the companion paper. Here the sum of products is given directly, so no formula of small depth is
involved, and polynomial hardness is enough for encryption. -/
theorem scheme_from_sums_and_hints : ∀ d, 0 < d → ∃ C, ∀ K ρ c, 0 < K → C * K ≤ ρ ^ d →
    ((∀ j, UnpredictableSums K ρ c (polynomialSize j)) → HintHardPolynomially → EncryptionExists fun j t => t ^ j) ∧
    ∀ s s', 0 < s → 0 < s' → UnpredictableSums K ρ c (subexponentialSize s) → HintHardSubexponentially s' →
      ObfuscatorWithSetupExists ∧ ObfuscatorExists ∧ EncryptionExists fun _ t => 2 ^ t :=
  schemeByMachines xor_is_pseudorandom exactCellsStep lookupFormStep

theorem cbc_mac_gives_encryption : Statements.CbcMacGivesEncryption := by
  intro d d_pos
  obtain ⟨c, toEquations⟩ := equations_are_hard
  obtain ⟨ρ₀, toHints⟩ := hint_problem_is_hard c
  obtain ⟨C, toScheme⟩ := scheme_from_sums_and_hints (2 * d) (by omega)
  -- Take K ≈ √r segments. Since ρ ≥ r^(1/2 + ε), the exponent ρ' ≈ ρ/K of the number of examples grows with r.
  obtain ⟨r₀, parameters⟩ := choose_parameters C ρ₀ d_pos
  refine ⟨r₀, fun r r_large ρ ρ_large => ?_⟩
  obtain ⟨R, K, ρ', rfl, K_pos, segments, ρ_pos, forHints, forSums, forScheme⟩ := parameters r r_large ρ ρ_large
  -- Each of the four implications has a polynomial and a subexponential half.
  have eqs := toEquations R K ρ K_pos segments ρ_pos
  have sums := sums_are_hard_to_predict (c := c) K_pos forSums
  have hints := toHints K K ρ forHints
  have scheme := toScheme K ρ' c K_pos forScheme
  constructor
  · intro hard
    exact scheme.1 (sums.1 (eqs.1 hard)) (hints.1 (eqs.1 hard))
  · intro s s_pos hard
    have hardEqs := eqs.2 s s_pos hard
    obtain ⟨s', s'_pos, hardHints⟩ := hints.2 _ (by omega) hardEqs
    exact scheme.2 _ s' (by positivity) s'_pos (sums.2 (2 * s) (by omega) hardEqs) hardHints

end BlockCiphers.LargeSBoxes
