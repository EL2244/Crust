import BlockCiphers.LargeSBoxes
import BlockCiphers.SecretSBoxes.Constructions.AesLike
import BlockCiphers.SecretSBoxes.Constructions.FourBranch.Reconstruction
import BlockCiphers.SecretSBoxes.Constructions.FourBranch.SampleSystem
import BlockCiphers.SecretSBoxes.Constructions.Pmac
import BlockCiphers.SecretSBoxes.Constructions.Relations
import BlockCiphers.SecretSBoxes.KeyFromCodebook.AesLike
import BlockCiphers.SecretSBoxes.KeyFromCodebook.AllLengths
import BlockCiphers.SecretSBoxes.KeyFromCodebook.Feistel
import BlockCiphers.SecretSBoxes.KeyFromCodebook.KernelVector
import BlockCiphers.SecretSBoxes.KeyFromCodebook.LowDegree
import BlockCiphers.SecretSBoxes.KeyFromCodebook.OneLayer
import BlockCiphers.SecretSBoxes.SampleSystems.Generator
import BlockCiphers.SecretSBoxes.SampleSystems.HardKeys
import BlockCiphers.SecretSBoxes.SampleSystems.HintInstance
import BlockCiphers.SecretSBoxes.SampleSystems.OneLength
import BlockCiphers.SecretSBoxes.SampleSystems.SumOfProducts
import BlockCiphers.SecretSBoxes.SampleSystems.UnpredictableBit
import BlockCiphers.SecretSBoxes.Tools.LinearLayers
import BlockCiphers.SecretSBoxes.TwoSums.Periods
import BlockCiphers.SecretSBoxes.TwoSums.Reconstruction
import BlockCiphers.SecretSBoxes.TwoSums.SampleSystem
import BlockCiphers.Statements.SecretSBoxes

/-! # Three layers of secret S-boxes, Feistel networks and truncated PMAC

The plan is that of CBC-MAC. In each of the four constructions, a plaintext with its ciphertext shows the value of a
secret function ψ at a uniform point, and ψ depends on the point only through sums of table lookups. Such a family of
examples is a *sample system*. One pair may show several such values, which are indexed by their *type*.

* A function of a sum of lookups is a short sum of products.
* The *hidden bits* say, for two pairs of words, whether writing one or the other at two fixed positions of the point
  always gives the same value. With a few more samples they determine ψ, so they are hard to find. Hence some bit of ψ
  is somewhat hard to predict, and the samples give a hard instance of the hint problem.

Most notions below are defined in `SecretSBoxes/Notions.lean` and `SecretSBoxes/KeyFromCodebook/Notions.lean`. A bound
2^(cτ + c) stands for a polynomial in the quantities that are at most 2^τ. -/

set_option synthInstance.maxSize 4096
namespace BlockCiphers.SecretSBoxes
open Pke Classical
open LargeSBoxes (HardToPredict IsSumOfProducts UnpredictableSumAt)

/-! ## Sample systems -/

/-- Add up to 2^κ lookups that return |B| bits each, apply any function, and take the XOR of up to 2^h such values. The
result is a sum of 2^(h + |B|(κ + 1) + w) products with one lookup for each word. -/
theorem sum_of_products_representation : ∀ (Keys I B H : Type) [Fintype I] [Nonempty I] [Fintype B] [Fintype H]
    (w κ h : ℕ) (outer : Keys → H → (B → F2) → F2) (table : Keys → H → I → V w → B → F2),
    Fintype.card I ≤ 2 ^ κ → Fintype.card H ≤ 2 ^ h →
    IsSumOfProducts (fun k (p : I → V w) => ∑ η, outer k η (∑ i, table k η i (p i))) (Fintype.card I)
      (h + Fintype.card B * (κ + 1) + w) 0 :=
  sumOfProductsStep

/-- If ψ could be predicted with small error, then comparing the predictions for two pairs of words would reveal the
hidden bits. So for some type j, some bit b of ψ cannot be predicted from M examples with error below 1/l. -/
theorem some_bit_is_hard_to_predict : ∃ c, ∀ (Keys Coins Sample Types I Ω : Type) [Fintype Keys] [Finite Coins]
    [Nonempty Coins] [Bits Sample] [Fintype Types] [Fintype I] [Finite Ω] [Nonempty Ω] (w w' : ℕ)
    (F : SampleSystem Keys Coins Sample Types I w w') (key : Ω → Keys) (K z M l size τ : ℕ),
    F.Valid K z → z ≤ τ → M ≤ 2 ^ τ → 2 ^ (c * z + c) ≤ l → F.BitsAreHidden key M ((size + 1) * 2 ^ (c * τ + c)) →
    ∃ j b, HardToPredict (fun ω p => F.ψ (key ω) j p b) M l size :=
  unpredictableBitStep hittingStep

/-- The first requirement. A hard sample system gives a short sum of products that is somewhat hard to predict. The
minimax theorem first supplies one hard distribution of keys. -/
theorem sums_are_hard_to_predict : ∃ c, 0 < c ∧ ∀ K z z' μ μ' L L', 0 < z → c * z ≤ z' → μ + c * z ≤ μ' →
    L + c * μ' ≤ L' → HardSampleSystemAt K z (2 ^ μ') (2 ^ L') → UnpredictableSumAt K z' (2 ^ μ) (2 ^ L) (2 ^ z) :=
  unpredictableSumStep hardKeysStep some_bit_is_hard_to_predict

/-- Samples that are sorted by the words at the two positions give a hard instance of the hint problem, with strings
indexed by H. Its n hidden bits are those of the sample system. -/
theorem samples_give_hint_instance : ∃ c, ∀ (Keys Coins Sample Types I Ω H : Type) [Fintype Keys] [Finite Coins]
    [Nonempty Coins] [Bits Sample] [Finite Sample] [Fintype Types] [Fintype I] [Finite Ω] [Nonempty Ω] [Fintype H]
    (w w' : ℕ) (F : SampleSystem Keys Coins Sample Types I w w') (key : Ω → Keys) (K z size τ : ℕ),
    F.Valid K z → z ≤ τ → Fintype.card H ≤ 2 ^ τ →
    (∀ m ≤ 2 ^ z, F.BitsAreHiddenWhenSorted key (2 ^ (c * τ + c)) m (size + 2 ^ (c * τ + c))) →
    ∃ n ≤ 2 ^ (5 * z), AnyPredicate.Lock n H (2 ^ (c * τ + c)) size :=
  hintInstanceStep

/-- The second requirement. A hard sample system makes the hint problem with strings of 2^y bits hard. As for CBC-MAC, a
generator that is built from the unpredictable bit lengthens the strings. -/
theorem hint_problem_is_hard : ∃ c, 0 < c ∧ ∀ K z y κ μ, 0 < z → K ≤ 2 ^ z → c * z ≤ y → y + 1 ≤ μ →
    c * (κ + μ) ≤ 2 ^ z → HardSampleSystemAt K z (2 ^ μ) (2 ^ (c * (κ + μ))) →
    ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ) :=
  hardHintsStep hardKeysStep sortSamplesStep some_bit_is_hard_to_predict samples_give_hint_instance
    (keyedGeneratorStep LargeSBoxes.xorLemmaStep) LargeSBoxes.longStringsStep

/-- Sample systems with products of K lookups and sizes N^t give encryption if they are hard for N^ρ samples, where
ρ ≥ t (C K)^(1/d). -/
theorem sample_systems_give_encryption (d : ℕ) (d_pos : 0 < d) :
    ∃ C, ∀ K t ρ, 0 < K → 0 < t → C * K * t ^ d ≤ ρ ^ d → GivesEncryption (HardSampleSystems K t ρ) :=
  sampleSystems_allLengths sums_are_hard_to_predict hint_problem_is_hard LargeSBoxes.scheme_from_sums_and_hints d d_pos

/-! ## The four constructions -/

/-- Functions of two sums. Let each sample show the value of a secret function of two sums of lookups, with at least
three permutations in each sum. If this function is hard to compute from M samples, then there is a hard sample
system. -/
theorem functions_of_two_sums : ∃ c, ∀ (Keys Coins Sample Λ : Type) [Fintype Keys] [Finite Coins]
    [Nonempty Coins] [Bits Sample] [Finite Sample] [Fintype Λ] (n n' w w' : ℕ)
    (D : TwoSums Keys Coins Sample Λ n n' w w') (κ τ z M size : ℕ),
    D.Valid τ → 0 < w → n + n' + 6 ≤ 2 ^ κ → (κ + 1) * w ≤ τ → c * τ ≤ z → 2 ^ z ≤ M →
    HardToCompute D.txt D.ψ M (size + 2 ^ z) (17 / 32) → HardSampleSystemAt (n + n' + 6) z M size :=
  twoSumsStep sum_of_products_representation periodsStep (reconstructionStep hittingStep selectionStep)

/-- The AES-like cipher gives a function of two sums, with 2K - 1 lookups in all. -/
theorem aes_like_gives_sample_systems :
    GivesSampleSystems (fun K w => CodebookHardAt (IsAesLike K w)) fun K => 2 * K - 1 :=
  aesLikeStep linearLayerStep selectionStep functions_of_two_sums

/-- So does the Feistel network, with 2K lookups. -/
theorem feistel_gives_sample_systems : GivesSampleSystems (fun K w => CodebookHardAt (IsFeistel K w)) fun K => 2 * K :=
  feistelStep linearLayerStep hittingStep selectionStep linearSystemStep relationStep functions_of_two_sums

/-- So does the authentication code, with K + 6 lookups. -/
theorem pmac_gives_sample_systems : GivesSampleSystems (fun K w => CodebookHardAt (IsPmac K w)) fun K => K + 6 :=
  pmacStep functions_of_two_sums

/-- The network with four branches gives a sample system directly, with 4K lookups. Its hidden bits describe the first
and the last round, and with a few more samples linear algebra gives an equivalent key. -/
theorem four_branches_give_sample_systems : GivesSampleSystems FourBranchKeyHardAt fun K => 4 * K :=
  fourBranchStep linearLayerStep sum_of_products_representation
    (fourBranchKeyStep linearLayerStep hittingStep selectionStep linearSystemStep)

/-- The sizes of these sample systems are N^O(log K), so for large K any N^ρ pairs with ρ ≥ K^(1/d) are enough. -/
theorem few_pairs_suffice {hard : ℕ → ℕ → ℕ → ℕ → Prop} {lookups : ℕ → ℕ} (gives : GivesSampleSystems hard lookups)
    (few : ∀ K, 6 ≤ K → 0 < lookups K ∧ lookups K ≤ 4 * K) (d : ℕ) (d_pos : 0 < d) :
    ∃ K₀, ∀ K ≥ K₀, ∀ ρ, K ≤ ρ ^ d → GivesEncryption (AtAllLengths (hard K) ρ) :=
  construction_allLengths sample_systems_give_encryption gives few d d_pos

/-! ## From the codebook to a key -/

/-- Let S-boxes be followed by a known linear layer M, and let `rel M S` say which pairs of inputs
give equal words at each output. From these bits a circuit computes S-boxes that give the same outputs, up to a
permutation β of each output word. Here `bx` applies the S-boxes and `mx` the linear layer. -/
theorem recovering_an_sbox_layer : ∃ c, ∀ (K w : ℕ) (M : LinearLayer K w), 2 ≤ K → 0 < w → EntrywiseInvertible M →
    ∃ B : (Fin K × Rw K w × Rw K w → F2) → Fin K → LargeSBoxes.SBox w, HasCirc B (2 ^ (c * (K * w))) ∧
      ∀ S : Fin K → LargeSBoxes.SBox w, (∀ i, Function.Injective (S i)) → (∀ i, Function.Injective (B (rel M S) i)) ∧
        ∃ β : Fin K → LargeSBoxes.SBox w, (∀ l, Function.Injective (β l)) ∧
          ∀ x l, mx M (bx (B (rel M S)) x) l = β l (mx M (bx S x) l) :=
  oneLayerStep linearLayerStep lowDegreeStep (kernelVectorStep hittingStep selectionStep linearSystemStep lowDegreeStep)

/-- For known linear layers, a circuit of size N^O(K²) maps the codebook of the AES-like cipher to an equivalent key. -/
theorem aes_like_key_from_codebook : ∃ c, ∀ (K w : ℕ) (M : Fin 2 → Fin K → LinearLayer K w), 2 ≤ K → 0 < w →
    (∀ r j, EntrywiseInvertibleBothWays (M r j)) →
    KeyFromCodebook (r := 3) (s := K) (a := K) (fun S => aesLike S M) (2 ^ (c * (K * K * w))) :=
  aesLikeKeyStep linearLayerStep selectionStep recovering_an_sbox_layer

/-- The same for the Feistel network. -/
theorem feistel_key_from_codebook : ∃ c, ∀ (K w : ℕ) (M : Fin 3 → LinearLayer K w), 2 ≤ K → 0 < w →
    (∀ r, EntrywiseInvertible (M r)) →
    KeyFromCodebook (r := 3) (s := 2) (a := 2) (fun S => feistel (fun r => S r 0) (fun r => S r 1) M)
      (2 ^ (c * (K * K * w))) :=
  feistelKeyStep linearLayerStep selectionStep recovering_an_sbox_layer

/-! ## The theorem -/

theorem secret_sboxes_give_encryption : Statements.SecretSBoxesGiveEncryption := by
  intro d d_pos
  -- Each construction gives hard sample systems, and so encryption once K is large.
  obtain ⟨K₁, fromAesLike⟩ := few_pairs_suffice aes_like_gives_sample_systems (fun K _ => by omega) d d_pos
  obtain ⟨K₂, fromFeistel⟩ := few_pairs_suffice feistel_gives_sample_systems (fun K _ => by omega) d d_pos
  obtain ⟨K₃, fromFourBranches⟩ := few_pairs_suffice four_branches_give_sample_systems (fun K _ => by omega) d d_pos
  obtain ⟨K₄, fromPmac⟩ := few_pairs_suffice pmac_gives_sample_systems (fun K _ => by omega) d d_pos
  refine ⟨K₁ + K₂ + K₃ + K₄ + 2, fun K K_large ρ ρ_large => ?_⟩
  have fromAesLike := fromAesLike K (by omega) ρ ρ_large
  have fromFeistel := fromFeistel K (by omega) ρ ρ_large
  have fromFourBranches := fromFourBranches K (by omega) ρ ρ_large
  have fromPmac := fromPmac K (by omega) ρ ρ_large
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  -- Key recovery. For the AES-like cipher and the Feistel network with two branches, a circuit that recovered the
  -- codebook would also give a key.
  · exact aesLikeKey_allLengths aes_like_key_from_codebook (by omega) fromAesLike
  · exact GivesEncryption.of_imp fourBranchAssumption fromFourBranches
  · exact feistelKey_allLengths feistel_key_from_codebook (by omega) fromFeistel
  -- Codebook recovery.
  · exact GivesEncryption.of_imp (codebookAssumptionStep _ _ _ _ _ ρ) fromAesLike
  · exact GivesEncryption.of_imp (codebookAssumptionStep _ _ _ _ _ ρ) fromFeistel
  · exact GivesEncryption.of_imp (codebookAssumptionStep _ _ _ _ _ ρ) fromPmac

end BlockCiphers.SecretSBoxes
