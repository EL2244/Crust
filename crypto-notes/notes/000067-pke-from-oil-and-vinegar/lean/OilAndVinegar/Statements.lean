import OilAndVinegar.Definitions.Assumptions
import OilAndVinegar.Definitions.Encryption
import Shared.Complexity.Bits.Basic

/-!
# The results of "Oil and Vinegar Implies Public-Key Encryption"

Each statement is about every finite field `F`, with its elements written in any fixed way: `Coded F` says how they are
written for Turing machines and `Bits F` how they are written for circuits. `Faithful F` says that different elements
have different bits.

`EncryptionExists Polynomially` is the shared library's claim that public-key encryption exists: some scheme on bit
strings, with fair coins and Turing machines that run in polynomial time, has negligible error and hides its message
from circuits of polynomial size.

The steps of the proof, with the scheme itself, are stated in `Statements/Steps`.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography

/-! ## The theorem -/

/-- **Theorem 1.1.** A circuit is given `K ≥ n ^ g` forms that vanish on a secret subspace of dimension `⌊n / r⌋`, and
is asked for such a subspace. Suppose that every circuit of polynomial size misses at least an exponentially small
fraction of the instances. It may solve all the others. Then there is a uniform, perfectly correct encryption scheme
whose public key and ciphertext together are pseudorandom. -/
def MainTheorem : Prop :=
  ∀ g : ℝ, 0 < g → g ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (type : FormType) (r : ℕ → ℝ) (K : ℕ → ℕ),
      type.AllowedOver F → InRange g c r K → SearchSometimesFails F type c r K → PseudorandomEncryptionExists F

/-- A scheme whose public key and ciphertext together are pseudorandom resists chosen-plaintext attacks. -/
def ResistsChosenPlaintexts : Prop :=
  ∀ (PK SK C : ℕ → Type) [∀ n, Bits (PK n)] [∀ n, Finite (PK n)] [∀ n, Nonempty (PK n)]
    [∀ n, Bits (C n)] [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] (E : ∀ n, Encryption (PK n) (SK n) F2 (C n)),
    (∀ b, LooksRandom fun n => (E n).view fun _ => b) → Polynomially fun n => (E n).CPA

/-- The conclusion of Theorem 1.1 gives public-key encryption in the usual sense, on bit strings and with fair coins. -/
def FairCoinsSuffice : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F],
    PseudorandomEncryptionExists F → EncryptionExists Polynomially

/-! ## Signature keys -/

/-- The polar forms of a uniform signature key have the distribution 𝒵(o; n, o). -/
def PolarFormsOfKey : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (o n : ℕ),
    ((randomPublicKey F o n).map fun P u => (P u).polar) = randomForms F (polarType F) o n o

/-- Signature keys, with `K = o` forms, are in the range of Theorem 1.1 for every `g < 1`. If their oil space is hard to
find, they meet its hypothesis, whatever `c` is. -/
def HiddenOilSpaceGivesHypothesis : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (r p g c : ℝ), 2 < r → p < 1 → g < 1 → 0 < c →
    (polarType F).AllowedOver F ∧ InRange g c (fun _ => r) (oilDimension r) ∧
      (OilSpaceIsHidden F r p → SearchSometimesFails F (polarType F) c (fun _ => r) (oilDimension r))

/-- **The headline.** If the secret subspace of a random oil-and-vinegar key is hard to find, even in the weak sense
that attackers succeed with probability at most some constant `p < 1`, then public-key encryption exists, both in the
sense of Theorem 1.1 and in the usual sense. -/
def EncryptionFromHiddenOilSpace : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (r p : ℝ), 2 < r → p < 1 →
    OilSpaceIsHidden F r p → PseudorandomEncryptionExists F ∧ EncryptionExists Polynomially

/-- Whoever knows the oil space can find preimages. So if the public map is one-way, the oil space is hard to find, in
the weak sense above with `p = 7 / 8`. -/
def OneWaynessHidesOilSpace : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (r : ℝ), 2 < r →
    PublicMapIsOneWay F r → OilSpaceIsHidden F r (7 / 8)

/-- For signature keys, the hypothesis of Theorem 1.1 follows from the one-wayness of the public map. -/
def OneWaynessGivesHypothesis : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (r c : ℝ), 2 < r → 0 < c →
    PublicMapIsOneWay F r → SearchSometimesFails F (polarType F) c (fun _ => r) (oilDimension r)

/-- **Corollary 1.2.** If the public map of a textbook key is one-way, then public-key encryption exists, both in the
sense of Theorem 1.1 and in the usual sense. -/
def EncryptionFromOneWayness : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (r : ℝ), 2 < r →
    PublicMapIsOneWay F r → PseudorandomEncryptionExists F ∧ EncryptionExists Polynomially

/-- If signatures are hard to forge, then public-key encryption exists. The hash values may have any distribution, such
as the uniform one. For images of uniform points this is Corollary 1.2. -/
def EncryptionFromUnforgeability : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (r : ℝ)
    (hash : ∀ n, PublicKey F (oilDimension r n) n → Law (Fin (oilDimension r n) → F)), 2 < r →
    SignaturesAreHardToForge F r hash → PseudorandomEncryptionExists F ∧ EncryptionExists Polynomially

/-! ## Planted totally isotropic spaces -/

/-- The problem of Liu, Qiao, Tang and Zhang is to recover a subspace of dimension `⌈n / r⌉` from `⌈n / log n⌉`
alternating forms that vanish on it. If circuits succeed with probability at most some constant `p < 1`, then public-key
encryption exists. The logarithm may have any base `b`. -/
def EncryptionFromPlantedSpace : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (r b p : ℝ), 2 < r → 1 < b → p < 1 →
    PlantedSpaceIsHidden F .alternating (fun n => ⌈n / r⌉₊) (fun n => ⌈n / Real.logb b n⌉₊) p →
      PseudorandomEncryptionExists F ∧ EncryptionExists Polynomially

end OilAndVinegar
