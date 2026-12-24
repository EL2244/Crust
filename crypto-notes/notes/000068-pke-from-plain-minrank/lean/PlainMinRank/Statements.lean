import PlainMinRank.Definitions

/-!
# The theorems of the introduction

Each reduction is stated for classical and quantum circuits and for all three levels of hardness, with the same kind and level in
the hypothesis and in the conclusion. So these statements include Corollary 18.1(b) and Remark 13.10. Only the search problem and
the textbook notion of encryption are for classical circuits alone.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

/-- **Theorem 1.2.** If MinRank is hard at one point with few matrices, then it is hard at every point of Ω. -/
def OnePointGivesRegion : Prop :=
  ∀ 𝒞 level x y, FewMatrices x y → Hard 𝒞 level (minRankAt x y) → RegionIsHard 𝒞 level

/-- **Theorem 1.3.** If MinRank is hard throughout Ω, then so is support learning, with almost `Kr / n` noisy codewords. -/
def RegionGivesSupportLearning : Prop :=
  ∀ 𝒞 level, RegionIsHard 𝒞 level →
    ∀ x y z, InRegion x y → 0 ≤ z → z < x + y - 1 → Hard 𝒞 level (supportLearningAt x y z)

/-- The same with the scheme's own numbers of public matrices and noisy codewords, at every rank `n ^ y`. -/
def RegionGivesHardKeys : Prop :=
  ∀ 𝒞 level, RegionIsHard 𝒞 level → ∀ y, 0 < y → y < 1 →
    Hard 𝒞 level fun n => supportLearning n n ((n ^ 2 - 8 * power n y ^ 2) / 2) (power n y) (8 * power n y ^ 2)

/-- **Theorem 2.2, correctness.** Decryption errs with probability at most `2 ^ (2 - 49r⁴)`. -/
def SchemeIsCorrect : Prop :=
  ∀ n r : ℕ, (scheme n r).Correct (4 / 2 ^ (49 * r ^ 4))

/-- **Theorem 2.2, security.** If MinRank is hard throughout Ω, then the scheme is secure at every rank `n ^ y`. -/
def RegionGivesSecureScheme : Prop :=
  ∀ 𝒞 level, RegionIsHard 𝒞 level →
    ∀ y, 0 < y → y < 1 → level.holds fun n => 𝒞.Secure (scheme n (power n y))

/-- For a rational exponent, the three algorithms of the scheme are Turing machines that run in polynomial time. -/
def SchemeIsEfficient : Prop :=
  ∀ y : ℚ, 0 < y → y < 1 → Encryption.IsEfficient fun n => scheme n (power n y)

/-- So the region gives public-key encryption, in the textbook sense. -/
def RegionGivesEncryption : Prop :=
  ∀ level, RegionIsHard .classical level → EncryptionExists level.holds

/-- **Theorem 14.1.** The region is a single assumption: each point of high rank that lies just above the line is hard
if and only if all of Ω is. -/
def RegionIsOneAssumption : Prop :=
  ∀ 𝒞 level (y ε : ℝ), 4 / 5 ≤ y → y < 1 → 0 < ε → ε ≤ 1 / 2 ^ 1330 →
    (Hard 𝒞 level (minRankAt ((2 + ε) * (1 - y)) y) ↔ RegionIsHard 𝒞 level)

/-- **From search to decision** (Section 1.1). Against classical circuits, it is enough that the secret is hard to find. -/
def SearchSuffices : Prop :=
  ∀ level x y, SecretIsHardToFind level x y → Hard .classical level (minRankAt x y)

/-! ## The same, from end to end -/

/-- **The title.** If MinRank is hard at one point with few matrices, then the scheme is secure at every rank. -/
def EncryptionAtAnyRank : Prop :=
  ∀ 𝒞 level x y, FewMatrices x y → Hard 𝒞 level (minRankAt x y) →
    ∀ y', 0 < y' → y' < 1 → level.holds fun n => 𝒞.Secure (scheme n (power n y'))

/-- If the secret is hard to find at one point with few matrices, then public-key encryption exists. -/
def EncryptionFromPlainMinRank : Prop :=
  ∀ level x y, FewMatrices x y → SecretIsHardToFind level x y → EncryptionExists level.holds

end PlainMinRank
