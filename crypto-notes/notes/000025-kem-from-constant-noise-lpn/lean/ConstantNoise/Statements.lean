import ConstantNoise.Definitions.Failure
import ConstantNoise.Definitions.Game
import ConstantNoise.Definitions.Problems

/-! # Key encapsulation from constant-noise LPN and syndrome decoding: the statements -/

noncomputable section
namespace ConstantNoise
open Parameters

/-- The assumptions for `U` keys. No program with memory below 2^144 finds an LPN secret of 4352 bits at the cost
2^245.5, or finds 29 among 1,368,000 rows of 4520 bits at the cost U · 2^182.7. The text of a program counts towards its cost,
and not towards its memory. -/
def Assumptions (U : ℕ) : Prop :=
  ¬ LPNSolvable 4352 (2 ^ (245.5 : ℝ)) (2 ^ 144) ∧ ¬ SDSolvable 1368000 4520 29 (U * 2 ^ (182.7 : ℝ)) (2 ^ 144)

/-- **Security**, for `U` keys and `N` challenges, of which `c` belong to each key. -/
def Security : Prop :=
  ∀ U c N : ℕ, N = U * c → 0 < N → U ≤ 2 ^ 7 → N ≤ 2 ^ 64 → Assumptions U →
    ∀ decaps, IsDecaps decaps → ∀ (T qD : ℕ) (A : Attacker U), A.Within T qD N →
      ∃ B₀, ∀ B ≥ B₀,
        advantage decaps A c (randomOracle B) ≤ (T + 2 ^ (26.9 : ℝ) * qD + 2 ^ 36 * N + 2 ^ 38 * U) / 2 ^ 143

/-- **The main theorem** of the introduction: one key, 2^64 ciphertexts and 2^64 decapsulation queries. -/
def MainTheorem : Prop :=
  Assumptions 1 → ∀ decaps, IsDecaps decaps → ∀ (T : ℕ) (A : Attacker 1), A.Within T (2 ^ 64) (2 ^ 64) →
    ∃ B₀, ∀ B ≥ B₀, advantage decaps A (2 ^ 64) (randomOracle B) ≤ (T + 2 ^ (100.1 : ℝ)) / 2 ^ 143

/-- **Failure probability** -/
def FailuresAreRare : Prop := uniformSets.ex worstFailure < 2 ^ (-117.7 : ℝ)

/-- The decoder achieves this with a short list. -/
def ListIsShort : Prop := ∀ ℓ z, Nat.card (decode ℓ z) ≤ 737568

/-- The same bound on failures holds for a whole exchange, in which everything is derived from the random oracles. -/
def Correctness : Prop :=
  ∀ decaps, IsDecaps decaps → ∃ B₀, ∀ B ≥ B₀, exchangeError decaps (randomOracle B) < 2 ^ (-117.7 : ℝ)

/-- **Compression**, part (a). The output is almost exactly Sim(Z + E), for a noise matrix E. -/
def CompressionAddsNoise : Prop :=
  ∀ Z, statDist (compressed Z) (noiseMatrix.bind fun E => (sim (Z + E)).map fun (ω, y) => (ω, some y)) < 2 ^ (-131.4 : ℝ)

/-- **Compression**, part (b). Every output of Sim(Y) expands to Y, and Sim of a uniform matrix is uniform. -/
def SimIsExact : Prop :=
  (∀ Y, ∀ p ∈ (sim Y).support, expand p.1 p.2 = Y) ∧ (unif Body).bind sim = unif (PublicString × Compressed)

/-- **Compression**, part (c). The output can be coupled with a noise matrix E so that it nearly always expands to Z + E. -/
def CompressionCoupling : Prop :=
  ∀ Z, ∃ π : Law ((PublicString × Option Compressed) × Body), π.IsCoupling (compressed Z) noiseMatrix ∧
    (π.pr fun ((ω, result), E) => ¬ ∃ y, result = some y ∧ expand ω y = Z + E) < 2 ^ (-131.4 : ℝ)

/-- **The faint channel.** When the recipient adds up the rows of a secret set, the sender's secrets cancel. With a noise
matrix E, each bit of the codeword then arrives correctly with probability 1/2 + (7/8)^28 / 2, which is 51.2%. -/
def FaintChannel : Prop :=
  ∀ A x S ℓ m j r, (x j).card = w →
    (noiseMatrix.pr fun E =>
      addSecretRows x (parities (withSyndromes A x) S + codeword ℓ m + E) j r = back (codeword ℓ m) j r) =
      1 / 2 + (7 / 8) ^ 28 / 2

/-- **Sizes.** A public key and a ciphertext have 18.2 MB together. -/
def Sizes : Prop := bitLength PublicKey = 8 * 10450984 ∧ bitLength Ciphertext = 8 * 7718836

end ConstantNoise
