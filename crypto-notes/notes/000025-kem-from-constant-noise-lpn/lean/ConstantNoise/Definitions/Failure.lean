import ConstantNoise.Definitions.Scheme

/-! # Noise, and decryption failures -/

noncomputable section
namespace ConstantNoise
open Parameters

/-- Independent bits, each of which is 1 with probability 1/16. -/
def noiseMatrix : Law Body := (bernoulliBits (Fin 64) (1 / 16)).iid (Fin (n + L))

/-- Independent uniform sets of `w` rows. -/
def uniformSets : Law SecretSets := (uniformSet n w).iid (Fin L)

/-- The matrix `A` on top of the syndromes of the sets `x`. -/
def withSyndromes (A : Fin n → Str k) (x : SecretSets) : KeyMatrix := Fin.append A fun j => syndrome (x j) A

/-- The public string and the output of Compress on `Z`, for a uniform public string and uniform coins. -/
def compressed (Z : Body) : Law (PublicString × Option Compressed) :=
  (unif PublicString).bind fun ω => (unif Coins).map fun coins => (ω, compress ω coins Z)

/-- The probability that the compression aborts or that the message is not a candidate. -/
def failureProbability (x : SecretSets) (A : Fin n → Str k) (m : Message) : ℝ :=
  (unif InnerCode).ex fun ℓ => (unif Secrets).ex fun S =>
    (compressed (parities (withSyndromes A x) S + codeword ℓ m)).pr fun (ω, result) =>
      ¬ ∃ y, result = some y ∧ m ∈ decode ℓ (addSecretRows x (expand ω y))

/-- f(x), the probability of a failure for the worst matrix and the worst message. -/
def worstFailure (x : SecretSets) : ℝ := ⨆ p : (Fin n → Str k) × Message, failureProbability x p.1 p.2

end ConstantNoise
