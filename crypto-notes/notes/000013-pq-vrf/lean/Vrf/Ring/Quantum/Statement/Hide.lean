import Vrf.Ring.Quantum.Statement.Simulator
/-! # Zero knowledge on the code's calls, against quantum queries (hashed trees) -/
noncomputable section
namespace Vrf.Ring
open Common Classical Fintype
/-- The price of n fresh prefixes with D values each, at the work W. -/
def prefixes (D W n : ℝ) : ℝ := √(W * (n / D)) + n ^ 2 / 2 / D
namespace Setup
variable (S : Setup) (X M : Type)
/-- The chance that no counter serves. -/
abbrev stuck : ℝ := (S.whole X M).faker.stuck
/-- The fresh salt, the salt and three digests are new in both worlds. -/
def renewing (W n : ℝ) : ℝ := 2 * (prefixes (card S.z.Sent) W n + prefixes (card S.z.Salt) W n + 3 * prefixes (card S.z.D) W n)
/-- A hidden seed is found, no counter serves, or a prefix is not new. -/
def hiding' (W n : ℝ) : ℝ := √(W / card S.Seed) + n * S.stuck X M + S.renewing W n
end Setup
/-- **Lemma 1 against quantum queries.** The attacker chooses statements and witnesses, and messages are of any type. -/
def CalledHides : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M),
  S.G.Exact → LinearIndependent (ZMod 2) S.β → S.z.binds = false →
  (Setup.told u W₀).Hides (.random (S.called ℓ X M W₀ u).ν) fun q d h n => S.hiding' X M (Core.work q d h) n
/-- The same with the page's sizes, for a fresh salt of any length. -/
def CalledHidesAt : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M), S.Sized →
  (Setup.told u W₀).Hides (.random (S.called ℓ X M W₀ u).ν) fun q d h n => let W := Core.work q d h
    √(W / 2 ^ 128) + n * S.stuck X M + 2 * prefixes (card S.z.Sent) W n + 8 * prefixes (2 ^ 256) W n
/-- With 24 bytes of fresh salt and up to 2^64 proofs the prefixes cost 2√(W/2^128) + √W/2^93 + 2^-63. With the code's 16 bytes
and n proofs they cost 3√(W n/2^128) + 2n²/2^128, which is 2^-14 at n = 2^32 and W = 2^64. -/
def PrefixFigures : Prop := ∀ W n : ℝ, 0 ≤ W → 0 ≤ n →
  (n ≤ 2 ^ 64 → 2 * prefixes (2 ^ 192) W n + 8 * prefixes (2 ^ 256) W n ≤ 2 * √(W / 2 ^ 128) + √W / 2 ^ 93 + 1 / 2 ^ 63) ∧
  2 * prefixes (2 ^ 128) W n + 8 * prefixes (2 ^ 256) W n ≤ 3 * √(W * n / 2 ^ 128) + 2 * n ^ 2 / 2 ^ 128 ∧
  (n ≤ 2 ^ 32 → W ≤ 2 ^ 64 → 2 * prefixes (2 ^ 128) W n + 8 * prefixes (2 ^ 256) W n ≤ 1 / 2 ^ 14)
end Vrf.Ring
