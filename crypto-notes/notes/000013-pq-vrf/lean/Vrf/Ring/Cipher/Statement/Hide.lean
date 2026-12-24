import Vrf.Ring.Quantum.Statement.Hide
/-! # Zero knowledge in the suite Aes, against quantum queries

Queries to the hashes and to both ciphers, in both directions, count alike. Requests are not rounds. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Fintype

namespace Setup
variable {S : Setup} {X M : Type} (a : S.Aes X M)
/-- The blocks at the hidden nodes and leaves of a proof, at most, and all blocks of a tree. -/
def Aes.hidden : ℕ := 2 * (S.cap + S.G.τ) + (a.nb + 2) * S.G.τ
def Aes.blocks : ℕ := (a.nb + 4) * card S.Leaf
variable (b : ℝ) (μ : ℕ)
/-- The load on a pair of AES-128, where the part of the salt has b values and serves μ proofs at most. -/
def Aes.load : ℝ := (2 * μ + a.hidden * μ * b / card S.Seed) / card S.Seed
/-- A hidden block of a new proof clashes with another one, or its opened nodes meet one. -/
def Aes.clash : ℝ := a.hidden * (μ + a.hidden + a.hidden * μ * b / card S.Seed) / card S.Seed + a.blocks * a.load b μ
/-- A query meets a hidden block; clashes, and no counter serves; more than μ shown blocks are equal, or more than μ proofs share
the part; a prefix is not new. -/
def Aes.hideErr (W : ℝ) (n : ℕ) : ℝ := √(W * a.load b μ) + n * (a.clash b μ + S.stuck X M) +
  (a.hidden * n).choose (μ + 1) / card S.Seed ^ μ + n.choose (μ + 1) / b ^ μ + S.renewing W n
end Setup

/-- **Zero knowledge in the suite Aes.** The attacker chooses statements and witnesses, and messages are of any type. -/
def AesHides : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M)
  (a : S.Aes X M) (B : Type) [Fintype B] (μ : ℕ), S.G.Exact → LinearIndependent (ZMod 2) S.β → S.z.binds = false → a.Counts B →
  (a.told u W₀).Hides (Setup.Aes.ideal u) fun q d h n => a.hideErr (card B) μ (Core.work q d h) n
/-- The code's blocks have this form, with a part of 108 bits. -/
def CodeCounts : Prop := ∀ (s : ℕ) (X M : Type), (Code.aes s X M).Counts (BitVec 108)
/-- At the code, with up to 2^64 proofs, a fresh salt of 24 bytes and μ = 3. With 16 bytes the price of a new salt grows with √n. -/
def CodeHideFigure : Prop := ∀ (X M : Type) (W : ℝ), 0 ≤ W →
  (Code.aes 192 X M).load (2 ^ 108) 3 ≤ 7 / 2 ^ 128 ∧
  (∀ n ≤ 2 ^ 64, (Code.aes 192 X M).hideErr (2 ^ 108) 3 W n ≤ 5 * √(W / 2 ^ 128) + 1 / 2 ^ 42) ∧
  ∀ n ≤ 2 ^ 32, (Code.aes 128 X M).hideErr (2 ^ 108) 3 W n ≤ (3 + 2 * √n) * √(W / 2 ^ 128) + 1 / 2 ^ 63
/-- **At the code's parameters,** with a fresh salt of 24 bytes, and with the code's 16 bytes. -/
def CodeAesHides : Prop := ∀ (X M : Type) [Fintype X] (W₀ : Ideal.World),
  (∀ u : (Code.salted 192).Outputs (Code.saltedLanes 192) X M, ((Code.aes 192 X M).told u W₀).Hides (Setup.Aes.ideal u) fun q d h n =>
    if n ≤ 2 ^ 64 then 5 * √(Core.work q d h / 2 ^ 128) + 1 / 2 ^ 42 else 1) ∧
  ∀ u : (Code.salted 128).Outputs (Code.saltedLanes 128) X M, ((Code.aes 128 X M).told u W₀).Hides (Setup.Aes.ideal u) fun q d h n =>
    if n ≤ 2 ^ 32 then (3 + 2 * √n) * √(Core.work q d h / 2 ^ 128) + 1 / 2 ^ 63 else 1

end Vrf.Ring
