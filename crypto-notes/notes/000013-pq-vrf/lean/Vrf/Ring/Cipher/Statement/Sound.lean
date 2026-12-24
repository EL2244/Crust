import Vrf.Ring.Quantum.Statement.Sound
/-! # Soundness of the Ascon ring VRF's proof in the suite Aes, for ideal ciphers

Queries to the hashes and to both ciphers, in both directions, count alike. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Vrf.Select Fintype

/-- Two seeds with the two blocks of an opened commitment, a lucky matrix R, or a lucky later challenge. One key of AES-256 may
serve both R and χ, so these have a chain each. -/
def aesErr (W : ℝ) : ℝ := W / 2 ^ 127 + chainBound W (1 / 2 ^ 130) (2 ^ 256) 13 + chainBound W (3 / 2 ^ 128) (2 ^ 256) 13
namespace Setup
variable (S : Setup) {X M : Type}
/-- R and χ take few blocks of AES-256, so that these blocks are nearly independent. -/
def Narrow : Prop := card (Wire S.c) ≤ 2 ^ 60 ∧ card (Check S.c) ≤ 2 ^ 60
variable {S}
/-- The calls in one verification or simulation. -/
def Aes.calls (a : S.Aes X M) : ℕ := (a.nb + 2) * S.nv X M + 4 * (5 * card (Wire S.c) + card (Check S.c) + 40)
end Setup

/-- **Soundness in the suite Aes.** -/
def AesSound : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M) (a : S.Aes X M),
  S.Sized → S.Narrow → a.Binds →
  (a.scheme u W₀).QSound (Setup.Aes.ideal u) fun q d h => aesErr (Core.work q d (h + a.calls + S.nv X M))
/-- The same for classical calls. -/
def AesSoundClassical : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M)
  (a : S.Aes X M), S.Sized → S.Narrow → a.Binds →
  (a.scheme u W₀).CSound (Setup.Aes.ideal u) fun h => let N : ℝ := h + a.calls + S.nv X M; 6 * N / 2 ^ 128 + 3 * N ^ 2 / 2 ^ 256
/-- **Beside n simulated proofs.** -/
def AesSimSound : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M) (a : S.Aes X M),
  S.Sized → S.Narrow → a.Binds → (a.told u W₀).Sound (Setup.Aes.ideal u) fun q d h n =>
    let W := Core.work q d (h + (n + 3) * a.calls); aesErr W + W ^ 2 / 2 ^ 256
/-- The code meets the premises, for each length of the fresh salt. Its verifier makes fewer than 2^21 calls. -/
def CodeBinds : Prop := ∀ (s : ℕ) (X M : Type), (Code.salted s).Sized ∧ (Code.salted s).Narrow ∧
  (Code.aes s X M).Binds ∧ (Code.aes s X M).calls + (Code.salted s).nv X M < 2 ^ 21 ∧ (Code.salted s).calls X M < 2 ^ 17
/-- At the work 2^100 and 2^105, and where the bounds pass 1/2. -/
def AesFigures : Prop := let sim (W : ℝ) := aesErr W + W ^ 2 / 2 ^ 256
  sim (2 ^ 100) ≤ 6 / 2 ^ 28 ∧ sim (2 ^ 105) ≤ 1 / 2 ^ 20 ∧ sim (2 ^ 122) < 1 / 2 ∧ 1 / 2 < aesErr (2 ^ 123)

end Vrf.Ring
