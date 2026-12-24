import Vrf.Ring.Quantum.Statement.Headline
import Vrf.Ring.Cipher.Statement.Sound
import Vrf.Ring.Cipher.Statement.Hide
/-! # Theorem 1 for the Ascon ring VRF in the suite Aes, against quantum queries

Queries to the hashes and to both ciphers, in both directions, count alike. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Vrf.Qrom Fintype
open Vrf.Core (work)

/-- What the general theorems ask of the two suites. A verification makes at most twice the named calls. -/
def SuiteFacts : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M),
  (let C := S.called ℓ X M W₀ u; C.Plain ∧ Quantum.Tabled (.random C.ν) all ∧
    (∀ s π, Law.Calls all (C.Γ.verify s π) (2 * S.calls X M)) ∧ ∀ L : C.Listed, L.ring = (table _ Block S.N).spelled → L.Read) ∧
  ∀ a : S.Aes X M, let C := a.scheme u W₀; C.Plain ∧ Quantum.Tabled (Setup.Aes.ideal u) all ∧
    (∀ s π, Law.Calls all (C.Γ.verify s π) (2 * a.calls)) ∧ ∀ L : C.Listed, L.ring = (table _ Block S.N).spelled → L.Read
/-- **Parts 1 and 2 and correctness in the suite Aes.** -/
def AesOwned : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M) (a : S.Aes X M)
    (L : (a.scheme u W₀).Listed), S.Sized → L.ring = (table _ Block S.N).spelled → let E₀ := Setup.Aes.ideal u;
  L.Correct E₀ S.N (2 ^ 256 * S.stuck X M) ∧ (S.Narrow → a.Binds → Nonempty X → Nonempty M → 0 < S.z.counters →
    L.Owned E₀ S.N fun q d h n => aesErr (work q d (h + n * (2 * a.calls) + a.calls + S.nv X M)))
/-- **Parts 3 and 4 in the suite Aes.** -/
def AesKept : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M)
    (a : S.Aes X M) (B : Type) [Fintype B] (μ : ℕ) (L : (a.scheme u W₀).Listed), S.Sized → S.Narrow → a.Binds → a.Counts B →
  Nonempty X → Nonempty M → 0 < S.z.counters → L.ring = (table _ Block S.N).spelled → (∀ l v, (L.path l v).prog.Calls all 0) →
  L.Kept (a.told u W₀) (Setup.Aes.ideal u) (fun q d h n => a.hideErr (card B) μ (work q d h) n)
    (fun q d h n => let W := work q d (h + (n + 3) * a.calls); aesErr W + W ^ 2 / 2 ^ 256) (2 * a.calls)
/-- **At the code's parameters,** with 24 bytes of fresh salt and 2^64 requests, and with the code's 16 bytes and up to 2^32. -/
def AesQuantumAt : Prop := ∀ (s : ℕ) (X M : Type) [Fintype X] (W₀ : Ideal.World)
    (u : (Code.salted s).Outputs (Code.saltedLanes s) X M) (L : ((Code.aes s X M).scheme u W₀).Listed),
  L.ring = (table _ Block 1024).spelled → let E₀ := Setup.Aes.ideal u; let sim (W : ℝ) := aesErr W + W ^ 2 / 2 ^ 256
  L.Correct E₀ 1024 (1 / 2 ^ 744) ∧ (Nonempty X → Nonempty M → (∀ l v, (L.path l v).prog.Calls all 0) →
  (s = 192 → L.Brief ((Code.aes s X M).told u W₀) E₀ 1024 (2 ^ 64) (2 ^ 22) (2 ^ 87) (fun W => 6 * √(W / 2 ^ 128) + 1 / 2 ^ 41) sim) ∧
  (s = 128 → ∀ n ≤ 2 ^ 32, L.Brief ((Code.aes s X M).told u W₀) E₀ 1024 n (2 ^ 22) ((n + 3) * 2 ^ 22)
    (fun W => (4 + 2 * √n) * √(W / 2 ^ 128) + 1 / 2 ^ 62) sim))
/-- In both suites, for attackers that also call Ascon's permutation, the reductions land in the games of the mode. -/
def JoinedIdeal : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (u : S.Outputs ℓ X M),
  (∀ L : (S.called ℓ X M asconWorld u).Listed, L.Joined (Setup.told u _) (.random (S.called ℓ X M asconWorld u).ν)) ∧
  ∀ (a : S.Aes X M) (L : (a.scheme u asconWorld).Listed), L.Joined (a.told u _) (Setup.Aes.ideal u)

end Vrf.Ring
