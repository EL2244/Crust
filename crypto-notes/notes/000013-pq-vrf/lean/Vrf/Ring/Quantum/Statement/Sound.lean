import Vrf.Ring.Quantum.Statement.Simulator
import Vrf.Vole.Statement.Quantum
/-! # Soundness of the Ascon ring VRF's proof on hashed trees, against quantum queries

The chain of digests has 13 links: the ring's digest, h0, the eight lanes, h1, h2 and h3. A call of the code counts once. W is
the work with the honest calls that each bound names. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Vrf.Select

/-- **Soundness** for h classical calls, beside any side world. -/
def Scheme.CSound {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) (E₀ : Env S.Z S.RZ) (b : ℕ → ℝ) : Prop :=
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : S.Wide RG (S.St × S.Pf)) h, Law.Calls Sum.isRight B h → S.lies E E₀ B ≤ b h
/-- An opened leaf with a second seed, or a lucky challenge at the end of a chain of J digests. -/
def soundErr (J : ℕ) (W : ℝ) : ℝ := W / 2 ^ 129 + chainBound W (3 / 2 ^ 128) (2 ^ 256) J
/-- The code's calls in one verification or simulation. -/
def Setup.calls (S : Setup) (X M : Type) : ℕ := S.nv X M + 32

/-- The model of Statement/Instance.lean, with four digests. -/
def ModelSound : Prop := ∀ (S : Setup) (X M : Type) [Fintype X] (W₀ : Ideal.World), S.Sized →
  (S.scheme X M W₀).QSound (.random Vole.Pt.law) fun q d h => soundErr 4 (Core.work q d (h + 2 * S.nv X M))
/-- **The code's calls.** -/
def CalledSound : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M), S.Sized →
  let C := S.called ℓ X M W₀ u; let n := S.calls X M + S.nv X M
  (C.QSound (.random C.ν) fun q d h => soundErr 13 (Core.work q d (h + n))) ∧
  C.CSound (.random C.ν) fun h => let N : ℝ := h + n; 4 * N / 2 ^ 128 + 2 * N ^ 2 / 2 ^ 256
/-- **Beside n simulated proofs.** A new statement is accepted on the oracles as they are, or two digests collide. -/
def CalledSimSound : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M), S.Sized →
  (Setup.told u W₀).Sound (.random (S.called ℓ X M W₀ u).ν) fun q d h n =>
    let W := Core.work q d (h + (n + 3) * S.calls X M); soundErr 13 W + W ^ 2 / 2 ^ 256
/-- At the work 2^100 and 2^106, and where the bounds pass 1/2. -/
def SoundFigures : Prop := let sim (W : ℝ) := soundErr 13 W + W ^ 2 / 2 ^ 256
  sim (2 ^ 100) ≤ 1 / 2 ^ 26 ∧ sim (2 ^ 106) ≤ 1 / 2 ^ 20 ∧ sim (2 ^ 122) < 1 / 2 ∧ 1 / 2 < soundErr 13 (2 ^ 123)

end Vrf.Ring
