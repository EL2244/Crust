import LpnToLwe.Basic.Indistinguishable
import LpnToLwe.Basic.Noise

/-!
# Shared instances, pads and hard systems

The three kinds of object that the proofs build from one another (Section 8.1). They all have the same modulus `Q`
and the same set `ι` of equations, and are secure against the same attackers.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

/-- **Definition 8.1.** A random matrix `H` and shares `(xᵢ, eᵢ)`, each consisting of a secret and an error. -/
structure SharedInstance (Q : ℕ) (ι : Type) where
  (Col Share : Type)
  [fintypeCol : Fintype Col]
  [fintypeShare : Fintype Share]
  law : Law (Matrix ι Col (ZMod Q) × (Share → (Col → ZMod Q) × (ι → ZMod Q)))

attribute [instance] SharedInstance.fintypeCol SharedInstance.fintypeShare

/-- **Definition 8.2.** A pad distribution with `d` symbols of `b` bits: a random family of vectors `P l v`, and an
independent noise. -/
structure Pad (Q : ℕ) (ι : Type) (d b : ℕ) where
  family : Law (Fin d → Str b → ι → ZMod Q)
  noise : Law (ι → ZMod Q)

variable {Q : ℕ} [NeZero Q] {ι κ : Type} [Fintype ι] [Fintype κ] {d b : ℕ}

namespace SharedInstance
variable (I : SharedInstance Q ι)

/-- The sum of the errors of the shares in `F`. -/
def error (F : Finset I.Share) : Law (ι → ZMod Q) := I.law.map fun p => ∑ i ∈ F, (p.2 i).2

/-- The matrix and the right-hand side `∑ (H xᵢ + eᵢ)` are pseudorandom, even given the sum of any `j` shares. -/
def Secure (j S : ℕ) (ε : ℝ) : Prop := ∀ F : Finset I.Share, #F ≤ j →
  RandomGiven S ε (I.law.map fun p => (∑ i ∈ F, p.2 i, p.1, ∑ i, (p.1 *ᵥ (p.2 i).1 + (p.2 i).2)))

/-- `I` is a secure `(h, j)`-shared instance of length `L`, noise level `η` and weight `γ`. As in the paper, the
advantage is measured per column, so that it need not be tracked when instances are built from one another. -/
structure Meets (S : ℕ) (ε : ℝ) (h j L : ℕ) (η : ℝ) (γ : ℕ∞) : Prop where
  shares : Fintype.card I.Share ≤ h
  length : Fintype.card I.Col ≤ L
  secure : I.Secure j S (L * ε)
  noise : ∀ F : Finset I.Share, #F ≤ j → NoiseLevel η (I.error F)
  weight : ∀ F : Finset I.Share, #F ≤ j → ∀ p ∈ I.law.support, weight (∑ i ∈ F, (p.2 i).1) ≤ γ

end SharedInstance

/-- The pad `∑ l, P l (κ l) + e` with a uniform key `κ` is pseudorandom given `P`. -/
def Pad.Secure (pad : Pad Q ι d b) (S : ℕ) (ε : ℝ) : Prop :=
  (pad.family.bind fun P => (unif (Fin d → Str b)).bind fun key => pad.noise.map fun e => (P, ∑ l, P l (key l) + e))
    ≋[S, ε] pad.family.prod (unif _)

/-- The system `(A, A x + e)`, for a uniform matrix `A` and a pair `(x, e)` drawn from `ρ`. -/
def system {R : Type} [CommRing R] [Finite R] (ρ : Law ((κ → R) × (ι → R))) : Law (Matrix ι κ R × (ι → R)) :=
  ρ.bind fun p => law fun A : Matrix ι κ R => (A, A *ᵥ p.1 + p.2)

variable (Q ι) (S : ℕ) (ε : ℝ)

/-- There is a secure `(h, j)`-shared instance of length `L`, noise level `η` and weight `γ`. -/
def HasInstance (h j L : ℕ) (η : ℝ) (γ : ℕ∞) : Prop := ∃ I : SharedInstance Q ι, I.Meets S ε h j L η γ

/-- There is a pad distribution with `d` symbols of `b` bits and noise level `η`. -/
def HasPad (d b : ℕ) (η : ℝ) : Prop := ∃ pad : Pad Q ι d b, pad.Secure S ε ∧ NoiseLevel η pad.noise

/-- There is a pseudorandom system with a uniform matrix, a secret of length `L` and weight `γ`, and an error of noise
level `η`. -/
def HasHardSystem (L : ℕ) (η : ℝ) (γ : ℕ∞) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (ρ : Law ((κ → ZMod Q) × (ι → ZMod Q))), Fintype.card κ ≤ L ∧
    system ρ ≋[S, ε] unif _ ∧ NoiseLevel η (ρ.map Prod.snd) ∧ ∀ p ∈ ρ.support, weight p.1 ≤ γ

/-- LPN in dimension `k` with noise rate `η` is pseudorandom, for up to `m` samples. -/
def HardLPN (k m : ℕ) (η : ℝ) : Prop := ∀ (rows : Type) [Fintype rows], Fintype.card rows ≤ m →
  BitsLookUniform S ε (system ((unif (Str k)).prod (bernoulliBits rows η)))

variable {Q ι S ε} {h h' j L L' : ℕ} {η η' ε' : ℝ} {γ γ' : ℕ∞}

theorem HasInstance.mono (H : HasInstance Q ι S ε h j L η γ) (hε : 0 ≤ ε) (hh : h ≤ h') (hL : L ≤ L') (hη : η ≤ η')
    (hγ : γ ≤ γ') : HasInstance Q ι S ε h' j L' η' γ' :=
  H.imp fun _ H => ⟨H.shares.trans hh, H.length.trans hL, fun F hF => AffIndist.le (H.secure F hF) (by gcongr),
    fun F hF => (H.noise F hF).mono hη, fun F hF p hp => (H.weight F hF p hp).trans hγ⟩

theorem HasPad.mono (H : HasPad Q ι S ε d b η) (hε : ε ≤ ε') (hη : η ≤ η') : HasPad Q ι S ε' d b η' :=
  H.imp fun _ H => ⟨AffIndist.le H.1 hε, H.2.mono hη⟩

theorem HasHardSystem.mono (H : HasHardSystem Q ι S ε L η γ) (hε : ε ≤ ε') (hL : L ≤ L') (hη : η ≤ η') (hγ : γ ≤ γ') :
    HasHardSystem Q ι S ε' L' η' γ' :=
  let ⟨κ, _, ρ, length, hard, noise, weight⟩ := H
  ⟨κ, _, ρ, length.trans hL, hard.le hε, noise.mono hη, fun p hp => (weight p hp).trans hγ⟩

end LpnToLwe
