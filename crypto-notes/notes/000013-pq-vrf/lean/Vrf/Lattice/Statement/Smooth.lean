import Vrf.Lattice.Statement.Laws
import Vrf.Math.Leftover.Statement
/-! # Phases are nearly uniform (proofs.md, Lemma 8) -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Leftover
open scoped ENNReal
variable (P : Params)

/-- A_1 to A_6, A_7 and b, as the hash draws them. -/
abbrev Drawn := Shared P × Mat 1 P.bind P.n6 × Lattice.Vec P.n6
def drawnLaw : PMF (Drawn P) := do pure (← sharedLaw P, ← bindingLaw P, ← inputLaw P)
/-- The multiples of n. A law on residues modulo 2^e that they keep is uniform except in the low bits. -/
def multiples (n : ℕ) (G : Type) [AddCommGroup G] : AddSubgroup G := (nsmulAddMonoidHom n).range
variable {P}
/-- A state is drawn by weight for the fixed c, and reweighted by any function into [0, 1] that sees the matrices only through
`others`. On average over the matrices, the joint law of `side` and `f` is within 2^-e, in L1, of a law that `H` keeps. -/
def Blurred {G W : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) (e : ℕ) (c : Fin P.T → ℤ) (others : Drawn P → Drawn P)
    (side : State P → W) (f : Drawn P → State P → G) : Prop := ∀ r : Drawn P → State P → ℝ≥0∞, (∀ u y, r u y ≤ 1) →
  mean (drawnLaw P) (fun u => lumps H (withC P c) (r (others u)) side (f u)) ≤ 2⁻¹ ^ e
/-- The coefficients of φ_1, …, φ_ℓ at two places. -/
def atPlaces (q : ℕ) {ℓ n : ℕ} (π : Fin 2 → Fin n × Fin 256) (φ : Blocks ℓ n) : Fin 2 → Fin ℓ → ZMod q :=
  fun t d => φ d (π t).1 (π t).2
variable (P)
/-- **Lemma 8.** In layers 1 and 2 the law is taken jointly with the masks that the layer has not yet read. -/
def Smooth [NeZero P.q] (e : ℕ) : Prop := ∀ (S : Secrets P) c, let K (u : Drawn P) := Head.make u.1 S
  let one (others : Drawn P → Drawn P) (φ : Drawn P → State P → ℤ) := Blurred ⊤ e c others (fun _ => ()) fun u y => (φ u y : ZMod P.q)
  (∀ π, π.Injective → Blurred (multiples 4 _) e c (fun u => ({u.1 with A1 := 0}, u.2)) (·.2.2) fun u y =>
    atPlaces P.L1.q π ((K u).K1.phase (low c) y.2.1)) ∧
  (∀ π, π.Injective → Blurred (multiples 4 _) e c (fun u => ({u.1 with A2 := 0}, u.2)) (·.2.2.2) fun u y =>
    atPlaces P.L2.q π ((K u).K2.phase (low c) (y.first (K u)))) ∧
  (∀ a i k, one (fun u => ({u.1 with A3 := 0}, u.2)) fun u y => fanPhase P.q 1 (K u).K3 (low c) (fun _ => y.stretch (K u)) 0 a i k) ∧
  (∀ j < 4, ∀ a i k, one (fun u => ({u.1 with A4 := 0}, u.2)) fun u y =>
    fanPhase P.q 4 (K u).K4 (low c) (fan3 (K u) (low c) (y.stretch (K u))) j a i k) ∧
  (∀ j < 16, ∀ a i k, one (fun u => ({u.1 with A5 := 0}, u.2)) fun u y =>
    fanPhase P.q 16 (K u).K5 (low c) (fan4 (K u) (low c) (y.stretch (K u))) j a i k) ∧
  (∀ j < 64, ∀ a i k, one (fun u => ({u.1 with A6 := 0}, u.2)) fun u y =>
    fanPhase P.q 64 (K u).K6 (low c) (fan5 (K u) (low c) (y.stretch (K u))) j a i k) ∧
  (∀ (j : Fin P.T) i k, one (fun u => (u.1, 0, u.2.2)) fun u y => bindPhase (.make u.2.1 S) (c j) (y.expand (K u) j) i k) ∧
  ∀ (j : Fin P.T) i, Blurred (multiples 2 _) e c (fun u => (u.1, u.2.1, 0)) (fun _ => ()) fun u y =>
    (dot P u.2.2 (y.expand (K u) j) i : ZMod P.Q)
/-- The four sets. -/
def SmoothSets : Prop := Smooth cat1 400 ∧ Smooth cat3 637 ∧ Smooth cat5 856 ∧ Smooth tight 398
end Vrf.Lattice
