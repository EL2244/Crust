import AlekhnovichSize.Definitions
import Shared.Probability.Basic
import Shared.Complexity.Math.F2

/-! # The noise between the two tables -/

noncomputable section
namespace AlekhnovichSize.Exchange
open Complexity Cryptography Finset Matrix

variable (P : Exchange)

/-- The noise `Zᵢⱼ = ⟨eᵢ, fⱼ⟩`. -/
def noise (e : Fin P.ℓA → Str P.n) (f : Fin P.ℓB → Str P.n) : P.Table := fun j i => e i ⬝ᵥ f j

/-- **Equations (2.1) and (A.1).** The matrix cancels, and the two tables differ by the noise. -/
theorem sharedBits_eq (A : P.Setup) (e : Fin P.ℓA → Str P.n) (f : Fin P.ℓB → Str P.n) :
    P.sharedBits (P.publicKey A e) f = P.noisyBits e (P.syndromes A f) + P.noise e f := by
  funext j i
  have halves : e i ⬝ᵥ f j = P.front (e i) ⬝ᵥ P.front (f j) + P.back (e i) ⬝ᵥ P.back (f j) := Fin.sum_univ_add _
  simp only [sharedBits, publicKey, noisyBits, syndromes, noise, Pi.add_apply, halves, add_dotProduct, dotProduct_add,
    dotProduct_mulVec, vecMul_transpose]
  linear_combination -F2.module_add_self (P.back (e i) ⬝ᵥ P.back (f j))

/-- The law of one column of the noise, given the recipient's vectors. -/
def column (e : Fin P.ℓA → Str P.n) : Law (Str P.ℓA) := (fixedWeight P.n P.tB).map fun f i => e i ⬝ᵥ f

/-- Given the recipient's vectors, the columns are independent. -/
theorem map_noise (e : Fin P.ℓA → Str P.n) : P.senderErrors.map (P.noise e) = (P.column e).iid (Fin P.ℓB) :=
  (Law.pi_map _ fun _ f i => e i ⬝ᵥ f).symm

/-- The noise can be corrected as on a channel, without looking at the syndromes. There is a set `S` of noise patterns that depends
only on the recipient's vectors and holds a fraction `2^(-s)` of all tables. Except with probability `δ`, the noise lies in `S` or has
a column of probability below `ρ`. -/
def Correctable (s ρ δ : ℝ) : Prop :=
  ∃ S : (Fin P.ℓA → Str P.n) → Finset P.Table, (∀ e, (#(S e) : ℝ) ≤ 2 ^ (P.ℓA * P.ℓB - s)) ∧
    (P.recipientErrors.ex fun e => ((P.column e).iid (Fin P.ℓB)).pr fun Z => Z ∉ S e ∧ ∀ j, ρ ≤ (P.column e).mass (Z j)) ≤ δ

end AlekhnovichSize.Exchange
