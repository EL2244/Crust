import EKEX.Observers
import EKEX.Definitions.Run

/-! # The four things that code equivalence hides

The assumption enters the proof only through these four facts about a uniform self-orthogonal code. -/

noncomputable section
namespace EKEX
open Complexity
variable {p : ℕ} [Modulus p] {I : Type}

/-- A uniform permutation that leaves the coordinates in `A` in place. -/
def shuffle [Finite I] (A : Finset I) : Law (Equiv.Perm I) := uniformOn fun π => ∀ i ∈ A, π i = i

/-- The code with the signs changed on `S`. -/
def negateOn [DecidableEq I] (S : Finset I) (C : Code p I) : Code p I :=
  Submodule.map (LinearMap.pi fun i => (sign (i ∈ S) : ZMod p) • LinearMap.proj i) C

/-- The codewords that the isotropic reductions at `q` disjoint pairs of coordinates keep. -/
def keptBy {q : ℕ} (pair : Fin q × Bool ↪ I) (C : Code p I) : Code p I :=
  C ⊓ LinearMap.ker (LinearMap.pi fun k : Fin q =>
    LinearMap.proj (R := ZMod p) (φ := fun _ : I => ZMod p) (pair (k, false)) + (ι : ZMod p) • LinearMap.proj (pair (k, true)))

namespace Observers
variable (O : Observers) (T τ ε : ℝ) (p)

/-- **Alice's mask.** A code that is shuffled, except at `m` marked coordinates, looks like a new code. -/
def HidesOrigin (N h m : ℕ) : Prop :=
  ∀ (I : Type) [Coordinates I] (A : Finset I), Fintype.card I = N → A.card = m →
    O.Indist T τ ε ((randomCode p I h).bind fun U => (shuffle A).map fun π => (U, U.restrict π))
      ((randomCode p I h).prod (randomCode p I h))

/-- **Bob's mask.** Shuffling hides whether four of the `m` marked coordinates were negated, from an observer who sees
only the codewords that `q` other marked pairs keep. -/
def HidesNegation (N h m q : ℕ) : Prop :=
  ∀ (I : Type) [Coordinates I] (A S : Finset I) (pair : Fin q × Bool ↪ I),
    Fintype.card I = N → A.card = m → S ⊆ A → S.card = 4 → (∀ k, pair k ∈ A \ S) →
    O.Indist T τ ε
      ((randomCode p I h).bind fun U => (shuffle A).map fun π => (keptBy pair U, keptBy pair (U.restrict π)))
      ((randomCode p I h).bind fun U => (shuffle A).map fun π => (keptBy pair U, keptBy pair (negateOn S (U.restrict π))))

/-- **The first message.** A blank commitment passes for a real one. -/
def HidesBlank (K n k : ℕ) : Prop :=
  O.Indist T τ ε ((randomCode p (Fin K ⊕ Fin n) k).bind fun C => law fun w => commit C (opening 0 w))
    ((randomCode p (Fin K ⊕ Fin n) k).bind fun C => law (commit C))

variable {p} in
/-- Two sign vectors, and the dot product of `e` with each. -/
def hints {n : ℕ} (e : Fin n → ZMod p) : Law (Bool → (Fin n → Bool) × ZMod p) :=
  law fun (w : Bool → Fin n → Bool) j => (w j, e ⬝ᵥ fun i => sign (w j i))

/-- **A sample.** The syndrome of a noise vector looks uniform, even given its dot products with two sign vectors. -/
def HidesNoise (K n k ℓ₁ ℓ₂ : ℕ) : Prop :=
  O.Indist T τ ε
    ((randomCode p (Fin K ⊕ Fin n) k).bind fun C => (noise p n ℓ₁ ℓ₂).bind fun e =>
      (hints e).map fun hint => (commit C (Sum.elim 0 e), hint))
    ((randomCode p (Fin K ⊕ Fin n) k).bind fun C => (noise p n ℓ₁ ℓ₂).bind fun e => (law (commit C)).prod (hints e))

end Observers
end EKEX
