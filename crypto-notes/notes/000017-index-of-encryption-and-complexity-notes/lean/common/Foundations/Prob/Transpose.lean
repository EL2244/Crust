import Mathlib
import Foundations.Prob.Triangular

/-! Families of coins made of several parts, viewed one part at a time. -/

noncomputable section

namespace Pke

variable {ι : Type} [Finite ι]

/-- For a family of pairs, a uniform function of the first components and a uniform function of the second
components are jointly uniform. -/
theorem law_family_pair {A B A' B' : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite A'] [Nonempty A']
    [Finite B'] [Nonempty B'] {φ : (ι → A) → A'} {ψ : (ι → B) → B'} (hφ : law φ = unif A') (hψ : law ψ = unif B') :
    (law fun f : ι → A × B => (φ fun i => (f i).1, ψ fun i => (f i).2)) = unif (A' × B') :=
  (law_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => A) fun _ => B) fun p => (φ p.1, ψ p.2)).trans
    (law_pair_unif hφ fun _ => hψ)

/-- For a family of tuples, uniform functions of the separate coordinates are jointly uniform. -/
theorem law_family_pi {J : Type} [Finite J] {A A' : J → Type} [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    [∀ j, Finite (A' j)] [∀ j, Nonempty (A' j)] {φ : ∀ j, (ι → A j) → A' j} (h : ∀ j, law (φ j) = unif (A' j)) :
    (law fun (f : ι → ∀ j, A j) j => φ j fun i => f i j) = unif (∀ j, A' j) :=
  (law_equiv (Equiv.piComm fun (_ : ι) j => A j) fun g j => φ j (g j)).trans (law_pi_unif h)

end Pke
