import Foundations.Bits.Strings
import Foundations.Notions.Encryption
import Foundations.Notions.Kdm
import Foundations.Prob.Hiding
import Foundations.Prob.Plant
import Foundations.Program.Closure
import Foundations.Extra

/-! # The generalized hint problem

Definition 12.41. Each hidden bit has two labels, and its value selects one of them. The selected (or active) labels are
a given function φ of a public parameter and of all the hidden bits, and the other labels are uniform. A solver sees the
parameter and both labels of every bit, and has to guess one designated hidden bit. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- **Definition 12.41.** The generalized hint problem of (φ, v₀) is solved in size Z with advantage η: one
probabilistic circuit outputs the hidden bit `c v₀` with probability at least 1/2 + η, for every parameter ρ and all
hidden bits c. It is given ρ and the matrix whose entry at `(v, c v)` is `φ (ρ, c) v` and whose other entries are
uniform. -/
def Solved {R I P : Type} [Bits R] [Finite I] [Bits P] [Finite P] [Nonempty P] (φ : R × (I → F2) → I → P) (v₀ : I)
    (Z : ℕ) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (A : Ω → R × (I → F2 → P) → F2), (∀ ω, HasCirc (A ω) Z) ∧
    ∀ ρ c, 1 / 2 + η ≤ (unif (Ω × (I → F2 → P))).pr fun p => A p.1 (ρ, plant₂ (φ (ρ, c)) c p.2) = c v₀

/-- A solver succeeds for every parameter and all hidden bits, so it also succeeds on the instance at a random pair
`y ξ`. Here all these pairs have the same answer b. -/
theorem solves_random_instance {R I P Ω Ξ : Type} [Finite I] [Finite P] [Nonempty P] [Finite Ω] [Nonempty Ω] [Finite Ξ]
    [Nonempty Ξ] {φ : R × (I → F2) → I → P} {v₀ : I} {η : ℝ} {A : Ω → R × (I → F2 → P) → F2} {b : F2}
    (solves : ∀ ρ c, 1 / 2 + η ≤ (unif (Ω × (I → F2 → P))).pr fun p => A p.1 (ρ, plant₂ (φ (ρ, c)) c p.2) = c v₀)
    (y : Ξ → R × (I → F2)) (answer : ∀ ξ, (y ξ).2 v₀ = b) :
    1 / 2 + η ≤ (unif Ω).ex fun ω =>
      (law fun p : Ξ × (I → F2 → P) => ((y p.1).1, plant₂ (φ (y p.1)) (y p.1).2 p.2)).pr fun a => A ω a = b := by
  simp only [pr_law, pr_unif_prod]
  rw [Law.ex_comm]
  exact Law.const_le_ex _ fun ξ => by simpa only [pr_unif_prod, answer] using solves (y ξ).1 (y ξ).2

end Pke.Keys
