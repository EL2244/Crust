import LpnToLwe.Basic.Instances
import LpnToLwe.Basic.TwoCopies
import Shared.Cryptography.Noise.UniformMatrices

/-!
# Sparse subset sum

In this problem and in all its variants, a uniform object `A` is shown together with a right-hand side that depends on
`A` and on a hidden solution. The reductions between them change `A` and keep track of the solution.
-/

noncomputable section
namespace LpnToLwe
open Cryptography Function

variable {X Y G H Θ Ξ : Type} [AddCommGroup X] [Finite X] [AddCommGroup Y] [Finite Y] [AddCommGroup G] [Finite G]
  [AddCommGroup H] [Finite H] {S : ℕ} {ε δ : ℝ} {ρ : Law Θ} {rhs : Θ → X → G}

/-- A uniform `A` with the right-hand side for a hidden `θ`. -/
def planted (ρ : Law Θ) (rhs : Θ → X → G) : Law (X × G) := ρ.bind fun θ => law fun A : X => (A, rhs θ A)

variable (G) in
/-- **Sparse subset sum.** There is one list of uniform elements of `G` for each `l : Λ`, with its entries indexed by
`V`. The right-hand side is the sum of one uniformly chosen entry from each list. -/
def subsetSum (Λ V : Type) [Fintype Λ] [Finite V] [Nonempty V] : Law ((Λ × V → G) × G) :=
  planted (unif (Λ → V)) fun key P => ∑ l, P (l, key l)

/-- A reduction with uniform coins that keeps `A` uniform and shifts the right-hand side. -/
theorem AffIndist.planted_reduce [Finite Ξ] [Nonempty Ξ] {rhs' : Θ → Y → G} (h : planted ρ rhs ≋[S, ε] unif _)
    (f : Ξ → X → Y) (shift : Ξ → G) (hf : ∀ ξ, Affine (f ξ)) (uniform : ((unif Ξ).bind fun ξ => law (f ξ)) = unif Y)
    (solves : ∀ θ ∈ ρ.support, ∀ ξ A, rhs' θ (f ξ A) = shift ξ + rhs θ A) : planted ρ rhs' ≋[S, ε] unif _ := by
  refine (AffIndist.bind (unif Ξ) fun ξ => h.map (fun p => (f ξ p.1, shift ξ + p.2))
    (((hf ξ).comp Affine.id.fst).prodMk (by fun_prop))).congr ?_ ?_
  · simp only [planted, Law.bind_map, law_map]
    rw [Law.bind_comm]
    refine Law.bind_congr_support ρ fun θ hθ => ?_
    simp only [← solves θ hθ]
    exact congrArg (Law.map · fun B => (B, rhs' θ B)) uniform
  · simp only [unif_map, fun ξ => law_pair (f ξ) (shift ξ + ·), law_add_left]
    rw [Law.bind_prod_left, uniform, unif_prod_unif]

/-- Deleting, renaming or regrouping rows and columns. -/
theorem AffIndist.planted_map {rhs' : Θ → Y → H} (h : planted ρ rhs ≋[S, ε] unif _) (f : X → Y) (g : G → H)
    (hf : Surjective f) (hg : Surjective g) (solves : ∀ θ ∈ ρ.support, ∀ A, rhs' θ (f A) = g (rhs θ A))
    (additive : ∀ p q, Prod.map f g (p + q) = Prod.map f g p + Prod.map f g q := by intros; rfl) :
    planted ρ rhs' ≋[S, ε] unif _ := by
  have uniform : law f = unif Y := Noise.law_additive (fun A B => congrArg Prod.fst (additive (A, 0) (B, 0))) hf
  refine (h.map (Prod.map f g) (.of_hom (.mk' _ additive))).congr ?_ (Noise.law_additive additive (hf.prodMap hg))
  simp only [planted, Law.bind_map, law_map]
  refine Law.bind_congr_support ρ fun θ hθ => ?_
  rw [← law_comp uniform]
  exact law_congr fun A => Prod.ext rfl (solves θ hθ A).symm

/-- If two instances with the same solution are pseudorandom, we may condition the solution. -/
theorem AffIndist.planted_cond (h : planted ρ (fun θ => Prod.map (rhs θ) (rhs θ)) ≋[2 * S + 1, ε] unif _)
    {E : Θ → Prop} (likely : 1 / 2 ≤ ρ.pr E) (hδ : 0 ≤ δ) (hε : 6 * ε ≤ δ ^ 2) :
    planted (ρ.cond E) rhs ≋[S, δ] unif _ := by
  refine AffIndist.cond ((h.map (Equiv.prodProdProdComm X X G G) fun _ _ _ => rfl).congr
    (Law.bind_congr ρ fun θ => law_pair (fun A => (A, rhs θ A)) fun A => (A, rhs θ A))
    ((law_bijective (Equiv.bijective _)).trans unif_prod_unif.symm)) (by linarith) hδ (by nlinarith [sq_nonneg δ])

end LpnToLwe
