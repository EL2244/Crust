import ThreeXors.Pads.TwoPartDecomposition.FunctionsOfView
import ThreeXors.Pads.TwoPartDecomposition.GeometricDescent

/-! A bilinear map `B` masks a monomial in `t` and `u` if the monomial agrees with a function of `(u, w + B t u)` up
to lower degree in `u` (`IsMonomialMask`). `IsReferee` says that every function splits between a referee, who does
not see `t`, and players who each miss one block of `u`. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {I J L : Type}

/-- Each monomial `t^T u^S` with `|S| ≥ g |T| > 0` agrees with a function of `(u, w + B t u)` up to degree
`(1 - 1/g) |S|` in `u`. -/
def IsMonomialMask [Finite J] (g : ℕ) (B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)) : Prop :=
  ∀ (T : Finset I) (S : Finset J), 0 < T.card → g * T.card ≤ S.card → ∃ V : (J → F2) → (L → F2) → F2,
    ∀ t w, DegLE (fun u => V u (w + B t u) + monom T t * monom S u) (shrink g S.card)

/-- Each function of `(t, u)` splits as a sum of a term of the referee, who does not see `t`, and terms of the
players, where player `k` does not see `u k`. -/
def IsReferee {K L' : Type} [Fintype K] [DecidableEq K]
    (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2))
    (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)) : Prop :=
  ∀ Φ : (I → F2) → (K × J → F2) → F2,
    ∃ (Φ₀ : (K × J → F2) → (L → F2) → (K → L' → F2) → F2)
      (Φ₁ : K → (I → F2) → (L → F2) → (K → L' → F2) → (K × J → F2) → F2),
      ∀ t u w (w' : K → L' → F2), Φ t u =
        Φ₀ u (w + B t u) (fun k => w' k + B' (fun j => u (k, j)) (Sum.elim t w)) +
          ∑ k, Φ₁ k t w w' fun p => if p.1 = k then 0 else u p

/-- Masking a monomial when `t, u, w` are maps on a set of points: the monomial is the sum of a function of
`(u, w + B t u)` and a polynomial of lower degree in `u` with functions of `(t, w)` as coefficients. -/
theorem IsMonomialMask.monom_mem {Ω : Type} [Fintype J] {g : ℕ} {B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)}
    (hB : IsMonomialMask g B) (t : Ω → I → F2) (u : Ω → J → F2) (w : Ω → L → F2) {T : Finset I} {S : Finset J}
    (hT : 0 < T.card) (hS : g * T.card ≤ S.card) :
    ((fun x => monom T (t x)) * fun x => monom S (u x)) ∈ Via (fun x => (u x, w x + B (t x) (u x))) ⊔
      Via (fun x => (t x, w x)) * Poly (shrink g S.card) (bitsOf u) := by
  obtain ⟨V, hV⟩ := hB T S hT hS
  have hrest := family_mem_mul (fun p : (I → F2) × (L → F2) => hV p.1 p.2) (fun x => (t x, w x)) u
  refine Submodule.mem_sup.2 ⟨fun x => V (u x) (w x + B (t x) (u x)), fun x x' h => ?_, _, hrest, ?_⟩
  · exact congrArg (fun p => V p.1 p.2) h
  · ext x
    simp only [Pi.mul_apply, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end Pke.NormalForm
