import BeyondAlekhnovich.Shortening.Degree
import BeyondAlekhnovich.Conventions.Degrees

/-!
# Linear maps acting on positions (Lemma 13.6, Steps 2 and 3)

The first row digits and the first column digits of a family are cut into `ρ` groups. Group `t` of the rows and group
`t` of the columns form *position* `t`. A tensor product of `ρ` linear maps on small matrices acts on the family, one
map at each position.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

namespace Shortening
variable {α ι J S X R C : Type} {ρ : ℕ}

/-- Families with `ρ` positions, each of which is a square matrix with the side `S`. -/
abbrev Positioned (ρ : ℕ) (J S R C : Type) : Type := Fam J ((Fin ρ → S) × R) ((Fin ρ → S) × C)

/-- A linear map on `X × X` matrices. The coefficient of the entry `(x', y')` of the argument in the entry `(x, y)` of
the value stands in the row `(x, y')` and the column `(y, x')`. -/
abbrev Op (X : Type) : Type := X × X → X × X → F2

/-- The identity map. -/
def identity [DecidableEq X] : Op X := fun r c => if r.2 = c.1 ∧ c.2 = r.1 then 1 else 0

/-- The tensor product of one map for each position. -/
def tensor (P : Fin ρ → Op S) : Op (Fin ρ → S) := fun r c => ∏ t, P t (r.1 t, r.2 t) (c.1 t, c.2 t)

/-- A map acting on the first digits of the family `T`. -/
def act [Fintype X] (T : Fam J (X × R) (X × C)) : Op X →ₗ[F2] Fam J (X × R) (X × C) :=
  F2.linearMap <| .mk' (fun K j r c => ∑ p : X × X, K (r.1, p.1) (c.1, p.2) * T j (p.2, r.2) (p.1, c.2))
    fun _ _ => by funext j r c; simp [add_mul, Finset.sum_add_distrib]

theorem act_apply [Fintype X] (T : Fam J (X × R) (X × C)) (K : Op X) (j : J) (r : X × R) (c : X × C) :
    act T K j r c = ∑ p : X × X, K (r.1, p.1) (c.1, p.2) * T j (p.2, r.2) (p.1, c.2) := rfl

theorem act_identity [Fintype X] [DecidableEq X] (T : Fam J (X × R) (X × C)) : act T identity = T := by
  funext j r c
  simp [act_apply, identity, Fintype.sum_prod_type, ite_and]

theorem tensor_identity [DecidableEq S] : tensor (fun _ : Fin ρ => (identity : Op S)) = identity := by
  funext r c
  refine (F2.prod_eq_ite _ _ ?_).symm
  simp [identity, funext_iff, forall_and]

theorem degLE_act_tensor [Bits α] [Finite J] [Fintype S] [Finite R] [Finite C] {T : α → Positioned ρ J S R C}
    {P : α → Fin ρ → Op S} (hT : DegLE T 1) (hP : ∀ t, DegLE (fun x => P x t) 1) :
    DegLE (fun x => act (T x) (tensor (P x))) (ρ + 1) :=
  degLE_family fun j r c => by
    simp only [act_apply, tensor]
    exact degLE_sum_mul (fun _ => degLE_prod fun t => degLE_apply (degLE_apply (hP t) _) _)
      (fun _ => degLE_entry hT _ _ _) le_rfl

/-- Ranks multiply in a tensor product. -/
theorem narrow_tensor [Fintype S] {P : Fin ρ → Op S} {ε : Fin ρ → ℝ} (h : ∀ t, Narrow (ε t) (P t)) :
    Narrow (∏ t, ε t) (tensor P) := by
  choose κ _ L Q rank eq using fun t => (h t).factorization
  refine RankLE.of_factors (κ := ∀ t, κ t) (fun r k => ∏ t, L t (r.1 t, r.2 t) (k t))
    (fun k c => ∏ t, Q t (k t) (c.1 t, c.2 t)) ?_ fun r c => ?_
  · rw [Fintype.card_pi, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun t _ => rank t).trans_eq ?_
    simp [Finset.prod_mul_distrib, mul_pow]
  · simp only [tensor, eq, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- Lemma 13.5 for the identity map, encrypted with the pads `P`. -/
theorem monomial_smul_identity (ι S : Type) [Fintype ι] [DecidableEq ι] [DecidableEq S] (ρ : ℕ) :
    ∃ c q : (Fin ρ → Finset ι) → (ι → F2) → F2, (∀ τ, DegLE (c τ) ρ) ∧ ∀ (u : ι → F2) (P : Finset ι → Op S), P ∅ = 0 →
      (∏ i, u i) • (identity : Op (Fin ρ → S)) =
        ∑ τ, c τ u • tensor (fun t => P (τ t) + monom (τ t) u • identity) + ∑ τ, q τ u • tensor fun t => P (τ t) := by
  obtain ⟨c, q, degree, eq⟩ := lowered_monomial (Pos := Fin ρ) (Finset.univ : Finset ι) fun _ => ∅
  refine ⟨c, q, by simpa using degree, fun u P hP => ?_⟩
  rw [← tensor_identity]
  funext x y
  have empty : monom ∅ u = 1 := Finset.prod_empty
  have := eq u fun t A => (P A + monom A u • identity : Op S) (x.1 t, x.2 t) (y.1 t, y.2 t)
  simp only [padOf, hP, empty, Pi.zero_apply, one_smul, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc,
    F2.module_add_self, add_zero] at this
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, tensor]
  exact this

end Shortening

end BeyondAlekhnovich
