import Lueck.Background.Lang
import Lueck.ManySolutions

/-!
# The surfaces of the whole tower

Above a row or a column of the grid, one factor of Lang's equation (2.2) is trivial, and a solution can be written down.
The points above the grid form the group `F² × GLₙ(F)`, and each coset of `G / Nₘ` in it is a copy of the cover.
-/

namespace Lueck

namespace Step

variable {p : ℕ} [Fact p.Prime] {F n K : Type} [Field F] [Fintype n] [DecidableEq n] [Field K] [Algebra F K] [CharP K p]
  (u : Step p F n)

theorem isUnit_eval (x : K) : IsUnit (u.eval x) :=
  ⟨⟨u.eval x, u.eval (-x), by simp [← eval_add, eval_zero], by simp [← eval_add, eval_zero]⟩, rfl⟩

variable [Fintype F]

omit [CharP K p] in
theorem eval_grid (a : F) : u.eval (algebraMap F K a - algebraMap F K a ^ Fintype.card F) = 1 := by
  rw [← map_pow, FiniteField.pow_card, sub_self, eval_zero]

/-- One solution is `w = u(x)`, because `u(x ^ q) u(x - x ^ q) = u(x)`. -/
theorem langFibre_eval (x : K) :
    langFibre F (u.eval (x - x ^ Fintype.card F)) =
      Set.range fun g : GL n F => g.val.map (algebraMap F K) * u.eval x := by
  refine langFibre_eq_range F ⟨u.isUnit_eval x, ?_⟩
  rw [frobeniusMatrix, map_eval, ← eval_add]
  exact congrArg _ (add_sub_cancel _ _).symm

end Step

/-- A group is a disjoint union of copies of the image of any homomorphism into it. -/
theorem exists_copies {G Γ : Type} [Group G] [Group Γ] (f : G →* Γ) {N : Subgroup G} [N.Normal] (kernel : N = f.ker) :
    ∃ (Copy : Type) (e : Copy × G ⧸ N ≃ Γ), ∀ c z (g : G), e (c, z * g) = e (c, z) * f g := by
  subst kernel
  let place (z : (Γ ⧸ f.range) × G ⧸ f.ker) : Γ := z.1.out * QuotientGroup.kerLift f z.2
  suffices bijective : place.Bijective from ⟨_, .ofBijective _ bijective, by simp [place, mul_assoc]⟩
  refine ⟨fun (c, z) (c', z') same => ?_, fun γ => ?_⟩
  · have coset (c) : ∀ z, (place (c, z) : Γ ⧸ f.range) = c := QuotientGroup.forall_mk.2 fun g => by simp [place]
    obtain rfl : c = c' := by rw [← coset c z, same, coset]
    exact Prod.ext rfl (QuotientGroup.kerLift_injective f (mul_left_cancel same))
  · obtain ⟨g, hg⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (γ : Γ ⧸ f.range))
    exact ⟨(γ, g), by simp [place, hg]⟩

/-- Send a walk to its position and its matrix. A step along a row multiplies the matrix by `u₁(t)`, and so moves it
along a line `g u₁(x)`. Likewise for the columns. -/
theorem Setting.exists_points {S : Setting} {Γ : Type} [Group Γ] (ρ : S.G →* Γ) {m : ℕ} (hm : 2 ≤ m)
    (kernel : ρ.ker = S.N m) :
    ∃ (Copy : Type) (point : Copy × S.G ⧸ S.N m ≃ S.F × S.F × Γ), ∀ c z, ∃ a b g g', ∀ t,
      point (c, z * S.u₁ t) = (a + t, b, g * ρ (S.u₁ (a + t))) ∧
      point (c, z * S.u₂ t) = (a, b + t, g' * ρ (S.u₂ (b + t))) := by
  obtain ⟨Copy, e, moves⟩ := exists_copies (S.position.prod ρ) (N := S.N m) <| by
    rw [MonoidHom.ker_prod, kernel]; exact (inf_of_le_right (N_le_H hm)).symm
  let point : Copy × S.G ⧸ S.N m ≃ S.F × S.F × Γ := e.trans (Equiv.prodAssoc S.F S.F Γ)
  refine ⟨Copy, point, fun c z => ?_⟩
  obtain ⟨a, b, w, start⟩ : ∃ a b w, e (c, z) = ((.ofAdd a, .ofAdd b), w) := ⟨_, _, _, rfl⟩
  have walk (g : S.G) : point (c, z * g) = (a + x g, b + y g, w * ρ g) :=
    congrArg (Equiv.prodAssoc S.F S.F Γ) ((moves c z g).trans (congrArg (· * _) start))
  exact ⟨a, b, w * (ρ (S.u₁ a))⁻¹, w * (ρ (S.u₂ b))⁻¹, by simp [walk, u₁_add, u₂_add, mul_assoc]⟩

end Lueck
