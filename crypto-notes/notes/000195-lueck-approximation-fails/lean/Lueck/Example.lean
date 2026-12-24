import Lueck.Example.Etale
import Lueck.Example.Grid
import Lueck.Example.LangCover
import Lueck.Example.Ring
import Lueck.Example.Surface
import Lueck.Example.Tower
import Lueck.Statements

/-!
# Section 2: the example with 64 rows and 64 columns, and its surfaces

The folder `Example` proves everything for every `h`. Here we put `h = 8` in the counts.
-/

namespace Lueck

open Setting

theorem grid_example : GridExample := by
  intro S h
  have free := S.nonempty_mulEquiv_freeGroup
  rw [q, h] at free
  exact ⟨by simp [card_F, h], by simp [card_F, d, h], free, by rw [nullity_top, d, h]⟩

theorem ring_example : RingExample := by
  classical
  intro S h A half zero n pos
  have : NeZero n := ⟨pos.ne'⟩
  have other : Aᶜ.card = 32 := by simp [Finset.card_compl, card_F, h, half]
  have inside : S.d < A.card := by simp [d, h, half]
  have outside : S.d < Aᶜ.card := by simp [d, h, other]
  obtain ⟨turns, values⟩ := exists_hom (fun a b => Multiplicative.ofAdd (if a ∈ A ∧ b ∈ A then (1 : ZMod n) else 0))
    (by rintro a b (rfl | rfl) <;> simp [zero])
  have counts (a b : S.F) : (turns (S.γ a b)).toAdd = if a ∈ A ∧ b ∈ A then 1 else 0 := values a b
  refine ⟨turns, counts, index_ring counts inside, ?_, fun N _ _ le => ?_⟩
  · simpa [other, Subgroup.relIndex_eq_one.2 le_rfl] using nullity_le_block counts inside outside turns.ker
  · simpa [other] using normalizedNullity_le_of_ring counts inside outside N le

theorem surface_covers_plane : SurfaceCoversPlane := by
  intro S K _ _ _
  have card : Fintype.card S.F = S.q := S.card_F
  have large : 1 < S.q := card ▸ Fintype.one_lt_card
  have divides : S.p ∣ S.q := card ▸ (CharP.cast_eq_zero_iff S.F S.p _).1 (FiniteField.cast_card_eq_zero S.F)
  exact artinSchreier_covers large ((CharP.cast_eq_zero_iff _ S.p _).2 divides)
    (irreducible_surface (K := K) large (Nat.pos_of_ne_zero S.h_ne_zero))

theorem surface_splits : SurfaceSplits := by
  intro S h K _ _ ι
  let _ := ι.toAlgebra
  have card : Fintype.card S.F = 64 := by simp [card_F, h]
  have fixed (c : S.F) : ι c ^ 64 = ι c := by rw [← map_pow, ← card, FiniteField.pow_card]
  refine ⟨fun x y => card_fibre S.F card _, fun x b => ?_, fun a y => fibre_eq_range S.F card ?_⟩
  · exact (fibre_eq_range S.F card (w₀ := 0) (by simp [fixed])).trans (congrArg _ (funext fun c => add_zero _))
  · rw [mul_pow, ← map_pow, fixed, mul_sub]

theorem surface_example : SurfaceExample := by
  intro S h
  obtain ⟨e, coordinates⟩ := S.exists_coordinates
  refine ⟨⟨e.symm, fun a b c t => ?_⟩, by simp [relIndex_N_three, q, h],
    by simpa [h] using le_finrank_solutions_three (S := S)⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm (a, b, c))
  have values : x g = a ∧ y g = b ∧ w g = c := by simpa [e.eq_symm_apply, coordinates] using hg
  simp only [← hg, ← QuotientGroup.mk_mul, e.eq_symm_apply, coordinates]
  simp [values, h]

theorem lang_surfaces_cover_plane : LangSurfacesCoverPlane := by
  intro S n E₁ E₂ square₁ square₂ K _ _ Plane
  have unit {E : Matrix (Fin n) (Fin n) S.F} (square : E * E = 0) (t : Plane) :
      IsUnit (1 + t • E.map (algebraMap S.F Plane)) :=
    (IsNilpotent.smul ⟨2, by simp [sq, ← Matrix.map_mul, square]⟩ t).isUnit_one_add
  refine ⟨nontrivial_away_det (pow_ne_zero 2 S.h_ne_zero) (MvPolynomial.constantCoeff : Plane →+* K) ?_,
    lang_covers (R := Plane) S.F S.card_F ((unit square₁ _).mul (unit square₂ _))⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, apply_ite, q, S.h_ne_zero]

theorem lang_surfaces_split : LangSurfacesSplit := by
  intro S n E₁ E₂ square₁ square₂ K _ _ ι u₁ u₂ above
  let u : Step S.p S.F (Fin n) := ⟨E₁, S.h, square₁, S.h_eq_pow⟩
  let v : Step S.p S.F (Fin n) := ⟨E₂, 1, square₂, 0, rfl⟩
  let _ := ι.toAlgebra
  have := charP_of_injective_algebraMap (algebraMap S.F K).injective S.p
  have rows : u₁ = u.eval := rfl
  have columns : u₂ = v.eval := funext fun y => by rw [Step.eval, pow_one]; rfl
  have lang (x y : K) :
      above x y = langFibre S.F (u.eval (x - x ^ Fintype.card S.F) * v.eval (y - y ^ Fintype.card S.F)) := by
    simp only [above, rows, columns, q, ← card_F]; rfl
  simp only [lang, rows, columns, show ι = algebraMap S.F K from rfl, Step.eval_grid, mul_one, one_mul]
  exact ⟨fun x y => card_langFibre S.F ((u.isUnit_eval _).mul (v.isUnit_eval _)), fun x _ => u.langFibre_eval x,
    fun _ y => v.langFibre_eval y⟩

theorem tower_lies_on_surfaces : TowerLiesOnSurfaces := by
  intro S m hm
  obtain ⟨ρ, u, v, kernel, hu, hv, ρ_u₁, ρ_u₂⟩ := exists_representation (S := S) m
  have kernel : ρ.toHomUnits.ker = S.N m := ρ.ker_toHomUnits.trans kernel.symm
  exact ⟨ρ.toHomUnits, u.E, v.E, kernel, u.E_sq, v.E_sq, by simp [ρ_u₁, ρ_u₂, Step.eval, hu, hv],
    exists_points _ hm kernel⟩

end Lueck
