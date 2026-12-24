import EKEM.Straight.Duals

/-! # Finding a codeword whose square is -1

If the dot product is not zero on a code, then some sum `u` of two generators has a nonzero square. Find such a sum `u'`
in the part of the code that is orthogonal to `u`, and try all combinations of the two. -/

noncomputable section
namespace EKEM
open Complexity Submodule

variable {N : ℕ}

/-- The codewords that are orthogonal to `u`. -/
def orthogonalTo (S : Code N) (u : Fin N → F) : Code N := S ⊓ LinearCode.dual (span F (Set.range fun _ : Fin 1 => u))

theorem mem_orthogonalTo {S : Code N} {u v : Fin N → F} : v ∈ orthogonalTo S u ↔ v ∈ S ∧ u ⬝ᵥ v = 0 := by
  refine and_congr_right fun _ => ⟨fun h => h u (subset_span ⟨0, rfl⟩), fun h c hc => ?_⟩
  obtain ⟨x, rfl⟩ := (mem_span_range_iff_exists_fun F).1 hc
  simp [h]

theorem straight_orthogonalTo (hN : N = 15922) :
    Straight (fun p : Code N × (Fin N → F) => orthogonalTo p.1 p.2) (2 ^ 54) :=
  ((Straight.free Prod.fst).inf (((Straight.free fun (p : Code N × (Fin N → F)) (_ : Fin 1) =>
    p.2).span).dual (by omega))
    (by add_up)).mono (by add_up [hN])

theorem dot_eq_zero_of_squares {u v : Fin N → F} (h : (u + v) ⬝ᵥ (u + v) = 0) (hu : (u + u) ⬝ᵥ (u + u) = 0)
    (hv : (v + v) ⬝ᵥ (v + v) = 0) : u ⬝ᵥ v = 0 := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u] at h hu hv
  refine mul_left_cancel₀ (show (8 : F) ≠ 0 by decide) ?_
  linear_combination 4 * h - hu - hv

theorem le_dual_of_generators {S : Code N} (h : ∀ i j, generators S i ⬝ᵥ generators S j = 0) : S ≤ S.dual :=
  (span_generators S).ge.trans (span_le.2 (Set.range_subset_iff.2 fun j => mem_dual_iff_generators.2 fun i => h i j))

theorem exists_anisotropic (hN : N = 15922) : ∃ f : Code N → Fin N → F, Straight f (2 ^ 64) ∧
    ∀ S, f S ∈ S ∧ (f S ⬝ᵥ f S = 0 → ∀ v ∈ S, v ⬝ᵥ v = 0) := by
  have : Nonempty (Fin (dim (Fin N → F))) := ⟨⟨0, by add_up⟩⟩
  have rows := (Straight.free fun S : Code N => S).generators
  have v := Straight.free fun p : Code N × (Fin N → F) => p.2
  obtain ⟨f, cost, spec⟩ := exists_search (v := fun (S : Code N) (p : Fin _ × Fin _) => generators S p.1 +
    generators S p.2)
    (fun _ v => ¬ v ⬝ᵥ v = 0) (fun p => (rows.then_free (· p.1)).add (rows.then_free (· p.2)))
    ((v.dot v).eq (.const 0)).not
  refine ⟨f, cost.mono (by add_up [hN]), fun S => ?_⟩
  obtain ⟨⟨p, eq⟩, best⟩ := spec S
  refine ⟨by rw [eq]; exact S.add_mem (generators_mem S p.1) (generators_mem S p.2), fun zero v hv => ?_⟩
  have sums (i j) : (generators S i + generators S j) ⬝ᵥ (generators S i + generators S j) = 0 :=
    by_contra fun h => best (i, j) h zero
  exact le_dual_of_generators (fun i j => dot_eq_zero_of_squares (sums i j) (sums i i) (sums j j)) hv v hv

open Polynomial in
theorem exists_combination {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ x y : F, x * x * a + y * y * b = -1 := by
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (degree_C_mul_X_pow 2 ha)
    (degree_quadratic (b := 0) (c := 1) hb) (by rw [ZMod.card])
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
  exact ⟨x, y, by linear_combination h⟩

theorem exists_finder (hN : N = 15922) : ∃ f : Code N → Fin N → F, Straight f (2 ^ 66) ∧
    ∀ S, f S ∈ S ∧ ∀ v ∈ S, v ⬝ᵥ v = -1 → f S ⬝ᵥ f S = -1 := by
  obtain ⟨u, hu, anisotropic⟩ := exists_anisotropic hN
  have v := Straight.free fun p : ((Fin N → F) × (Fin N → F)) × (Fin N → F) => p.2
  have combination (c : F × F) := (Straight.free fun p : (Fin N → F) × (Fin N → F) => p).linear
    (fun p => c.1 • p.1 + c.2 • p.2) (c.1 • LinearMap.fst F (Fin N → F) (Fin N → F) +
      c.2 • LinearMap.snd F _ _).isLinear
  obtain ⟨f, hf, spec⟩ := exists_search (v := fun (p : (Fin N → F) × (Fin N → F)) (c : F × F) => c.1 • p.1 + c.2 • p.2)
    (fun _ v => v ⬝ᵥ v = -1) combination ((v.dot v).eq (.const (-1)))
  have two := hu.pair (hu.comp (hu.bind (straight_orthogonalTo hN)))
  dsimp only at two
  refine ⟨_, (hf.comp two).mono (by add_up [hN, card_F]), fun S => ?_⟩
  obtain ⟨mem, flat⟩ := anisotropic S
  obtain ⟨mem', flat'⟩ := anisotropic (orthogonalTo S (u S))
  obtain ⟨⟨c, eq⟩, best⟩ := spec (u S, u (orthogonalTo S (u S)))
  generalize u (orthogonalTo S (u S)) = b at *
  generalize u S = a at *
  obtain ⟨mem', perp⟩ := mem_orthogonalTo.1 mem'
  refine ⟨by rw [eq]; exact S.add_mem (S.smul_mem _ mem) (S.smul_mem _ mem'), fun v hv square => ?_⟩
  have ha : a ⬝ᵥ a ≠ 0 := fun zero => by simp [flat zero v hv] at square
  obtain ⟨x, y, h⟩ : ∃ x y : F, x * x * (a ⬝ᵥ a) + y * y * (b ⬝ᵥ b) = -1 := by
    by_cases hb : b ⬝ᵥ b = 0
    · obtain ⟨x, hx⟩ : ∃ x, a ⬝ᵥ v = x * (a ⬝ᵥ a) := ⟨_, (div_mul_cancel₀ _ ha).symm⟩
      have := flat' hb (v - x • a) (mem_orthogonalTo.2 ⟨sub_mem hv (smul_mem _ _ mem), by simp [hx]⟩)
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v a, hx,
        square] at this
      exact ⟨x, 0, by linear_combination -this⟩
    · exact exists_combination ha hb
  refine best (x, y) ?_
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm b a, perp]
  linear_combination h

end EKEM
