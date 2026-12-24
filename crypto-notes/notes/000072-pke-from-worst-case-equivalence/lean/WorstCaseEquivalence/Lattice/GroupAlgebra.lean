import WorstCaseEquivalence.Background.Actions
import Shared.LinearAlgebra.RankNormalForm

/-!
# The algebra that a permutation group spans

When the characteristic is zero or above `n`, this algebra is semisimple, and the trace of a projection is zero only if the
projection is.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix

variable {n : ℕ} {F R : Type} [Field F] [CommRing R] {G : Subgroup (Perm (Fin n))} {Γ : Finset (Perm (Fin n))}

/-! ## Over any ring -/

@[simp] theorem permMatrix_mul_inv (g : Perm (Fin n)) : permMatrix R g * permMatrix R g⁻¹ = 1 := by
  rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

@[simp] theorem permMatrix_inv_mul (g : Perm (Fin n)) : permMatrix R g⁻¹ * permMatrix R g = 1 := by
  rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem isOfFinOrder_permMatrix (g : Perm (Fin n)) : IsOfFinOrder (permMatrix R g) :=
  (permMatrixHom (n := Fin n) (R := R)).isOfFinOrder (isOfFinOrder_of_finite g)

theorem permMatrix_transpose (g : Perm (Fin n)) : (permMatrix R g)ᵀ = permMatrix R g⁻¹ := transpose_permMatrix g⁻¹

theorem permMatrix_map {S : Type} [CommRing S] (f : R →+* S) (g : Perm (Fin n)) : (permMatrix R g).map f = permMatrix S g :=
  PEquiv.map_toMatrix f _

namespace groupAlgebra
variable {X Y : Square R n}

theorem perm_mem {g : Perm (Fin n)} (hg : g ∈ G) : permMatrix R g ∈ groupAlgebra R G :=
  ⟨.of R G ⟨g, hg⟩, MonoidAlgebra.lift_of ..⟩

/-- A linear property holds on the algebra if it holds on `G`. -/
@[elab_as_elim] theorem induction {p : Square R n → Prop} (hX : X ∈ groupAlgebra R G) (perm : ∀ g ∈ G, p (permMatrix R g))
    (add : ∀ X Y, p X → p Y → p (X + Y)) (smul : ∀ (c : R) X, p X → p (c • X)) : p X := by
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hX
  clear hX
  induction x using MonoidAlgebra.induction_on with
  | of g => exact MonoidAlgebra.lift_of (R := R) ((permMatrixHom (R := R)).comp G.subtype) g ▸ perm g g.2
  | add x y hx hy => simpa only [map_add] using add _ _ hx hy
  | smul c x hx => simpa only [map_smul] using smul c _ hx

/-- A subspace that `G` preserves by multiplication on the right is preserved by the whole algebra. -/
theorem mul_mem_of_right {I : Submodule R (Square R n)} (hI : ∀ g ∈ G, X * permMatrix R g ∈ I) (hY : Y ∈ groupAlgebra R G) :
    X * Y ∈ I := by
  refine induction hY hI (fun Y Z hY hZ => ?_) fun c Y hY => ?_
  · rw [mul_add]; exact add_mem hY hZ
  · rw [Matrix.mul_smul]; exact I.smul_mem c hY

theorem transpose_mem (hX : X ∈ groupAlgebra R G) : Xᵀ ∈ groupAlgebra R G := by
  refine induction hX (fun g hg => ?_) (fun X Y hX hY => add_mem hX hY) fun c X hX => Subalgebra.smul_mem _ hX c
  rw [permMatrix_transpose]
  exact perm_mem (G.inv_mem hg)

/-- What commutes with `G` commutes with the algebra. -/
theorem commute (hY : ∀ g ∈ G, permMatrix R g * Y = Y * permMatrix R g) (hX : X ∈ groupAlgebra R G) : X * Y = Y * X := by
  refine induction hX hY (fun X Z hX hZ => ?_) fun c X hX => ?_
  · rw [add_mul, mul_add, hX, hZ]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hX]

/-- A change of the ring of coefficients. -/
theorem map_mem {S : Type} [CommRing S] (f : R →+* S) (hX : X ∈ groupAlgebra R G) : X.map f ∈ groupAlgebra S G := by
  refine induction hX (fun g hg => permMatrix_map f g ▸ perm_mem hg) (fun X Y hX hY => ?_) fun c X hX => ?_
  · rw [Matrix.map_add _ f.map_add]
    exact add_mem hX hY
  · rw [Matrix.map_smul' _ _ _ f.map_mul]
    exact Subalgebra.smul_mem _ hX _

end groupAlgebra

/-- A set that spans `G` over the integers spans its algebra over every ring. -/
theorem Spans.span_eq (h : Spans Γ G) :
    Submodule.span R (Set.range fun g : Γ => permMatrix R g.1) = (groupAlgebra R G).toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => groupAlgebra.perm_mem (h.subset _ g.2)))
    fun X (hX : X ∈ groupAlgebra R G) => ?_
  refine groupAlgebra.induction hX (fun g hg => ?_) (fun _ _ => add_mem) fun c _ => Submodule.smul_mem _ c
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℤ).1 (h.combination g hg)
  refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨fun h => c h, Matrix.ext fun i j => ?_⟩
  simpa [Matrix.sum_apply, permMatrix_apply, -zsmul_eq_mul] using congrArg (fun X : Square ℤ n => (X i j : R)) hc

theorem Spans.mem_iff (h : Spans Γ G) {X : Square R n} :
    X ∈ groupAlgebra R G ↔ ∃ c : Γ → R, ∑ g, c g • permMatrix R g.1 = X := by
  rw [← Subalgebra.mem_toSubmodule, ← h.span_eq, Submodule.mem_span_range_iff_exists_fun]

/-! ## Large characteristic -/

/-- The characteristic of `F` is zero or greater than `n`. -/
def CharAbove (F : Type) [Field F] (n : ℕ) : Prop := ∀ k : ℕ, 0 < k → k ≤ n → (k : F) ≠ 0

theorem charAbove_rat : CharAbove ℚ n := fun _ h _ => Nat.cast_ne_zero.2 h.ne'

theorem charAbove_of_lt {q : ℕ} [CharP F q] (h : n < q) : CharAbove F n := fun k pos le zero =>
  absurd (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff F q k).1 zero)) (by omega)

namespace CharAbove
variable (hF : CharAbove F n) {X P : Square F n}
include hF

theorem factorial_ne_zero : (n.factorial : F) ≠ 0 := by
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.2 fun k hk => hF _ k.succ_pos (Finset.mem_range.1 hk)

theorem card_ne_zero (G : Subgroup (Perm (Fin n))) : (Nat.card G : F) ≠ 0 := by
  obtain ⟨k, hk⟩ := G.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hk
  exact fun h => hF.factorial_ne_zero (by rw [hk, Nat.cast_mul, h, zero_mul])

/-- A projection with trace zero is zero, since its trace is its rank. -/
theorem eq_zero_of_trace_eq_zero (idem : P * P = P) (h : P.trace = 0) : P = 0 := by
  by_contra ne
  exact hF P.rank (Nat.pos_of_ne_zero (mt rank_eq_zero_iff.1 ne)) P.rank_le_width (trace_eq_rank_of_mul_self idem ▸ h)

/-- **Maschke's theorem** holds for the algebra, which is a quotient of the group ring. -/
theorem isSemisimpleRing (G : Subgroup (Perm (Fin n))) : IsSemisimpleRing (groupAlgebra F G) :=
  have : NeZero (Nat.card G : F) := ⟨hF.card_ne_zero G⟩
  let π := MonoidAlgebra.lift F (Square F n) G (permMatrixHom.comp G.subtype)
  π.rangeRestrict.toRingHom.isSemisimpleRing_of_surjective π.rangeRestrict_surjective

/-- So a right ideal of the algebra has a left identity. -/
theorem exists_left_identity {I : Submodule F (Square F n)} (le : I ≤ (groupAlgebra F G).toSubmodule)
    (ideal : ∀ X ∈ I, ∀ g ∈ G, X * permMatrix F g ∈ I) : ∃ P ∈ I, ∀ X ∈ I, P * X = X := by
  have := hF.isSemisimpleRing G
  let J : Ideal (groupAlgebra F G)ᵐᵒᵖ :=
    { carrier := {X | X.unop.1 ∈ I}
      zero_mem' := I.zero_mem
      add_mem' := I.add_mem
      smul_mem' := fun Y _ hX => groupAlgebra.mul_mem_of_right (ideal _ hX) Y.unop.2 }
  obtain ⟨P, idem, span⟩ := IsSemisimpleRing.ideal_eq_span_idempotent J
  refine ⟨P.unop, span.ge (Ideal.mem_span_singleton_self P), fun X hX => ?_⟩
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.1 (span.le (show .op ⟨X, le hX⟩ ∈ J from hX))
  have : Y * P * P = Y * P := by rw [mul_assoc, idem]
  rw [hY] at this
  exact congrArg (·.unop.1) this

/-- Every element of the algebra has a generalized inverse in the algebra. -/
theorem exists_mul_mul_eq (hX : X ∈ groupAlgebra F G) : ∃ Y ∈ groupAlgebra F G, X * Y * X = X := by
  obtain ⟨_, ⟨Y, hY, rfl⟩, h⟩ := hF.exists_left_identity (G := G) (I := (groupAlgebra F G).toSubmodule.map (.mulLeft F X))
    (by rintro _ ⟨Y, hY, rfl⟩; exact (groupAlgebra F G).mul_mem hX hY)
    (by rintro _ ⟨Y, hY, rfl⟩ g hg; exact ⟨_, (groupAlgebra F G).mul_mem hY (groupAlgebra.perm_mem hg), (mul_assoc ..).symm⟩)
  exact ⟨Y, hY, h X ⟨1, (groupAlgebra F G).one_mem, mul_one X⟩⟩

/-- The form `tr (X Y)` is nondegenerate on the algebra. -/
theorem eq_zero_of_forall_trace (hX : X ∈ groupAlgebra F G) (h : ∀ g ∈ G, (X * permMatrix F g).trace = 0) : X = 0 := by
  obtain ⟨Y, hY, eq⟩ := hF.exists_mul_mul_eq hX
  have trace : (X * Y).trace = 0 := by
    refine groupAlgebra.induction hY h (fun Y Z hY hZ => ?_) fun c Y hY => ?_
    · rw [mul_add, trace_add, hY, hZ, add_zero]
    · rw [Matrix.mul_smul, trace_smul, hY, smul_zero]
  rw [← eq, hF.eq_zero_of_trace_eq_zero (by rw [← mul_assoc, eq]) trace, zero_mul]

end CharAbove
end WorstCaseEquivalence
