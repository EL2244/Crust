import WorstCaseEquivalence.Background.Traces
import WorstCaseEquivalence.Lattice.GroupAlgebra
import WorstCaseEquivalence.Lattice.Notions

/-!
# The center of a component is a field

Over the rationals this is the field `ℚ(χ)` of Section 7.1. Every space on which the center acts is a vector space over it, so a
central element has proportional traces on all of them. This one fact takes the place of complex characters.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Module

variable {n : ℕ} {F : Type} [Field F] {G : Subgroup (Perm (Fin n))} {E X z z' : Square F n}

namespace IsCentral

theorem commute (hz : IsCentral G z) (hX : X ∈ groupAlgebra F G) : X * z = z * X := groupAlgebra.commute hz.comm hX

protected theorem zero : IsCentral G (0 : Square F n) := ⟨zero_mem _, by simp⟩
protected theorem one : IsCentral G (1 : Square F n) := ⟨one_mem _, by simp⟩

protected theorem add (h : IsCentral G z) (h' : IsCentral G z') : IsCentral G (z + z') :=
  ⟨add_mem h.mem h'.mem, fun g hg => by rw [mul_add, add_mul, h.comm g hg, h'.comm g hg]⟩

protected theorem sub (h : IsCentral G z) (h' : IsCentral G z') : IsCentral G (z - z') :=
  ⟨sub_mem h.mem h'.mem, fun g hg => by rw [mul_sub, sub_mul, h.comm g hg, h'.comm g hg]⟩

protected theorem smul (h : IsCentral G z) (c : F) : IsCentral G (c • z) :=
  ⟨Subalgebra.smul_mem _ h.mem c, fun g hg => by rw [Matrix.mul_smul, Matrix.smul_mul, h.comm g hg]⟩

protected theorem mul (h : IsCentral G z) (h' : IsCentral G z') : IsCentral G (z * z') :=
  ⟨mul_mem h.mem h'.mem, fun g hg => by rw [← mul_assoc, h.comm g hg, mul_assoc, h'.comm g hg, mul_assoc]⟩

protected theorem transpose (h : IsCentral G z) : IsCentral G zᵀ :=
  ⟨groupAlgebra.transpose_mem h.mem, fun g hg => by
    simpa only [transpose_mul, permMatrix_transpose, inv_inv] using (congrArg Matrix.transpose (h.comm _ (G.inv_mem hg))).symm⟩

/-- The center has no nilpotents. -/
theorem eq_zero_of_mul_self (hF : CharAbove F n) (hz : IsCentral G z) (h : z * z = 0) : z = 0 :=
  hF.eq_zero_of_forall_trace hz.mem fun g hg => trace_eq_zero_of_mul_self_eq_zero <| by
    rw [mul_assoc, ← mul_assoc _ z, hz.comm g hg, ← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]

/-- Every central idempotent is an orthogonal sum of components. -/
theorem idempotent_induction {p : Square F n → Prop} (zero : p 0) (component : ∀ E, IsComponent G E → p E)
    (add : ∀ E E', IsCentral G E → IsCentral G E' → E * E = E → E' * E' = E' → E * E' = 0 → p E → p E' → p (E + E'))
    (hE : IsCentral G E) (idem : E * E = E) : p E := by
  induction h : E.rank using Nat.strong_induction_on generalizing E with | _ r ih => ?_
  subst h
  have part {E'} (hE' : IsCentral G E') (idem' : E' * E' = E') (le : E * E' = E') (ne : E' ≠ E) : p E' := by
    refine ih _ (lt_of_not_ge fun ge => ne ?_) hE' idem' rfl
    have range : LinearMap.range E'.mulVecLin = LinearMap.range E.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x, rfl⟩; exact ⟨E' *ᵥ x, by simp [le]⟩) ge
    refine ext_of_mulVec_single fun i => ?_
    obtain ⟨y, hy⟩ := range.ge ⟨Pi.single i 1, rfl⟩
    have fixed := congrArg (E' *ᵥ ·) hy
    simp only [mulVecLin_apply, mulVec_mulVec, idem', hE.commute hE'.mem, le] at fixed hy
    rw [← fixed, hy]
  by_cases primitive : ∀ E', IsCentral G E' → E' * E' = E' → E * E' = E' → E' = 0 ∨ E' = E
  · by_cases h : E = 0
    · rwa [h]
    · exact component E ⟨hE, idem, h, primitive⟩
  push Not at primitive
  obtain ⟨E', hE', idem', le, ne_zero, ne⟩ := primitive
  have le' : E' * E = E' := (hE.commute hE'.mem).trans le
  have idem'' : (E - E') * (E - E') = E - E' := by simp [mul_sub, sub_mul, idem, idem', le, le']
  simpa using add E' (E - E') hE' (hE.sub hE') idem' idem'' (by simp [mul_sub, le', idem']) (part hE' idem' le ne)
    (part (hE.sub hE') idem'' (by rw [mul_sub, idem, le]) (by simpa using ne_zero))

end IsCentral

variable (G) in
/-- The center of the component `E`. -/
def centerOf (E : Square F n) : Submodule F (Square F n) where
  carrier := {z | IsCentral G z ∧ E * z = z}
  zero_mem' := ⟨.zero, mul_zero E⟩
  add_mem' h h' := ⟨h.1.add h'.1, by rw [mul_add, h.2, h'.2]⟩
  smul_mem' c _ h := ⟨h.1.smul c, by rw [Matrix.mul_smul, h.2]⟩

theorem IsCentral.mul_mem_centerOf (hz : IsCentral G z) (h : z' ∈ centerOf G E) : z * z' ∈ centerOf G E :=
  ⟨hz.mul h.1, by rw [h.1.commute hz.mem, ← mul_assoc, h.2]⟩

/-- A commutative algebra of finite dimension and without nilpotents is a product of fields. So a maximal ideal annihilates each
of its primitive idempotents. -/
private theorem exists_maximal_ideal_of_primitive (F : Type) [Field F] {Z : Type} [CommRing Z] [Algebra F Z] [Module.Finite F Z]
    [IsReduced Z] {ε : Z} (idem : IsIdempotentElem ε) (ne : ε ≠ 0) (primitive : ∀ f, f * f = f → ε * f = f → f = 0 ∨ f = ε) :
    ∃ 𝔪 : Ideal Z, 𝔪.IsMaximal ∧ ∀ y ∈ 𝔪, y * ε = 0 := by
  have := IsArtinianRing.of_finite F Z
  have := IsArtinianRing.isSemisimpleRing_of_isReduced Z
  obtain ⟨𝔪, maximal, mem⟩ := exists_max_ideal_of_mem_nonunits fun unit : IsUnit (1 - ε) =>
    ne (unit.mul_right_eq_zero.1 idem.one_sub_mul_self)
  obtain ⟨f, idem', rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent 𝔪
  rcases primitive _ (idem'.mul idem) (by rw [mul_left_comm, idem]) with h | h
  · refine ⟨_, maximal, fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [mul_assoc, h, mul_zero]
  · refine (maximal.ne_top ((Ideal.eq_top_iff_one _).2 ?_)).elim
    exact sub_add_cancel 1 ε ▸ add_mem mem (Ideal.mem_span_singleton.2 ⟨ε, h.symm⟩)

variable (F G) in
/-- The center of the whole algebra. -/
def groupCenter : Subalgebra F (Square F n) where
  carrier := {z | IsCentral G z}
  add_mem' := IsCentral.add
  mul_mem' := IsCentral.mul
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, fun _ _ => (Algebra.commutes c _).symm⟩

instance : CommRing (groupCenter F G) where
  mul_comm y z := Subtype.ext (IsCentral.commute z.2 (IsCentral.mem y.2))

namespace IsComponent
variable (hF : CharAbove F n) (hE : IsComponent G E)
include hE

theorem mem_centerOf : E ∈ centerOf G E := ⟨hE.toIsCentral, hE.idem⟩

include hF

theorem trace_ne_zero : E.trace ≠ 0 := fun h => hE.ne_zero (hF.eq_zero_of_trace_eq_zero hE.idem h)

/-- **The center of a component is a field:** the center of the algebra acts on it through the quotient by a maximal ideal. -/
theorem exists_maximal_ideal : ∃ 𝔪 : Ideal (groupCenter F G), 𝔪.IsMaximal ∧ ∀ y ∈ 𝔪, y.1 * E = 0 := by
  have : IsReduced (groupCenter F G) := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun y h =>
    Subtype.ext (IsCentral.eq_zero_of_mul_self hF y.2 (congrArg Subtype.val ((sq y).symm.trans h)))
  obtain ⟨𝔪, maximal, kills⟩ := exists_maximal_ideal_of_primitive F (Z := groupCenter F G) (ε := ⟨E, hE.toIsCentral⟩)
    (Subtype.ext hE.idem) (fun h => hE.ne_zero (congrArg Subtype.val h)) fun f idem le =>
      (hE.primitive f.1 f.2 (congrArg Subtype.val idem) (congrArg Subtype.val le)).imp Subtype.ext Subtype.ext
  exact ⟨𝔪, maximal, fun y hy => congrArg Subtype.val (kills y hy)⟩

/-- So a space `U` on which it acts is a sum of `k` copies of that field. Both the dimension of `U` and the trace of `z` on it are
`k` times those of the field. -/
private theorem exists_unit_trace (hz : IsCentral G z) : ∃ f τ : F, ∀ (U : Submodule F (Square F n)) (φ : Operator F n),
    (∀ X ∈ U, E * X = X) → (∀ y, IsCentral G y → ∀ X ∈ U, y * X ∈ U) → (∀ X, φ X ∈ U) → (∀ X ∈ U, φ X = z * X) →
      ∃ k : F, finrank F U = k * f ∧ LinearMap.trace F _ φ = k * τ := by
  obtain ⟨𝔪, maximal, kills⟩ := hE.exists_maximal_ideal hF
  obtain ⟨f, τ, h⟩ := exists_multiplicities (Z := groupCenter F G) (groupCenter F G).val 𝔪 ⟨z, hz⟩
  refine ⟨f, τ, fun U φ unit stable => h U φ (fun y => stable y.1 y.2) fun y hy X hX => ?_⟩
  rw [Subalgebra.val_apply, ← unit X hX, ← mul_assoc, kills y hy, zero_mul]

theorem trace_one_ne_zero : (1 : Square F n).trace ≠ 0 := fun h =>
  hE.ne_zero (by rw [← mul_one E, hF.eq_zero_of_trace_eq_zero (mul_one 1) h, mul_zero])

/-- **Traces are proportional.** If the center of `E` acts on `U`, then the trace of a central `z` on `U`, divided by the
dimension, is the same as on the image of `E`. The operator `φ` is `z` after any projection onto `U`. -/
theorem trace_proportional (hz : IsCentral G z) {U : Submodule F (Square F n)} {φ : Operator F n} (unit : ∀ X ∈ U, E * X = X)
    (stable : ∀ y, IsCentral G y → ∀ X ∈ U, y * X ∈ U) (range : ∀ X, φ X ∈ U) (action : ∀ X ∈ U, φ X = z * X) :
    LinearMap.trace F _ φ * E.trace = finrank F U * (z * E).trace := by
  obtain ⟨f, τ, h⟩ := hE.exists_unit_trace hF hz
  obtain ⟨k, dimension, trace⟩ := h U φ unit stable range action
  have unit₀ : ∀ X ∈ LinearMap.range (LinearMap.mulLeft F E), E * X = X := by
    rintro _ ⟨X, rfl⟩
    exact (mul_assoc ..).symm.trans (congrArg (· * X) hE.idem)
  have stable₀ (y) (hy : IsCentral G y) (X) : y * (E * X) ∈ LinearMap.range (LinearMap.mulLeft F E) :=
    ⟨y * X, by simp [← mul_assoc, hE.commute hy.mem]⟩
  obtain ⟨k₀, dimension₀, trace₀⟩ := h _ (sandwich (z * E) 1) unit₀ (by rintro y hy _ ⟨X, rfl⟩; exact stable₀ y hy X)
    (fun X => by simpa [mul_assoc] using stable₀ z hz X) fun X hX => by simp [mul_assoc, unit₀ X hX]
  have rank := trace_of_projection (U := LinearMap.range (LinearMap.mulLeft F E)) (φ := sandwich E 1) (c := 1)
    (fun X => ⟨X, by simp⟩) fun X hX => by simp [unit₀ X hX]
  rw [trace_sandwich] at trace₀ rank
  rw [trace, dimension]
  refine mul_right_cancel₀ (hE.trace_one_ne_zero hF) ?_
  linear_combination k * τ * rank + k * τ * dimension₀ - k * f * trace₀

end IsComponent
end WorstCaseEquivalence
