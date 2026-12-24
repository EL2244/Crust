import TwoWeak.Adaptive.Finite
import Shared.Quantum.Queries.PolynomialMethod

/-!
# The test of non-adaptivity, for ciphers

This is Section 2 for the symmetric group. The test is exact, an attacker who feeds an answer back in fails it, and an attacker
on the cascade passes it.
-/

noncomputable section
namespace TwoWeak
open Equiv Matrix Shared.Quantum
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The entries of the in-place oracle are the indicators of `π x = y`, so degree in the table is degree in these entries. -/
theorem hasDegree_of_degreeIn {d : ℕ} {f : Perm V → ℂ} (degree : DegreeIn (fun π : Perm V => ⇑π) d f) :
    HasDegree (inPlace V) d f := by
  classical
  have indicator (S : Finset V) (π₀ : Perm V) : HasDegree (inPlace V) S.card fun π => if ∀ x ∈ S, π x = π₀ x then 1 else 0 := by
    induction S using Finset.induction_on with
    | empty => exact (HasDegree.const _ 1).congr (by simp)
    | insert x S new ih =>
      rw [Finset.card_insert_of_notMem new]
      refine (ih.entry_mul (π₀ x) x).congr fun π => ?_
      change basisMap π (π₀ x) x * _ = _
      by_cases same : π x = π₀ x <;> simp [basisMap_apply, same, eq_comm (a := π₀ x)]
  refine Submodule.span_induction (p := fun f _ => HasDegree (inPlace V) d f) ?_ (.const d 0) (fun _ _ _ _ h h' => h.add h')
    (fun c _ _ h => h.const_mul c) degree.mem_span
  rintro _ ⟨S, π₀, small, rfl⟩
  exact ((indicator S π₀).mono small).congr fun _ => by congr

theorem non_adaptivity_is_a_symmetry : NonAdaptivityIsASymmetry := fun V _ _ _ _ _ _ _ D Q degree =>
  equivariant_iff_madeNonAdaptively (σ := inPlace V) (isSelfContained_of_basisMap fun _ => ⟨_, rfl⟩) fun i =>
    hasDegree_of_degreeIn ((D.degreeIn_state degree Q).apply i)

theorem feedback_fails_the_test : FeedbackFailsTheTest := by
  intro n large equivariant
  obtain ⟨c, d, hc, hd, distinct⟩ : ∃ c d : Block n, 0 ≠ c ∧ 0 ≠ d ∧ d ≠ c :=
    ⟨fun _ => true, fun i => i.val = 0, fun e => Bool.noConfusion (congrFun e ⟨0, by omega⟩),
      fun e => Bool.noConfusion (congrFun e ⟨0, by omega⟩), fun e => Bool.noConfusion (congrFun e ⟨1, large⟩)⟩
  -- She cannot tell the identity from the swap of `c` and `d`. Once the output `0` is relabelled to `c`, she can.
  obtain ⟨S, -, update⟩ := equivariant (swap 0 c)
  have first := update 1
  have second := update (swap c d)
  simp only [Perm.mul_apply, Perm.one_apply, swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne hc hd,
    swap_apply_of_ne_of_ne hd.symm distinct] at first second
  simpa [ket_def, hd] using congrFun (first.trans second.symm) (c, 0)

theorem attacks_on_the_cascade_pass_the_test : AttacksOnTheCascadePassTheTest := by
  intro V _ _ _ D Q φ
  -- When `π₁` is relabelled, so is the register that holds `π₂`.
  have passes : Equivariant φ := equivariant_iff.2 fun h π π' =>
    (Fintype.sum_equiv ((Equiv.mulLeft h).prodCongr (.refl _)) _ _ fun (π₂, z) => by simp [φ, uniformKet, mul_assoc]).symm
  have degree : StateHasDegree (inPlace V) Q φ := fun (π₂, z) =>
    ((jointlyEquivariant_cascade ((stateHasDegree_state (hasDegree_withInverse (inPlace V)) D Q).mono
      (Nat.one_mul Q).le)).degree₁ π₂ z).const_mul _
  exact ⟨passes, (equivariant_iff_madeNonAdaptively (isSelfContained_of_basisMap fun _ => ⟨_, rfl⟩) degree).1 passes⟩

end TwoWeak
