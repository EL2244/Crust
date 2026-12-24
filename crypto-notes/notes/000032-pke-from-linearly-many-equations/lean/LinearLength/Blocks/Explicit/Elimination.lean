import LinearLength.Background.Computed
import Shared.Algebra.Codes.Dual
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# A basis of the multipliers is found by Gaussian elimination

A Tanner code is the kernel of the matrix of all its local parity checks. Around each vertex there is only a constant
number of those.
-/

noncomputable section

namespace LinearLength
open Complexity LinearCode Matrix Module
open Tanner (tannerCode)

universe u

variable {F I : Type} [Field F] [Fintype I]

section
variable {V E : Type} [Fintype E] (around : V → I → E) (L : V → LinearCode F I)

open Classical in
/-- There is a row for each vertex `v` and each parity check `w` of its local code. The other rows are zero. -/
def localChecks : Matrix (V × (I → F)) E F :=
  .of fun p x => if p.2 ∈ (L p.1).dual then ∑ t, if around p.1 t = x then p.2 t else 0 else 0

theorem ofParityCheck_localChecks : ofParityCheck (localChecks around L) = tannerCode around L := by
  classical
  ext β
  have row (v w) : (localChecks around L *ᵥ β) (v, w) = 0 ↔ w ∈ (L v).dual → w ⬝ᵥ (fun t => β (around v t)) = 0 := by
    by_cases check : w ∈ (L v).dual
    · simp [localChecks, mulVec, dotProduct, check, Finset.sum_mul, Finset.sum_comm (γ := E)]
    · simp [localChecks, mulVec, dotProduct, check]
  simp only [mem_ofParityCheck, funext_iff, Prod.forall, Pi.zero_apply, row]
  exact forall_congr' fun v => SetLike.ext_iff.1 (L v).dual_dual _

end

variable [Fintype F] [Coded F] {α : Type u} {e : α → Tree} {V E : α → Type} [∀ a, Fintype (V a)] [∀ a, Coded (V a)]
  [∀ a, Fintype (E a)] [∀ a, Coded (E a)]

/-- Generators of a code are computed from its parity checks. -/
theorem exists_ptime_generators {A : ∀ a, Matrix (V a) (E a) F} (positions : Listed e E) (checks : PTime e A) :
    ∃ G : ∀ a, E a → E a → F, PTime e G ∧ ∀ a, Submodule.span F (Set.range (G a)) = ofParityCheck (A a) := by
  classical
  have kernel := checks.kernelProjection (.const F) positions
  refine ⟨fun a => (kernelProjection (A a))ᵀ, kernel.transpose positions, fun a => ?_⟩
  ext β
  refine mem_ofGenerator.trans ?_
  simp only [vecMul_transpose, mem_ofParityCheck]
  constructor
  · rintro ⟨x, rfl⟩
    rw [mulVec_mulVec, mul_kernelProjection, zero_mulVec]
  · exact fun zero => ⟨β, kernelProjection_mulVec _ zero⟩

/-- Generators of a Tanner code are computed from its graph and a test for its local codes. -/
theorem exists_ptime_generators_tannerCode [Coded I] {around : ∀ a, V a → I → E a} {L : ∀ a, V a → LinearCode F I}
    (positions : Listed e E) (graph : PTime e around)
    (test : PDec (ext e fun a => V a × (I → F)) fun p => p.2.2 ∈ (L p.1 p.2.1).dual) :
    ∃ G : ∀ a, E a → E a → F, PTime e G ∧ ∀ a, Submodule.span F (Set.range (G a)) = tannerCode (around a) (L a) := by
  classical
  have vertices := graph.listed
  simp only [← ofParityCheck_localChecks]
  exact exists_ptime_generators positions (by unfold localChecks; ptime)

/-- A basis is chosen among the generators. -/
theorem exists_ptime_basis {G : ∀ a, V a → E a → F} (generators : PTime e G) {T : ∀ a, LinearCode F (E a)}
    (spans : ∀ a, Submodule.span F (Set.range (G a)) = T a) :
    ∃ basis : ∀ a, Basis (Fin (T a).dim) F (T a), PTime e fun a j => basis a j := by
  obtain ⟨S, chosen, good⟩ := generators.exists_independent_spanning (PField.const F)
  have spanning (a) : Submodule.span F (Set.range fun j : S a => G a j) = T a := by
    rw [← spans, ← (good a).2, Set.image_eq_range]
    rfl
  let basis (a) : Basis (S a) F (T a) := (Basis.span (good a).1).map (.ofEq _ _ (spanning a))
  -- It remains to number the chosen generators.
  have size (a) : (T a).dim = Nat.card (S a) := finrank_eq_nat_card_basis (basis a)
  have numbers : Listed e fun a => Fin (T a).dim := .fin ((PTime.natCard (.coeFinset chosen)).congr size)
  obtain ⟨index, numbered⟩ := numbers.exists_equiv (.coeFinset chosen) fun a => (Nat.card_fin _).trans (size a)
  have vectors : PTime e fun a j => ((basis a).reindex (index a).symm j).val :=
    .congr (f := fun a j => G a (index a j)) (by ptime) fun a => funext fun j => by
      rw [Basis.reindex_apply]
      exact Basis.coe_span_apply (good a).1 (index a j)
  exact ⟨fun a => (basis a).reindex (index a).symm, .lam numbers (vectors.unlam :)⟩

end LinearLength
