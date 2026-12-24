import QuantumEntropy.Systems.Operators

/-!
# Products of operators on disjoint sets of systems, and gentle operators
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]

/-! ## Gentle operators -/

/-- `F` is a contraction that moves `Ω` by at most `e`. -/
structure Gentle (Ω : Ket (Config d)) (F : Op (Config d)) (e : ℝ) : Prop where
  small : F.opNorm ≤ 1
  near : ‖F *ᵥ Ω - Ω‖₂ ≤ e

section
variable {Ω : Ket (Config d)} {F G : Op (Config d)} {e e' : ℝ}

theorem gentle_one : Gentle Ω 1 0 := ⟨opNorm_one_le, by simp⟩

theorem Gentle.nonneg (h : Gentle Ω F e) : 0 ≤ e := (norm₂_nonneg _).trans h.near

theorem Gentle.mono (h : Gentle Ω F e) (le : e ≤ e') : Gentle Ω F e' := ⟨h.small, h.near.trans le⟩

theorem Gentle.norm_le_one (h : Gentle Ω F e) (unit : IsState Ω) : ‖F *ᵥ Ω‖₂ ≤ 1 :=
  (opNorm_le_one_iff.1 h.small Ω).trans unit.norm₂_eq.le

/-- Equation (4.6): the errors add up. -/
theorem Gentle.mul (hF : Gentle Ω F e) (hG : Gentle Ω G e') : Gentle Ω (F * G) (e' + e) := by
  refine ⟨opNorm_mul_le_one hF.small hG.small, (norm₂_triangle _ (F *ᵥ Ω) _).trans (add_le_add ?_ hF.near)⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (opNorm_le_one_iff.1 hF.small _).trans hG.near

end

/-! ## Tensor products -/

variable {ι : Type} [DecidableEq ι] {P Q : Finset ι} {F : ι → Op (Config d)} {T : ι → Finset α}

/-- The product of the operators `F i` for `i` in `P`. When they act on disjoint sets, this is their tensor product.
Unlike `Finset.noncommProd`, it carries no proof that they commute, so `P` can be rewritten freely. -/
def tensorOver (P : Finset ι) (F : ι → Op (Config d)) : Op (Config d) := (P.toList.map F).prod

theorem tensorOver_empty : tensorOver ∅ F = 1 := by simp [tensorOver]

theorem tensorOver_singleton (i : ι) : tensorOver {i} F = F i := by simp [tensorOver]

/-- The operators `F i`, for `i` in `P`, act on the disjoint sets `T i`. -/
structure OnDisjoint (P : Finset ι) (F : ι → Op (Config d)) (T : ι → Finset α) : Prop where
  each : ∀ i ∈ P, ActsOn (F i) (T i)
  apart : (P : Set ι).PairwiseDisjoint T

namespace OnDisjoint

theorem subset (h : OnDisjoint P F T) (sub : Q ⊆ P) : OnDisjoint Q F T :=
  ⟨fun i hi => h.each i (sub hi), h.apart.subset (coe_subset.2 sub)⟩

theorem tensorOver_insert {i : ι} (h : OnDisjoint (insert i P) F T) (new : i ∉ P) :
    tensorOver (insert i P) F = F i * tensorOver P F := by
  refine ((toList_insert new).map F).prod_eq' (List.pairwise_map.2 ((nodup_toList _).imp_of_mem fun hj hk ne => ?_))
  rw [mem_toList] at hj hk
  exact (h.each _ hj).commute (h.each _ hk) (h.apart hj hk ne)

theorem actsOn (h : OnDisjoint P F T) : ActsOn (tensorOver P F) (P.biUnion T) := by
  induction P using Finset.induction_on with
  | empty => rw [tensorOver_empty]; exact actsOn_one _
  | insert i P new ih =>
    rw [h.tensorOver_insert new, biUnion_insert]
    exact ((h.each i (mem_insert_self i P)).mono subset_union_left).mul
      ((ih (h.subset (subset_insert i P))).mono subset_union_right)

/-- Induction on the factors of a tensor product. -/
theorem induction (h : OnDisjoint P F T) (motive : Finset ι → Op (Config d) → Prop) (one : motive ∅ 1)
    (mul : ∀ i ∈ P, ∀ Q ⊆ P, i ∉ Q → ∀ G, ActsOn G (Q.biUnion T) → Disjoint (T i) (Q.biUnion T) → motive Q G →
      motive (insert i Q) (F i * G)) : motive P (tensorOver P F) := by
  suffices ∀ Q ⊆ P, motive Q (tensorOver Q F) from this P subset_rfl
  intro Q sub
  induction Q using Finset.induction_on with
  | empty => rwa [tensorOver_empty]
  | insert i Q new ih =>
    obtain ⟨hi, hQ⟩ := insert_subset_iff.1 sub
    rw [(h.subset sub).tensorOver_insert new]
    exact mul i hi Q hQ new _ (h.subset hQ).actsOn
      ((disjoint_biUnion_right _ _ _).2 fun j hj => h.apart hi (hQ hj) fun e => new (e ▸ hj)) (ih hQ)

theorem split (h : OnDisjoint P F T) (sub : Q ⊆ P) : tensorOver P F = tensorOver Q F * tensorOver (P \ Q) F := by
  refine (h.subset sub).induction (fun Q G => tensorOver P F = G * tensorOver (P \ Q) F) (by simp) ?_
  intro i hi R _ new G hG apart ih
  have rest : P \ R = insert i (P \ insert i R) := by sets
  rw [ih, (h.each i (sub hi)).commute hG apart, Matrix.mul_assoc, rest,
    (h.subset (rest ▸ sdiff_subset)).tensorOver_insert (by simp)]

theorem gentle (h : OnDisjoint P F T) {Ω : Ket (Config d)} {e : ℝ} (each : ∀ i ∈ P, Gentle Ω (F i) e) :
    Gentle Ω (tensorOver P F) (P.card * e) := by
  refine h.induction (fun Q G => Gentle Ω G (Q.card * e)) (gentle_one.mono (by simp)) fun i hi Q _ new G _ _ ih => ?_
  exact ((each i hi).mul ih).mono (by rw [card_insert_of_notMem new]; push_cast; linarith)

end OnDisjoint
end QuantumEntropy
