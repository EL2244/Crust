import QuantumIdealCipher.Background.ActsOn
import QuantumIdealCipher.Definitions.Indifferentiability
import QuantumIdealCipher.TestCircuits.Worlds
import Shared.Quantum.Compressed.Stateful

/-! # Worlds that differ only in the names of their registers

A distinguisher behaves in the same way if the query register is renamed, or if the memory is embedded in a larger one
(`probAgainst_renamed`). Her state in the small world is then part of her state in the large one, and as both have
length one it is all of it. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {Q Q' R R' M M' W Out : Type} [Fintype Q] [Fintype Q'] [Fintype R] [Fintype R'] [Fintype M] [Fintype M']
  [Fintype W]

/-! ## The blocks of a call -/

namespace ActsOn

theorem onOuter [DecidableEq W] (U : Op (Q × M)) (w : W) : ActsOn (onOuter U) (fun p => ((p.1, w), p.2)) U := by
  intro ψ p
  simp [mulVec, dotProduct, Shared.Quantum.onOuter, Fintype.sum_prod_type]

theorem inl (U : Op Q) (U' : Op Q') : ActsOn (either U U') .inl U := by
  intro ψ p
  simp [either, mulVec, dotProduct, Fintype.sum_sum_type]

theorem inr (U : Op Q) (U' : Op Q') : ActsOn (either U U') .inr U' := by
  intro ψ p
  simp [either, mulVec, dotProduct, Fintype.sum_sum_type]

theorem first (U : Op (Q × M)) (U' : Op (Q' × M)) : ActsOn (eitherCall U U') (fun p => (.inl p.1, p.2)) U :=
  ((reindex (either U U') (Equiv.sumProdDistrib Q Q' M)).trans (inl U U') :)

theorem second (U : Op (Q × M)) (U' : Op (Q' × M)) : ActsOn (eitherCall U U') (fun p => (.inr p.1, p.2)) U' :=
  ((reindex (either U U') (Equiv.sumProdDistrib Q Q' M)).trans (inr U U') :)

theorem eitherCall {U : Op (Q × M)} {V : Op (R × M)} {U' : Op (Q' × M')} {V' : Op (R' × M')} {e : Q → Q'} {f : R → R'}
    {ι : M → M'} (hU : ActsOn U' (Prod.map e ι) U) (hV : ActsOn V' (Prod.map f ι) V) :
    ActsOn (eitherCall U' V') (Prod.map (Sum.map e f) ι) (eitherCall U V) := by
  intro ψ
  let part (p : (Q ⊕ R) × M) := ψ (Prod.map (Sum.map e f) ι p)
  rintro ⟨x | x, m⟩
  · exact ((first U' V').trans hU ψ (x, m)).trans (first U V part (x, m)).symm
  · exact ((second U' V').trans hV ψ (x, m)).trans (second U V part (x, m)).symm

theorem kronecker [DecidableEq M] [DecidableEq M'] {U : Op R} {U' : Op R'} {e : R → R'} (h : ActsOn U' e U)
    (ι : M → M') : ActsOn (U' ⊗ₖ 1) (Prod.map e ι) (U ⊗ₖ 1) := by
  intro ψ p
  rw [kronecker_one_mulVec, kronecker_one_mulVec]
  exact h _ _

theorem onOuter_map [DecidableEq W] {U : Op (Q × M)} {U' : Op (Q' × M')} {e : Q → Q'} {ι : M → M'}
    (h : ActsOn U' (Prod.map e ι) U) :
    ActsOn (Shared.Quantum.onOuter (W := W) U') (Prod.map (Prod.map e id) ι) (Shared.Quantum.onOuter U) := by
  rintro ψ ⟨⟨x, w⟩, m⟩
  let part (p : (Q × W) × M) := ψ (Prod.map (Prod.map e id) ι p)
  exact ((onOuter U' w).trans h ψ (x, m)).trans (onOuter U w part (x, m)).symm

end ActsOn

theorem outcomeProb_comp_le [DecidableEq R'] {ι : R → R'} (inj : ι.Injective) (ψ : Ket R') (E : R' → Prop) :
    outcomeProb (fun r => ψ (ι r)) (fun r => E (ι r)) ≤ outcomeProb ψ E := by
  classical
  rw [outcomeProb, ← Finset.sum_image (f := fun r => if E r then ‖ψ r‖ ^ 2 else 0) inj.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => ?_
  split_ifs <;> positivity

section
variable [DecidableEq W] (w : W)

theorem onOuter_eitherCall_inl (U : Op (Q × M)) (U' : Op (R × M)) (ψ x m) :
    (onOuter (eitherCall U U') *ᵥ ψ) ((.inl x, w), m) = (U *ᵥ fun p => ψ ((.inl p.1, w), p.2)) (x, m) :=
  ((ActsOn.onOuter (eitherCall U U') w).trans (.first U U') ψ (x, m) :)

theorem onOuter_eitherCall_inr (U : Op (Q × M)) (U' : Op (R × M)) (ψ x m) :
    (onOuter (eitherCall U U') *ᵥ ψ) ((.inr x, w), m) = (U' *ᵥ fun p => ψ ((.inr p.1, w), p.2)) (x, m) :=
  ((ActsOn.onOuter (eitherCall U U') w).trans (.second U U') ψ (x, m) :)

end

/-! ## Renaming -/

variable [DecidableEq Q] [DecidableEq Q'] [DecidableEq R] [DecidableEq R'] [DecidableEq M]

theorem isUnitary_reindex {U : Op R} (h : IsUnitary U) (e : R' ≃ R) : IsUnitary (U.submatrix e e) := by
  rw [IsUnitary, IsIsometry, conjTranspose_submatrix, submatrix_mul_equiv, h.conjTranspose_mul, submatrix_one_equiv]

theorem isUnitary_eitherCall {U : Op (Q × M)} {U' : Op (Q' × M)} (h : IsUnitary U) (h' : IsUnitary U') :
    IsUnitary (eitherCall U U') :=
  isUnitary_reindex (h.either h') _

/-- The same algorithm, with its query register renamed. -/
@[reducible] def renamed (D : QueryAlgorithm Q Out) (e : Q ≃ Q') : QueryAlgorithm Q' Out where
  Work := D.Work
  queries := D.queries
  start := D.start ∘ e.symm.prodCongr (.refl _)
  start_isState := (normSq_comp_equiv _ _).trans D.start_isState
  step t := (D.step t).submatrix (e.symm.prodCongr (.refl _)) (e.symm.prodCongr (.refl _))
  step_isUnitary t := isUnitary_reindex (D.step_isUnitary t) _
  output p := D.output (e.symm p.1, p.2)

/-- If `S'` starts and acts as `S` on a copy of the memory of `S`, no distinguisher can tell them apart. -/
theorem probAgainst_renamed (D : QueryAlgorithm Q Out) (e : Q ≃ Q') {S : StatefulOracle Q} {S' : StatefulOracle Q'}
    (valid : S.IsValid) (valid' : S'.IsValid) {ι : S.Memory → S'.Memory} (inj : ι.Injective)
    (start : ∀ m, S'.start (ι m) = S.start m) (call : ∀ t, ActsOn (S'.call t) (Prod.map e ι) (S.call t))
    (E : Out → Prop) : (renamed D e).probAgainst S' E = D.probAgainst S E := by
  have part (t : ℕ) : (fun p => (renamed D e).jointState S' t (Prod.map (Prod.map e id) ι p)) = D.jointState S t := by
    induction t with
    | zero =>
      ext p
      simp [QueryAlgorithm.jointState_zero, start, renamed, Prod.map]
    | succ t ih =>
      have step := (ActsOn.reindex (D.step t) (e.symm.prodCongr (.refl _))).kronecker ι
      rw [QueryAlgorithm.jointState_succ, QueryAlgorithm.jointState_succ, mulVec_mulVec, mulVec_mulVec, ← ih]
      exact funext (step.mul (call t).onOuter_map _)
  have le (E : Out → Prop) : D.probAgainst S E ≤ (renamed D e).probAgainst S' E := by
    refine le_trans (le_of_eq ?_) (outcomeProb_comp_le ((e.injective.prodMap Function.injective_id).prodMap inj) _ _)
    rw [part]
    exact outcomeProb_congr _ fun p _ => by simp [renamed]
  have complement := le (¬ E ·)
  rw [D.probAgainst_not valid, (renamed D e).probAgainst_not valid'] at complement
  exact le_antisymm (by linarith) (le E)

/-! ## An oracle without a memory is one with a trivial memory -/

theorem isValid_memoryless {O : Op Q} (unitary : IsUnitary O) : (memoryless O).IsValid :=
  ⟨isState_ket (), fun _ => unitary.kronecker isUnitary_one⟩

theorem acceptance_either_eq_probAgainst (D : QueryAlgorithm (Q ⊕ R) Bool) (F : Op Q) (O : Op R) :
    D.acceptance (either F O) = D.probAgainst ((memoryless F).beside O) (· = true) := by
  refine (D.probAgainst_of_stateless (S := (memoryless F).beside O) (isState_ket ()) (fun _ => ?_) _).symm
  ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [either]

end QuantumIdealCipher
