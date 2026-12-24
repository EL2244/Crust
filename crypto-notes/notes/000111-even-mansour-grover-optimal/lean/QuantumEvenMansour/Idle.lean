import QuantumEvenMansour.Hierarchy

/-! # The idle symbol ⊥ is not needed

The paper's query register may also hold a symbol ⊥, here `none`, on which a query does nothing. For r ≥ 1, an attacker
in any of the three models can do without it at no cost. The attacker keeps that larger register in its workspace, and a
uniform superposition, which every oracle fixes, in its true query register. Around each query it exchanges the two, unless
the symbol is ⊥. This is a test of the definitions, and the main theorems do not use it. -/

noncomputable section
namespace QuantumEvenMansour
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {X Y W Hint Out : Type}

namespace Idle

/-- The true query register, the register with ⊥, and the workspace. -/
abbrev Registers (X Y W : Type) : Type := (X × Y) × (Option X × Y) × W

/-- Exchanges the two query registers, unless the second holds ⊥. -/
def load : Registers X Y W → Registers X Y W
  | (spare, (none, y), w) => (spare, (none, y), w)
  | ((x', y'), (some x, y), w) => ((x, y), (some x', y'), w)

theorem load_load : Function.Involutive (load : Registers X Y W → _) := by rintro ⟨⟨_, _⟩, ⟨_ | _, _⟩, _⟩ <;> rfl

variable [Fintype X] [Fintype Y]

/-- The state that stands for `v` just before a query. -/
def loaded (v : Ket ((Option X × Y) × W)) : Ket (Registers X Y W) := tensor (uniformKet (X × Y)) v ∘ load

variable [Fintype W]

theorem isState_loaded [Nonempty X] [Nonempty Y] {v : Ket ((Option X × Y) × W)} (h : IsState v) : IsState (loaded v) :=
  (normSq_comp_equiv _ (load_load.toPerm load)).trans (isState_uniformKet.tensor h)

variable [DecidableEq X] [DecidableEq Y] [DecidableEq W]

theorem load_mulVec (v : Ket (Registers X Y W)) : basisMap load *ᵥ v = v ∘ load :=
  basisMap_equiv_mulVec (load_load.toPerm load) v

theorem unload (v : Ket ((Option X × Y) × W)) : basisMap load *ᵥ loaded v = tensor (uniformKet (X × Y)) v :=
  (load_mulVec _).trans (funext fun p => congrArg (tensor _ v) (load_load p))

/-- Between two queries: unload, apply `U`, and load again. -/
def between (U : Op ((Option X × Y) × W)) : Op (Registers X Y W) := basisMap load * (1 : Op (X × Y)) ⊗ₖ U * basisMap load

theorem isUnitary_between {U : Op ((Option X × Y) × W)} (h : IsUnitary U) : IsUnitary (between U) :=
  have exchange := isIsometry_basisMap (load_load (X := X) (Y := Y) (W := W)).injective
  (exchange.mul (IsIsometry.kronecker isUnitary_one h)).mul exchange

theorem between_loaded (U : Op ((Option X × Y) × W)) (v : Ket ((Option X × Y) × W)) :
    between U *ᵥ loaded v = loaded (U *ᵥ v) := by
  rw [between, ← mulVec_mulVec, ← mulVec_mulVec, unload, kronecker_mulVec_tensor, one_mulVec, load_mulVec, loaded]

theorem proj_loaded (E : (Option X × Y) × W → Prop) (v : Ket ((Option X × Y) × W)) :
    proj (fun p => E (load p).2) *ᵥ loaded v = loaded (proj E *ᵥ v) := by
  classical
  funext p
  simp only [proj_mulVec, loaded, Function.comp_apply, tensor_apply, mul_ite, mul_zero]

/-- On a loaded state, a query without ⊥ acts as a query with it. -/
theorem query_loaded [AddCommGroup Y] (H : X → Y) (v : Ket ((Option X × Y) × W)) :
    standardOracle H ⊗ₖ (1 : Op ((Option X × Y) × W)) *ᵥ loaded v =
      loaded (standardOracle (Option.elim · 0 H) ⊗ₖ (1 : Op W) *ᵥ v) := by
  funext p
  obtain ⟨⟨x', y'⟩, ⟨_ | x, y⟩, w⟩ := p <;>
    simp only [kronecker_one_mulVec, standardOracle_mulVec, loaded, Function.comp_apply, tensor_apply, load, uniformKet,
      Option.elim, sub_zero]

theorem exists_measurement [Nonempty X] [Nonempty Y] [Fintype Out] (M : FinalMeasurement ((Option X × Y) × W) Hint Out) :
    ∃ M' : FinalMeasurement (Registers X Y W) Hint Out, ∀ v, M'.prob (loaded v) = M.prob v := by
  refine ⟨⟨_, fun hint => ((Hierarchy.ignoring (X × Y) M).isPOVM hint).conj (isIsometry_basisMap load_load.injective)⟩,
    fun v => ?_⟩
  funext hint out
  simp only [FinalMeasurement.prob, expectation_ketbra, Hierarchy.ignoring]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← braket_mulVec_left, unload, kronecker_mulVec_tensor, one_mulVec, braket_tensor,
    isState_uniformKet.braket_self, one_mul]

end Idle
open Idle

variable [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Out]

/-- A query algorithm that uses ⊥ is matched by one that does not. This covers the Q2 and full-codebook models. -/
theorem idle_symbol_not_needed (A : QueryAlgorithm (Option X × Y) Unit)
    (M : FinalMeasurement ((Option X × Y) × A.Work) Hint Out) :
    ∃ (B : QueryAlgorithm (X × Y) Unit) (M' : FinalMeasurement ((X × Y) × B.Work) Hint Out), B.queries = A.queries ∧
      ∀ H t, M'.prob (B.state (standardOracle H) t) = M.prob (A.state (standardOracle (Option.elim · 0 H)) t) := by
  obtain ⟨M', same⟩ := exists_measurement M
  refine ⟨⟨(Option X × Y) × A.Work, A.queries, loaded A.start, isState_loaded A.start_isState, fun t => between (A.step t),
    fun t => isUnitary_between (A.step_isUnitary t), fun _ => ()⟩, M', rfl, fun H t => (congrArg M'.prob ?_).trans (same _)⟩
  induction t with
  | zero => rw [QueryAlgorithm.state_zero, A.state_zero]
  | succ t ih => rw [QueryAlgorithm.state_succ, ih, A.state_succ, ← between_loaded, ← query_loaded]

/-- The same in the Q1 model. -/
theorem idle_symbol_not_needed_q1 {C R : Type} (A : Q1Algorithm (Option X × Y) C R)
    (M : FinalMeasurement ((Option X × Y) × A.Work) Hint Out) :
    ∃ (B : Q1Algorithm (X × Y) C R) (M' : FinalMeasurement ((X × Y) × B.Work) Hint Out), B.queries = A.queries ∧
      ∀ H answer outcomes, M'.prob (B.state (standardOracle H) answer outcomes) =
        M.prob (A.state (standardOracle (Option.elim · 0 H)) answer outcomes) := by
  obtain ⟨M', same⟩ := exists_measurement M
  refine ⟨⟨(Option X × Y) × A.Work, A.queries, loaded A.start, isState_loaded A.start_isState, fun p => A.ask (load p).2,
    fun t y => between (A.step t y), fun t y => isUnitary_between (A.step_isUnitary t y)⟩, M', rfl,
    fun H answer outcomes => (congrArg M'.prob ?_).trans (same _)⟩
  induction outcomes with
  | nil => rfl
  | cons outcome past ih =>
    cases outcome
    · rw [Q1Algorithm.state, ih, Q1Algorithm.state, ← between_loaded, ← query_loaded, ← proj_loaded]
    · rw [Q1Algorithm.state, ih, Q1Algorithm.state, ← between_loaded, ← proj_loaded]

end QuantumEvenMansour
