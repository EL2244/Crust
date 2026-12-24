import QuantumIdealCipher.Hybrid.Families
import QuantumIdealCipher.Hybrid.Calls

/-! # Experiments with a memory

A distinguisher talks to an oracle with a memory, and measures a label of each query before making it. For the
universal simulator the label is the interface. In the main theorem she makes no measurement, so the label is constant
(`acceptance_eq_probAgainst`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
open scoped Kronecker
variable {Q A B M M' : Type}

/-- The part of a state in which the query has the label `b`. -/
def labelled (label : Q → B) (b : B) (ψ : Ket ((Q × A) × M)) : Ket ((Q × A) × M) := keep (fun z => label z.1.1 = b) ψ

theorem labelled_sub (label : Q → B) (b : B) (φ ψ : Ket ((Q × A) × M)) :
    labelled label b (φ - ψ) = labelled label b φ - labelled label b ψ := keep_sub ..

theorem labelled_mem {L : Set (Ket M)} (label : Q → B) (b : B) {ψ : Ket ((Q × A) × M)} {a : Q × A}
    (h : (fun m => ψ (a, m)) ∈ L) : (fun m => labelled label b ψ (a, m)) ∈ onlyIf (label a.1 = b) L := by
  unfold onlyIf
  split_ifs with agrees
  · rwa [funext fun m => show labelled label b ψ (a, m) = ψ (a, m) from keep_of (i := (a, m)) agrees ψ]
  · exact funext fun m => keep_of_not (i := (a, m)) agrees ψ

variable [Fintype M]

theorem onMemory_labelled (U : Matrix M' M ℂ) (label : Q → B) (b : B) (ψ : Ket ((Q × A) × M)) :
    onMemory U (labelled label b ψ) = labelled label b (onMemory U ψ) :=
  onMemory_keep U (fun a : Q × A => label a.1 = b) ψ

variable [Fintype Q]

/-- Measuring the label does not change the length of a family. -/
theorem familyNorm_labelled [Fintype A] [Fintype B] (label : Q → B) (i : ℕ) (f : List B → Ket ((Q × A) × M)) :
    familyNorm (fun j : B × (Fin i → B) => labelled label j.1 (f (List.ofFn j.2))) = normAt i f := by
  rw [normAt]
  refine familyNorm_congr ?_
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [labelled, sum_normSq_keep]

/-- An oracle with the memory `M`, whose calls may depend on the labels of the earlier queries, the latest first. -/
structure Experiment (Q B M : Type) where
  start : Ket M
  call : List B → Op (Q × M)

namespace Experiment
variable [DecidableEq Q] [DecidableEq M] (E : Experiment Q B M) (D : QueryAlgorithm Q Bool) (label : Q → B)

/-- The memory starts in a state, and the calls are unitary. -/
structure IsValid : Prop where
  start : IsState E.start
  call : ∀ l, IsUnitary (E.call l)

/-- The part of the state in which the queries so far had the listed labels. -/
def state : List B → Ket ((Q × D.Work) × M)
  | [] => tensor D.start E.start
  | b :: l => D.step l.length ⊗ₖ (1 : Op M) *ᵥ onOuter (E.call l) *ᵥ labelled label b (state l)

/-- If each call takes the memory from one subspace into the next, nothing that the distinguisher does changes that. -/
theorem state_mem (L : ℕ → Submodule ℂ (Ket M)) (start : E.start ∈ L 0)
    (call : ∀ l ψ, (∀ q, (fun m => ψ (q, m)) ∈ L l.length) → ∀ q, (fun m => (E.call l *ᵥ ψ) (q, m)) ∈ L (l.length + 1))
    (l : List B) (a : Q × D.Work) : (fun m => E.state D label l (a, m)) ∈ L l.length := by
  induction l generalizing a with
  | nil => exact (L 0).smul_mem (D.start a) start
  | cons b l ih =>
    have measured (a : Q × D.Work) : (fun m => labelled label b (E.state D label l) (a, m)) ∈ L l.length := by
      have part := labelled_mem (L := (L l.length : Set (Ket M))) label b (ih a)
      unfold onlyIf at part
      split_ifs at part
      · exact part
      · exact Set.mem_singleton_iff.1 part ▸ zero_mem _
    have answered (a : Q × D.Work) :=
      call l (fun p => labelled label b (E.state D label l) ((p.1, a.2), p.2)) (fun q => measured (q, a.2)) a.1
    rw [List.length_cons]
    convert (L (l.length + 1)).sum_mem fun a' (_ : a' ∈ univ) => (L _).smul_mem (D.step l.length a a') (answered a')
      using 1
    funext m
    simp only [state, kronecker_one_mulVec, onOuter_slice, Finset.sum_apply]
    rfl

/-- The probability that the distinguisher accepts. -/
def acceptance [Fintype B] : ℝ :=
  ∑ labels : Fin D.queries → B, outcomeProb (E.state D label (List.ofFn labels)) fun z => D.output z.1 = true

/-- Without measurements this is the usual run against an oracle with a memory. -/
theorem acceptance_eq_probAgainst (S : StatefulOracle Q) :
    (mk S.start fun l : List Unit => S.call l.length).acceptance D (fun _ => ()) = D.probAgainst S (· = true) := by
  have states (l : List Unit) :
      (mk S.start fun l => S.call l.length).state D (fun _ => ()) l = D.jointState S l.length := by
    induction l with
    | nil => exact (one_mulVec _).symm
    | cons b l ih => rw [state, ih, labelled, keep_all fun _ => rfl, List.length_cons, D.jointState_succ]
  simp [acceptance, states, QueryAlgorithm.probAgainst]

variable {E}

theorem IsValid.normAt_state [Fintype B] (valid : E.IsValid) (i : ℕ) : normAt i (E.state D label) = 1 := by
  induction i with
  | zero => exact (normAt_zero _).trans (isState_iff_norm₂.1 (D.start_isState.tensor valid.start))
  | succ i ih =>
    rw [normAt_succ ((D.step_isUnitary i).kronecker (isUnitary_one (ι := M))) fun j => by rw [state, List.length_ofFn],
      familyNorm_mulVec fun _ => (valid.call _).onOuter, familyNorm_labelled, ih]

theorem IsValid.sum_normSq_state [Fintype B] (valid : E.IsValid) (i : ℕ) :
    ∑ labels : Fin i → B, normSq (E.state D label (List.ofFn labels)) = 1 := by
  rw [← familyNorm_sq, ← normAt, valid.normAt_state, one_pow]

/-! ## A larger memory -/

variable [Fintype M'] [DecidableEq M'] {E' : Experiment Q B M'} {J : Matrix M' M ℂ}

/-- `E'` is the experiment `E`, with its memory embedded in a larger one by `J`. -/
structure Embeds (E : Experiment Q B M) (J : Matrix M' M ℂ) (E' : Experiment Q B M') : Prop where
  isometry : IsIsometry J
  start : E'.start = J *ᵥ E.start
  call : ∀ l, ExtendsCall J (E.call l) (E'.call l)

theorem Embeds.state_eq (h : E.Embeds J E') (l : List B) : E'.state D label l = onMemory J (E.state D label l) := by
  induction l with
  | nil => rw [state, state, ← onMemory_eq, kronecker_mulVec_tensor, one_mulVec, h.start]
  | cons b l ih =>
    rw [state, state, onMemory_comm, ih, ← onMemory_labelled]
    refine congrArg _ (funext fun z => ?_)
    rw [onOuter_slice, onMemory]
    simp only [onOuter_slice]
    exact congrFun (h.call l fun p => labelled label b (E.state D label l) ((p.1, z.1.2), p.2)) (z.1.1, z.2)

theorem Embeds.acceptance_eq [Fintype B] (h : E.Embeds J E') : E'.acceptance D label = E.acceptance D label := by
  refine sum_congr rfl fun labels _ => ?_
  rw [h.state_eq]
  exact outcomeProb_onMemory h.isometry _ fun a => D.output a = true

end Experiment
end QuantumIdealCipher
