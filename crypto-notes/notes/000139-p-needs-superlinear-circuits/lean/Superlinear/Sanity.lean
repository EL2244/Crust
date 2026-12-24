import Superlinear.Predictors.ExactParity
import Superlinear.Bundles.ExactLookups
import Superlinear.Degree.Translating
import Superlinear.Quantum.SharedModel
import Superlinear.Sanity.Channels
import Superlinear.Sanity.Networks
import Superlinear.Sanity.Tasks
import Superlinear.Sanity.Wires
import Superlinear.Wires.Boolean
import Shared.Complexity.Circuit.Bridge

/-! # Tests of the definitions

A lower bound is worthless if the model can do nothing, or if the task has no answer. These theorems show that neither
is the case. `Sanity/Networks.lean` sorts with a sorting network, `Sanity/Tasks.lean` shows that wrong answers fail,
`Sanity/Channels.lean` tests the circuits with mixed states, `Sanity/Wires.lean` tests classical wires, and
`Quantum/SharedModel.lean` compares our quantum circuits with those of the shared library. The proofs in `Main.lean` use
none of this. -/

noncomputable section
namespace Superlinear.Sanity
open Complexity Matrix Finset

variable {α β : Type} [Bits α] [Bits β]

/-! ## The three tasks can be solved -/

/-- Some Boolean circuit solves the task, and so does some bounded-error quantum circuit. So both halves of
`NeedsMoreThan` speak of circuits that exist. -/
def Solvable (task : α → β → Prop) : Prop :=
  (∃ f s, HasCirc f s ∧ ∀ x, task x (f x)) ∧ ∃ f s, HasQuantumCirc 3 f s ∧ ∀ x, 2 / 3 ≤ (f x).pr (task x)

theorem solvable_of_answers [Faithful α] [Fintype α] {task : α → β → Prop} (answers : ∀ x, ∃ y, task x y) :
    Solvable task := by
  classical
  choose f right using answers
  refine ⟨⟨f, _, HasCirc.table f, right⟩, _, _, HasQuantumCirc.of_hasCirc le_rfl (HasCirc.table f), fun x => ?_⟩
  rw [Law.pr_pure, ite_eq_left (right x)]
  norm_num

theorem lookupParity_solvable (n : ℕ) : Solvable fun x answer => answer = atLength lookupParity n x :=
  solvable_of_answers fun _ => ⟨_, rfl⟩

theorem sorting_solvable (w : ℕ) : Solvable (Sorts w) :=
  solvable_of_answers fun (key, word) => ⟨Function.extend key word 0, fun distinct => distinct.extend_apply word 0⟩

theorem firstCoordinate_solvable {n : ℕ} (A : Matrix (Fin n) (Fin n) F2) : Solvable (FirstCoordinate A) := by
  refine solvable_of_answers fun (u, v) => ?_
  by_cases promise : IsUnit (A + diagonal u) ∧ 0 < n
  · obtain ⟨inverse, left⟩ := promise.1.exists_left_inv
    refine ⟨(inverse *ᵥ v) ⟨0, promise.2⟩, fun _ x solves _ => ?_⟩
    rw [← solves, mulVec_mulVec, left, one_mulVec]
  · exact ⟨0, fun invertible _ _ pos => absurd ⟨invertible, pos⟩ promise⟩

/-- The circuits of Definition 7.2 solve the three tasks too. -/
theorem wired_circuits_solve (n w : ℕ) (A : Matrix (Fin n) (Fin n) F2) :
    (∃ C : WiredCircuit _ _, C.Solves fun x answer => answer = atLength lookupParity n x) ∧
    (∃ C : WiredCircuit _ _, C.Solves (Sorts w)) ∧ ∃ C : WiredCircuit _ _, C.Solves (FirstCoordinate A) := by
  classical
  have wired {α β : Type} [Bits α] [Bits β] {task : α → β → Prop} (h : Solvable task) :
      ∃ C : WiredCircuit (Idx α) (Idx β), C.Solves task := by
    obtain ⟨f, s, circuit, right⟩ := h.1
    obtain ⟨C, -, same⟩ := HasWiredCirc.of_hasCirc circuit
    refine ⟨C, fun x => ?_⟩
    rw [← same, Law.pr_pure, ite_eq_left ⟨f x, right x, rfl⟩]
    norm_num
  exact ⟨wired (lookupParity_solvable n), wired (sorting_solvable w), wired (firstCoordinate_solvable A)⟩

/-! ## Quantum circuits are more than Boolean ones -/

section
open Shared.Quantum

theorem hadamard_mem_gatesOn : QGate.hadamard ∈ gatesOn 1 :=
  ⟨le_rfl, (toffoliHadamard_subset_gatesOn hadamard_mem_toffoliHadamard).2⟩

/-- One Hadamard gate on a qubit in the state |0⟩ tosses a fair coin. -/
theorem hadamard_tosses_coin : HasQuantumCirc 1 (fun _ : α => unif Bool) 1 := by
  classical
  refine ⟨1, zeros, [⟨.hadamard, hadamard_mem_gatesOn, .inr⟩], fun _ => .inr 0, isState_ket _, le_rfl, fun x E => ?_⟩
  have state : onWires .inr QGate.hadamard.matrix *ᵥ inputState (bitsOf x) zeros =
      sideBySide (ket (bitsOf x)) fun _ => ((√2)⁻¹ : ℝ) := by
    refine (onWires_inr_sideBySide _ (ket (bitsOf x)) zeros).trans (congrArg _ (funext fun y => ?_))
    simp [zeros, mulVec_ket, oneQubit]
  have half : ‖(((√2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt] <;> norm_num
  rw [QCircuit.op, QCircuit.op, Matrix.one_mul, PlacedGate.op, state, Law.pr_eq, ex_unif_bool, outcomeProb_eq,
    Shared.Quantum.sum_sumElim]
  rw [sum_eq_single_of_mem (bitsOf x) (mem_univ _) fun y _ other => by simp [sideBySide, ket_def, other], sum_oneQubit]
  simp only [sideBySide, Sum.elim_comp_inl, ket_def, ite_true, one_mul, half]
  have bitsOf_bool (b : Bool) : bitsOf b = fun _ => b := by cases b <;> rfl
  by_cases heads : E (fun _ => true) <;> by_cases tails : E (fun _ => false) <;>
    norm_num [bitsOf_bool, Function.comp_def, heads, tails]

open Classical in
/-- `HasQuantumCirc` leaves no circuit out, provided that every pattern of output bits stands for a value. -/
theorem every_unitary_circuit_counts {k a : ℕ} (onto : Function.Surjective (bitsOf : β → _))
    {advice : Ket (Fin a → Bool)} (state : IsState advice) (C : QCircuit (gatesOn k) (Idx α ⊕ Fin a))
    (output : Idx β → Idx α ⊕ Fin a) :
    letI := Fintype.ofFinite (Idx α)
    ∃ f : α → Law β, ∀ (x : α) (E : (Idx β → Bool) → Prop), (f x).pr (fun y => E (bitsOf y)) =
      outcomeProb (C.op *ᵥ inputState (bitsOf x) advice) fun z => E (z ∘ output) := by
  letI := Fintype.ofFinite (Idx α)
  choose decode decodes using onto
  have final (x : α) : ∑ z, ‖(C.op *ᵥ inputState (bitsOf x) advice) z‖ ^ 2 = 1 :=
    (C.isUnitary_op fun _ h => h.2).isState_mulVec ((isState_ket _).sideBySide state)
  refine ⟨fun x => (Law.ofMass _ (fun _ => sq_nonneg _) (final x)).map fun z => decode (z ∘ output), fun x E => ?_⟩
  rw [outcomeProb, Law.pr_map, Law.pr_eq, Law.ex_ofMass]
  simp [decodes]

end

/-! ## The parity can be predicted -/

/-- With enough gates, a circuit has a mean correlation of 1. -/
theorem exists_perfect_predictor (t w : ℕ) :
    ∃ (guess : ParityInput t w → F2) (s : ℕ), HasCirc guess s ∧
      meanCorrelation (addressLabels t w) (fun x => bitSign (guess x)) = 1 := by
  let guess (x : ParityInput t w) : F2 := ∑ ι, ∑ j, x.2.1 ι (dropPadding x.1 ι j) ⬝ᵥ x.2.2 ι j
  have right (π Y Z) : guess (permute π (addressLabels t w), Y, Z) = ∑ ι, ∑ j, permute π Y ι j ⬝ᵥ Z ι j := by
    simp only [guess, dropPadding_permute]
    rfl
  have (b : ℕ) : Faithful (Lists t w b) := inferInstance
  have (b : ℕ) : Fintype (Lists t w b) := inferInstance
  refine ⟨guess, _, HasCirc.table guess, ?_⟩
  simp only [meanCorrelation, right, bitSign_mul_self, Law.ex_const, abs_one]

/-! ## Signed sums can move data -/

theorem hasOverhead_of_exact {F : α → ℝ} {data κ : ℕ} (exact : IsSignedSum F (κ * data)) : HasOverhead F data κ := by
  refine fun θ hθ => ⟨F, exact.mono (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hθ)), fun x => ?_⟩
  rw [sub_self, abs_zero]
  positivity

/-- Both overheads are at most polynomial in the address length, so Theorem 7.8 speaks of sums that exist. For look-ups
this takes a sorting network. -/
theorem lookups_have_overhead : ∃ C, ∀ p > 0, LookupsHaveOverhead p (C * p ^ 2) :=
  lookups_by_sorting.imp fun _ sorting p p0 => ⟨p, le_rfl, hasOverhead_of_exact (sorting p p p0 le_rfl)⟩

/-- For translations it takes a layer of switches for each bit of the offset. -/
theorem translations_have_overhead (p : ℕ) : TranslationsHaveOverhead p (3 * p + 2) :=
  ⟨1, le_rfl, hasOverhead_of_exact (translations_exact p 1)⟩

/-- One overhead serves both tasks, so the two premises of Theorem 7.8 can hold together. -/
theorem both_have_overhead :
    ∃ C, ∀ p > 0, LookupsHaveOverhead p (C * p ^ 2) ∧ TranslationsHaveOverhead p (C * p ^ 2) := by
  obtain ⟨C, lookups⟩ := lookups_have_overhead
  refine ⟨C + 5, fun p pos => ?_⟩
  obtain ⟨m, many, lookups⟩ := lookups p pos
  obtain ⟨S, some, translations⟩ := translations_have_overhead p
  have square := Nat.le_self_pow two_ne_zero p
  exact ⟨⟨m, many, lookups.mono (by rw [add_mul]; omega)⟩, S, some, translations.mono (by rw [add_mul]; omega)⟩

end Superlinear.Sanity
