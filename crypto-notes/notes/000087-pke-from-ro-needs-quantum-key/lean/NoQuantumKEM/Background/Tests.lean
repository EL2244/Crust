import NoQuantumKEM.Background.Unitaries
import Shared.LinearAlgebra.Projections
import Shared.Quantum.Algorithms.Amplification

/-!
# Tests and their acceptance operators

A test receives a quantum state, called the witness, and accepts or rejects. With the oracle `H` it accepts the witness
`τ` with probability `tr (V H * τ)`, for an operator `V H` between `0` and `1`. This is the last paragraph of
Section 6.1 of the paper.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {X Y : Register} [AddCommGroup Y] {W Out : Type} [Fintype W] [DecidableEq W] [Fintype Out] [DecidableEq Out]
  {V : (X → Y) → Op W} {n : ℕ}

/-- `V` is the acceptance operator of a test with `n` queries: the test applies an isometry to its witness, measures
everything, and accepts some of the outcomes. -/
def IsTest (V : (X → Y) → Op W) (n : ℕ) : Prop :=
  ∃ (R : Register) (A : (X → Y) → Matrix R W ℂ) (accepts : R → Prop),
    QueryImplements standardOracle A n ∧ ∀ H, V H = (A H)ᴴ * proj accepts * A H

theorem IsTest.isEffect (h : IsTest V n) (H : X → Y) : IsEffect (V H) := by
  obtain ⟨R, A, accepts, implements, operator⟩ := h
  exact operator H ▸ (isEffect_proj accepts).conj (implements.isIsometry (isUnitary_standardOracle H))

/-- Any algorithm gives a test, which accepts if the output lies in `E`. -/
theorem Costs.exists_test [Nonempty W] {Φ : (X → Y) → Op W → Op Out} (h : Costs Φ n) (E : Out → Prop) :
    ∃ V : (X → Y) → Op W, IsTest V n ∧ ∀ H τ, expectation (proj E) (Φ H τ) = expectation (V H) τ := by
  classical
  obtain ⟨A, queries, run⟩ := h
  obtain ⟨-, _, _⟩ := A.nonempty
  refine ⟨fun H => (A.isometry (standardOracle H))ᴴ * proj (E ·.1) * A.isometry (standardOracle H),
    ⟨⟨Out × A.Discarded⟩, _, (E ·.1), (A.queryImplements _).mono (H := fun H => H) queries, fun _ => rfl⟩,
    fun H τ => ?_⟩
  rw [← run, QueryChannel.run, expectation_proj_traceRight, expectation_conj]

/-- Once the ancillas have been added, a test measures a projection `P H`. The reflection `1 - 2 P H` takes `2 n`
queries: run the test, change the sign if it accepts, and run it backwards. -/
theorem IsTest.exists_reflection (h : IsTest V n) :
    ∃ (T : Register) (input : Matrix T W ℂ) (P : (X → Y) → Op T), IsIsometry input ∧ (∀ H, IsStarProjection (P H)) ∧
      QueryImplements standardOracle (fun H => flipSign (P H)) (2 * n) ∧ ∀ H, V H = inputᴴ * P H * input := by
  obtain ⟨R, A, accepts, implements, operator⟩ := h
  obtain ⟨T, U, input, output, forwards, hinput, houtput, run⟩ := exists_unitary_circuit implements
  have unitary (H : X → Y) : IsUnitary (U H) := forwards.isIsometry (isUnitary_standardOracle H)
  have backwards := forwards.inverse (H := fun H => H)
  have accepting := (isProjection_proj accepts).isometry_conj houtput
  refine ⟨T, input, fun H => (U H)ᴴ * (output * proj accepts * outputᴴ) * U H, hinput, fun H => ?_, ?_, fun H => ?_⟩
  · simpa only [conjTranspose_conjTranspose] using accepting.isometry_conj (unitary H).conjTranspose
  · refine (((backwards.mul_const (isUnitary_flipSign accepting)).mul forwards).cast (two_mul n).symm).congr fun H => ?_
    simp only [flipSign, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      (unitary H).conjTranspose_mul]
  · calc V H = (output * A H)ᴴ * (output * proj accepts * outputᴴ) * (output * A H) := by
          simp only [operator, conjTranspose_mul, Matrix.mul_assoc, isometry_cancel_left houtput]
      _ = _ := by rw [← run]; simp only [conjTranspose_mul, Matrix.mul_assoc]

/-! ## Building tests -/

/-- A measurement in the computational basis. -/
theorem isTest_proj [Nonempty W] (E : W → Prop) : IsTest (fun _ : X → Y => proj E) 0 :=
  have same : proj E = (1 : Op W)ᴴ * proj E * 1 := by simp
  ⟨⟨W⟩, fun _ => (1 : Op W), E, .const isUnitary_one, fun _ => same⟩

omit [DecidableEq W]

theorem IsTest.congr {V' : (X → Y) → Op W} (h : IsTest V n) (same : ∀ H, V H = V' H) : IsTest V' n := funext same ▸ h

/-- Apply an isometry, and then a test. -/
theorem IsTest.after_isometry {T : Type} [Fintype T] [DecidableEq T] {E : Matrix W T ℂ} (h : IsTest V n)
    (hE : IsIsometry E) : IsTest (fun H => Eᴴ * V H * E) n := by
  obtain ⟨R, A, accepts, implements, operator⟩ := h
  exact ⟨R, _, accepts, implements.mul_const hE, fun H => by simp only [operator, conjTranspose_mul, Matrix.mul_assoc]⟩

/-- Apply the measurement with the Kraus operators `K H a`, and then a test that depends on its outcome `a`. -/
theorem IsTest.after_measurement {α : Type} [Fintype α] [Nonempty α] {K : (X → Y) → α → Op W} {V : α → (X → Y) → Op W}
    {q : ℕ} (tests : ∀ a, IsTest (V a) n) (measure : QueryImplements standardOracle (fun H => dilation (K H)) q) :
    IsTest (fun H => ∑ a, (K H a)ᴴ * V a H * K H a) (n + q) := by
  classical
  choose R A accepts implements operator using tests
  have : Nonempty (Σ a, R a) := ⟨⟨Classical.ofNonempty, Classical.ofNonempty⟩⟩
  let B (H : X → Y) : Matrix (Σ a, R a) W ℂ := of fun z => (A z.1 H * K H z.1) z.2
  have both : QueryImplements standardOracle B (q + n) := fun J f φ =>
    (measure J f φ).trans <| .of_parts (fun a => implements a J f fun j => K (f j) a *ᵥ φ j)
      (fun _ _ => braket_eq_sum_snd _ _) fun _ _ => by simp only [mulVec_mulVec]; exact Fintype.sum_sigma _
  have entry {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι W ℂ) (E : ι → Prop) (i j : W) :
      (Cᴴ * proj E * C) i j = ∑ z, star (C z i) * (if E z then 1 else 0) * C z j := by
    rw [Matrix.mul_apply]
    simp only [proj, mul_diagonal, conjTranspose_apply]
  refine ⟨⟨Σ a, R a⟩, B, fun z => accepts z.1 z.2, both.cast (add_comm q n), fun H => ?_⟩
  calc _ = ∑ a, (A a H * K H a)ᴴ * proj (accepts a) * (A a H * K H a) := by
        simp only [operator, conjTranspose_mul, Matrix.mul_assoc]
    _ = (B H)ᴴ * proj (fun z : Σ a, R a => accepts z.1 z.2) * B H := by
        ext i j
        simp only [Matrix.sum_apply, entry, Fintype.sum_sigma, B, of_apply]

end NoQuantumKEM
