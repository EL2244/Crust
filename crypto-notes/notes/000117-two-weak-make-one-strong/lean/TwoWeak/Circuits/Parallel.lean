import TwoWeak.Circuits.Reversible

/-!
# Independent runs

The oracle has no state. So if several distinguishers are run on separate qubits, their verdicts are independent for each fixed
oracle, and a classical circuit can combine them.
-/

noncomputable section
namespace TwoWeak.Access
open Function Matrix Shared.Quantum
open Complexity (HasCirc)
open Fintype (card)
variable {Name G J : Type} [Fintype J] [DecidableEq J] {A : Access Name G} {s t Q : ℕ}

/-! ## Product states -/

section Product
variable {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- The tensor product of the vectors `σ j`. -/
def productKet (σ : ∀ j, Ket (ι j → Bool)) : Ket ((Σ j, ι j) → Bool) := fun y => ∏ j, σ j fun i => y ⟨j, i⟩

theorem onWires_mulVec_productKet (σ : ∀ j, Ket (ι j → Bool)) (j : J) (U : Op (ι j → Bool)) :
    onWires (Embedding.sigmaMk j) U *ᵥ productKet σ = productKet (update σ j (U *ᵥ σ j)) := by
  have split (φ : Ket (ι j → Bool)) : productKet (update σ j φ) =
      fun y => φ (y ∘ Sigma.mk j) * ∏ k ∈ Finset.univ.erase j, σ k fun i => y ⟨k, i⟩ := funext fun y => by
    rw [productKet, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun k mem => by rw [update_of_ne (Finset.ne_of_mem_erase mem)])
  rw [split, ← congrArg productKet (update_eq_self j σ), split]
  exact onWires_mulVec_mul (Embedding.sigmaMk j) U (σ j) fun v y => Finset.prod_congr rfl fun k mem =>
    congrArg (σ k) (overwrite_comp_of_disjoint _ v y fun _ _ same => Finset.ne_of_mem_erase mem (congrArg Sigma.fst same).symm)

/-- Measuring a product state gives independent outcomes. -/
theorem outcomeProb_productKet {σ : ∀ j, Ket (ι j → Bool)} (unit : ∀ j, IsState (σ j)) (E : ((Σ j, ι j) → Bool) → Prop) :
    outcomeProb (productKet σ) E = (Law.pi fun j => (unit j).law).pr fun x => E fun w => x w.1 w.2 := by
  classical
  have mass (j : J) (x : ι j → Bool) : (unit j).law.mass x = ‖σ j x‖ ^ 2 := ((unit j).pr_law _).trans (outcomeProb_single _ x)
  rw [← outcomeProb_comp_equiv _ _ (Equiv.piCurry fun j (_ : ι j) => Bool).symm, outcomeProb_eq, Law.pr_eq, Law.ex_eq_sum_mass]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Law.mass_pi, mass, Finset.prod_pow, ← norm_prod, mul_ite, mul_one, mul_zero]
  exact if_congr Iff.rfl rfl rfl

theorem isState_productKet {σ : ∀ j, Ket (ι j → Bool)} (unit : ∀ j, IsState (σ j)) : IsState (productKet σ) :=
  (outcomeProb_true _).symm.trans (by simp only [outcomeProb_productKet unit, Law.pr_true])

/-- Circuits on separate qubits, run one after another. -/
theorem Realizes.exists_parallel {U : ∀ j, G → Op (ι j → Bool)} {size : J → ℕ} (each : ∀ j, A.Realizes 0 (U j) (size j) Q)
    (σ : ∀ j, Ket (ι j → Bool)) (S : Finset J) : ∃ V, A.Realizes 0 V (∑ j ∈ S, size j) (S.card * Q) ∧
      ∀ g, V g *ᵥ productKet σ = productKet fun j => if j ∈ S then U j g *ᵥ σ j else σ j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, Realizes.one.mono le_rfl (Nat.zero_le _), fun _ => by simp⟩
  | insert j S new ih =>
    obtain ⟨V, realizes, acts⟩ := ih
    refine ⟨_, (((each j).onWires (Embedding.sigmaMk j)).mul realizes).mono (Finset.sum_insert new).ge
      (by simp [new, Nat.succ_mul, Nat.add_comm]), fun g => ?_⟩
    rw [← mulVec_mulVec, acts, onWires_mulVec_productKet]
    refine congrArg productKet (funext fun k => ?_)
    rcases eq_or_ne k j with rfl | ne
    exacts [by simp [new], by simp [ne]]

end Product

/-! ## A classical circuit decides -/

/-- The operator is applied, and the outcome of measuring all qubits is given to a classical circuit. -/
theorem Realizes.isTest_decide {ι : Type} [Fintype ι] [DecidableEq ι] {U : G → Op (ι → Bool)} (h : A.Realizes 0 U s Q)
    {σ : Ket (ι → Bool)} (unit : IsState σ) {f : (ι → Bool) → Bool} (circuit : HasCirc f t) :
    A.IsTest (s + card ι + 153 * t + 20) Q fun g => outcomeProb (U g *ᵥ σ) (f · = true) := by
  have decides : A.Computes 0 (fun _ x (_ : Unit) => f x) _ 0 := .of_hasCirc (.pi_const fun _ => circuit)
  refine (((decides.realizes.mul (h.onWires .inl)).isNearTest (unit.sideBySide isState_zeros) (.inr ())).isTest.mono
    (by simp; omega) (by simp)).congr fun g => ?_
  rw [← mulVec_mulVec, onWires_inl_sideBySide, outcomeProb_xorOracle]

/-- Several distinguishers are run independently, and a classical circuit with `t` gates combines their verdicts. -/
theorem IsTest.combine {p : J → G → ℝ} (each : ∀ j, A.IsTest s Q (p j)) (unitary : A.HasUnitaryOracles) {f : (J → Bool) → Bool}
    (circuit : HasCirc f t) :
    A.IsTest (card J * s + 153 * t + 20) (card J * Q) fun g => (Law.pi fun j => coin (p j g)).pr (f · = true) := by
  choose choice small accepts using each
  have start (D : AdvisedCircuit A.arity) : IsState (inputState Empty.elim D.advice) :=
    (isState_ket _).sideBySide D.advice_isState
  have final (D : AdvisedCircuit A.arity) (g : G) := (Circuit.isUnitary unitary D.circuit g).isState_mulVec (start D)
  let verdict (g : G) (D : AdvisedCircuit A.arity) : Law Bool := (final D g).law.map (· (D.output ()))
  have coins (j : J) (g : G) : coin (p j g) = (choice j).bind (verdict g) := by
    rw [← Law.map_id ((choice j).bind _), Law.map_eq_coin, accepts]
    simp only [Law.pr_bind, verdict, Law.pr_map, IsState.pr_law]
    rfl
  simp only [coins, Law.pi_bind, Law.pr_bind]
  refine .ex _ fun D mem => ?_
  replace small (j : J) := small j (D j) (Law.mem_support_pi.1 mem j)
  obtain ⟨V, realizes, acts⟩ := Realizes.exists_parallel
    (fun j => (Realizes.circuit unitary (D j).circuit).mono le_rfl (small j).2)
    (fun j => inputState Empty.elim (D j).advice) .univ
  have outputs := circuit.comp_proj (f := fun (y : (Σ j, Empty ⊕ Fin (D j).ancillas) → Bool) j => y ⟨j, (D j).output ()⟩)
    (.pi fun _ => .apply _)
  refine ((realizes.isTest_decide (isState_productKet fun j => start (D j)) outputs).mono ?_ le_rfl).congr fun g => ?_
  · simpa [OracleCircuitAlgorithm.size, Finset.sum_add_distrib] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (small j).1
  · simp only [acts, Finset.mem_univ, ite_true, outcomeProb_productKet fun j => final (D j) g, verdict]
    rw [Law.pi_map, Law.pr_map]

end TwoWeak.Access
