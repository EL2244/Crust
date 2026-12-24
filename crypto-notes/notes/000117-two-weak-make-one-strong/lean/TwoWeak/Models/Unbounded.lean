import TwoWeak.Circuits.Tests
import TwoWeak.Definitions.Statistical
import TwoWeak.Models.Universality
import Shared.Quantum.Circuits.Queries

/-!
# Circuits of unbounded size are query algorithms

The distinguishers of Part I apply arbitrary unitaries between their queries, and those of Part II are circuits. As every unitary
has a circuit, the two models differ only in the bound on the size.
-/

noncomputable section
namespace TwoWeak.Models
open Function Matrix Shared.Quantum
open scoped Kronecker
variable {X R Name G : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {A : Access Name G}

/-- Finitely many elements have circuits of a common size. -/
theorem exists_hasCircuitSize [Finite Name] (unitary : A.HasUnitaryOracles) (S : Finset G) :
    ∃ c, 0 < c ∧ ∀ μ : Law G, μ.support ⊆ S → A.HasCircuitSize c μ := by
  choose size circuit using fun g a => hasCircuit_of_isUnitary (unitary g a)
  obtain ⟨c, le⟩ := Finite.exists_le fun x : S × Name => size x.1 x.2 + A.arity x.2
  refine ⟨c + 1, c.succ_pos, fun μ inside g member a => ?_⟩
  have : size g a + A.arity a ≤ c := le (⟨g, inside member⟩, a)
  obtain ⟨C, length, -, implements⟩ := (circuit g a).mono (s' := c + 1) (a' := c + 1) (by omega) (by omega) le_rfl
  exact ⟨by omega, C, length, implements⟩

theorem within_mul_self {E : Matrix X R ℂ} (hE : IsIsometry E) (M : Op R) : within E M * E = E * M := by
  rw [within, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hE.conjTranspose_mul, Matrix.mul_one, Matrix.mul_sub,
    Matrix.mul_one, add_sub_cancel]

theorem outcomeProb_basisMap {E : R → X} (injective : Injective E) (ψ : Ket R) (P : X → Prop) :
    outcomeProb (basisMap E *ᵥ ψ) P = outcomeProb ψ fun r => P (E r) := by
  have : proj P * basisMap E = basisMap E * proj fun r => P (E r) := by
    ext x r
    by_cases same : x = E r <;> simp [proj, basisMap_apply, same]
  rw [outcomeProb_eq_normSq, outcomeProb_eq_normSq, mulVec_mulVec, this, ← mulVec_mulVec,
    (isIsometry_basisMap injective).normSq_mulVec]

/-- A distinguisher of Part I is a circuit of some size, with the same number of queries. -/
theorem isTest_of_queryAlgorithm (a : Name) (D : QueryAlgorithm (Block (A.arity a)) Bool) :
    ∃ s, A.IsTest s D.queries fun g => D.acceptance (A.oracle g a) := by
  -- There is one qubit for each basis vector of the workspace.
  let E (z : Block (A.arity a) × D.Work) : Fin (A.arity a) ⊕ D.Work → Bool := Sum.elim z.1 (· = z.2)
  have injective : Injective E := fun z z' same =>
    Prod.ext (funext fun i => congrFun same (.inl i)) (by simpa [E] using congrFun same (.inr z.2))
  have isometry := isIsometry_basisMap injective
  have embed (φ : Ket _) (w : D.Work) : basisMap E *ᵥ tensor φ (ket w) = sideBySide φ (ket fun v => decide (v = w)) := by
    ext z
    have split (x w') : z = E (x, w') ↔ z ∘ .inl = x ∧ z ∘ .inr = fun v => decide (v = w') := by simp [E, funext_iff]
    simp [mulVec, dotProduct, basisMap_apply, Fintype.sum_prod_type, ket_apply, sideBySide, split, ite_and]
  let U (g : G) : ℕ → Op _ := evolve fun t => within (basisMap E) (D.step t) * onWires Embedding.inl (A.oracle g a)
  have query (O : Op (Block (A.arity a))) : onWires Embedding.inl O * basisMap E = basisMap E * O ⊗ₖ (1 : Op D.Work) :=
    ext_ket fun (x, w) => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← tensor_ket, kronecker_mulVec_tensor, one_mulVec, embed, embed,
        onWires_inl_sideBySide]
  have follows (g : G) (t : ℕ) : U g t *ᵥ basisMap E *ᵥ D.start = basisMap E *ᵥ D.state (A.oracle g a) t := by
    induction t with
    | zero => simp [U]
    | succ t ih =>
      rw [evolve_succ_mulVec, ih, D.state_succ, mulVec_mulVec, Matrix.mul_assoc, query, ← Matrix.mul_assoc,
        within_mul_self isometry]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
  have circuit (t : ℕ) : ∃ s b, OracleImplementable (gatesOn 2) A.oracle (U · t) s t b := by
    induction t with
    | zero => exact ⟨0, 0, .const (.one (d := 0))⟩
    | succ t ih =>
      obtain ⟨s, b, before⟩ := ih
      obtain ⟨c, step⟩ := hasCircuit_of_isUnitary (isUnitary_within isometry (D.step_isUnitary t))
      exact ⟨_, _, (((OracleImplementable.const step).mul (.query (a := 0) a .inl)).mul before).mono le_rfl (by omega) le_rfl⟩
  let verdict (z : Fin (A.arity a) ⊕ D.Work → Bool) (_ : Unit) : Bool := Function.extend E D.output (fun _ => false) z
  obtain ⟨s, b, run⟩ := circuit D.queries
  obtain ⟨c, write⟩ := hasCircuit_of_isUnitary (isUnitary_xorOracle verdict)
  obtain ⟨C, -, few, applies⟩ := (OracleImplementable.const write).mul (run.onWires Embedding.inl)
  have start := ((isometry.isState_mulVec D.start_isState).sideBySide (isState_zeros (ι := Unit))).sideBySide
    (isState_zeros (ι := Fin (max c b)))
  refine ⟨_, (Access.isTest_circuit C start (.inl (.inr ())) le_rfl (by omega)).congr fun g => ?_⟩
  rw [(applies g).mulVec_eq]
  refine (outcomeProb_sideBySide_left _ isState_zeros fun z : _ ⊕ Unit → Bool => z (.inr ()) = true).trans ?_
  rw [← mulVec_mulVec, onWires_inl_sideBySide, outcomeProb_xorOracle, follows, outcomeProb_basisMap injective]
  simp only [verdict, injective.extend_apply]
  rfl

/-- Against circuits of every size, the security of Part II is that of Part I. -/
theorem pseudorandom_iff_secure [Finite G] [Nonempty G] {A : Access Unit G} (unitary : A.HasUnitaryOracles)
    (mean : A.mean = (unif G).ex) (Q : ℕ) (ε : ℝ) (μ : Law G) :
    (∀ s, A.Pseudorandom s Q ε μ) ↔ Secure (A.oracle · ()) Q ε μ := by
  simp only [Access.Pseudorandom, Access.advantage, mean]
  refine ⟨fun secure D few => ?_, fun secure s p test => ?_⟩
  · obtain ⟨s, test⟩ := isTest_of_queryAlgorithm (A := A) () D
    exact secure s _ (test.mono le_rfl few)
  · refine test.induction (P := fun p => |μ.ex p - (unif G).ex p| ≤ ε) (fun ι _ _ C σ i unit _ few => ?_) fun _ ω f each => ?_
    · obtain ⟨D, queries, prob⟩ := (QOracleCircuit.queryImplements (invertibleGates_gatesOn 2).unitary
        (fun _ => QueryImplements.oracle (A.oracle · ())) C).exists_algorithm unit (· i)
      simpa only [advantage, QueryAlgorithm.acceptance, prob] using secure D (by omega)
    · rw [μ.ex_comm, (unif G).ex_comm, ← Law.ex_sub]
      exact (ω.abs_ex_le _).trans (ω.ex_le_const_support each)

end TwoWeak.Models
