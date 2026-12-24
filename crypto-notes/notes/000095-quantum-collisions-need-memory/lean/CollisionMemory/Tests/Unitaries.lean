import CollisionMemory.Tests.Statements
import CollisionMemory.Model.Cutting
import CollisionMemory.Model.Outputs
import Shared.Quantum.Queries.Basic

/-! # The model contains the usual query algorithms -/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset
open scoped Kronecker
variable {X Y L Out : Type} [Fintype X] [Fintype L] [DecidableEq L] [Fintype Out]

/-- An oracle is a query if it leaves the position of a basis state alone and looks only at the value there. -/
theorem exists_query (position : L → X) (O : (X → Y) → Op L) (unitary : ∀ f, IsUnitary (O f))
    (keeps : ∀ f a b, position a ≠ position b → O f a b = 0)
    (looks : ∀ f a b, O (fun _ => f (position b)) a b = O f a b) : ∃ Q : Query X Y L, ∀ f, Q.op f = O f := by
  refine ⟨⟨fun j => proj fun a => position a = j, fun _ => isProjection_proj _, ?_, fun _ y => O fun _ => y,
    fun _ _ => unitary _, fun j y => ?_⟩, fun f => ?_⟩
  · exact (isPOVM_proj position).sum_eq_one
  · ext a b
    rw [Shared.Quantum.proj, mul_diagonal, diagonal_mul]
    by_cases h : position a = position b
    · rw [h, mul_comm]
    · rw [keeps _ a b h, zero_mul, mul_zero]
  · ext a b
    simp only [Query.op, Matrix.sum_apply, Shared.Quantum.proj, mul_diagonal]
    rw [sum_eq_single (position b) (fun j _ ne => by rw [ite_eq_right ne.symm, mul_zero]) (by simp), ite_eq_left rfl, mul_one, looks]

/-- The algorithm that tosses no coins. -/
def Program.toAlgorithm (P : Program X Y Out) : Algorithm X Y Out := Law.pure P

theorem Program.eq_of_mem_support {P P' : Program X Y Out} (h : P' ∈ Law.support P.toAlgorithm) : P' = P :=
  mem_singleton.1 (Law.support_pure P ▸ h)

theorem Program.toAlgorithm_within {P : Program X Y Out} {T S : ℕ} (queries : P.queries ≤ T)
    (space : Fintype.card P.Memory ≤ 2 ^ S) : P.toAlgorithm.Within T S :=
  ⟨fun _ h => eq_of_mem_support h ▸ queries, fun _ h => eq_of_mem_support h ▸ space⟩

/-- The program that measures everything in the standard basis. -/
abbrev Computation.measuring (A : Computation X Y) (T : ℕ) (out : A.Memory × (Fin (T + 1) → A.Entry) → Out) : Program X Y Out :=
  ⟨A, T, _, isPOVM_proj out⟩

theorem Computation.prob_measuring (A : Computation X Y) (T : ℕ) (out : A.Memory × (Fin (T + 1) → A.Entry) → Out)
    (f : X → Y) (E : Out → Prop) : (A.measuring T out).prob f E = outcomeProb (A.state T f) fun z => E (out z) :=
  ((A.measuring T out).prob_eq 1 out (fun _ => by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]) f E).trans
    (congrArg (outcomeProb · _) (one_mulVec _))

/-- Unitaries between the queries make an algorithm that writes nothing to the record. -/
theorem Query.exists_algorithm (Q : Query X Y L) {start : Ket L} (unit : IsState start) {U : ℕ → Op L}
    (unitary : ∀ t, IsUnitary (U t)) (out : L → Out) (T : ℕ) {S : ℕ} (space : Fintype.card L ≤ 2 ^ S) :
    ∃ A : Algorithm X Y Out, A.Within T S ∧ (∀ P ∈ Law.support A, Subsingleton P.Entry) ∧
      ∀ f E, A.prob f E = outcomeProb (evolve (fun t => U t * Q.op f) T *ᵥ start) fun a => E (out a) := by
  let B : Computation X Y := ⟨L, Unit, fun p => start p.1, (normSq_comp_equiv start (Equiv.prodPUnit _)).trans unit,
    fun _ => Q, fun t => of fun p => U t p.1, fun t => isIsometry_of_normSq fun ψ =>
      (normSq_comp_equiv (U t *ᵥ ψ) (Equiv.prodPUnit _)).trans ((unitary t).normSq_mulVec ψ)⟩
  have same (f : X → Y) (t : ℕ) : B.state t f = fun z => (evolve (fun t => U t * Q.op f) t *ᵥ start) z.1 := by
    induction t with
    | zero => rw [evolve_zero, one_mulVec]; rfl
    | succ t ih =>
      rw [evolve_succ_mulVec]
      exact funext fun z => congrArg (fun ψ : Ket (B.Memory × (Fin (t + 1) → B.Entry)) =>
        ((U t * Q.op f) *ᵥ fun m => ψ (m, Fin.init z.2)) z.1) ih
  let P := B.measuring T fun z => out z.1
  refine ⟨P.toAlgorithm, P.toAlgorithm_within le_rfl space,
    fun _ h => Program.eq_of_mem_support h ▸ inferInstanceAs (Subsingleton Unit),
    fun f E => (B.prob_measuring T _ f E).trans ?_⟩
  have : Unique (Fin (T + 1) → B.Entry) := ⟨⟨fun _ => ()⟩, fun _ => rfl⟩
  rw [same, outcomeProb_eq_sum_snd, Fintype.sum_unique]

theorem covers_unitaries : CoversUnitaries := by
  intro X Y Out _ _ _ _ _ _ A S space
  obtain ⟨Q, hQ⟩ := exists_query (fun z : (X × Y) × A.Work => z.1.1) (fun f : X → Y => standardOracle f ⊗ₖ (1 : Op A.Work))
    (fun f => (isUnitary_standardOracle f).kronecker isUnitary_one)
    (fun f a b ne => by simp [standardOracle, basisMap, Prod.ext_iff, ne]) fun _ _ _ => rfl
  obtain ⟨B, within, -, prob⟩ := Q.exists_algorithm A.start_isState A.step_isUnitary A.output A.queries space
  simp only [hQ] at prob
  exact ⟨B, within, prob⟩

theorem covers_parallel : CoversParallel := by
  intro X Y Out _ _ _ _ _ _ w A S space
  let shift (F : (Fin w → X) → Fin w → Y) (q : Fin w → X × Y) : Fin w → X × Y :=
    fun i => ((q i).1, (q i).2 + F (fun i => (q i).1) i)
  have injective (F) : Function.Injective (shift F) :=
    Function.LeftInverse.injective (g := fun q i => ((q i).1, (q i).2 - F (fun i => (q i).1) i)) fun q => by simp [shift]
  obtain ⟨Q, hQ⟩ := exists_query (fun (z : (Fin w → X × Y) × A.Work) i => (z.1 i).1)
    (fun F => basisMap (shift F) ⊗ₖ (1 : Op A.Work))
    (fun F => (isIsometry_basisMap (injective F)).kronecker isUnitary_one)
    (fun F a b ne => by
      rw [kroneckerMap_apply, basisMap_apply, ite_eq_right fun eq => ne (by rw [eq]), zero_mul]) fun _ _ _ => rfl
  obtain ⟨B, within, -, prob⟩ := Q.exists_algorithm A.start_isState A.step_isUnitary A.output A.queries space
  have round (f : X → Y) : basisMap (shift (f ∘ ·)) = parallel w (standardOracle f) := by
    ext a b
    simp only [parallel, tensorPi_apply, standardOracle, basisMap_apply, prod_boole, mem_univ, forall_const, funext_iff]
    rfl
  exact ⟨B, within, fun f E => by rw [prob, hQ, round]; rfl⟩

end CollisionMemory
