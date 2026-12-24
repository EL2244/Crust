import Shared.Quantum.Algorithms.QueryChannels
import Shared.Quantum.Queries.PolynomialMethod
import Shared.Quantum.Compressed.Purified

/-! # Oracles with a memory, simulators and channels

This file tests `StatefulOracle`, `probAgainst`, `Simulator` and `QueryChannel`. The memory lasts from call to call, the numbers
need not be probabilities for an oracle that is not valid, a simulator learns of its oracle only by queries, and an algorithm is a channel
without input. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumQueryMemory
open Matrix Finset Function
open scoped Kronecker

section Memory
variable {Q R F Out : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Fintype F] [DecidableEq F]

/-- `onOuter` leaves the middle register alone. -/
theorem onOuter_basisMap {W M : Type} [DecidableEq W] [DecidableEq M] (f : Q × M → Q × M) :
    onOuter (W := W) (basisMap f) = basisMap fun z => (((f (z.1.1, z.2)).1, z.1.2), (f (z.1.1, z.2)).2) := by
  ext a b
  by_cases h : a.1.2 = b.1.2 <;> simp [onOuter, basisMap_apply, Prod.ext_iff, h]

/-- The oracle that exchanges the query with its memory, which first holds `m`. -/
@[reducible] def exchange (m : Q) : StatefulOracle Q := { Memory := Q, start := ket m, call := fun _ => basisMap Prod.swap }

/-- Starts with `q` in the query register, calls the oracle `t` times and does nothing else. -/
@[reducible] def idle (q : Q) (t : ℕ) : QueryAlgorithm Q Q where
  Work := Unit
  queries := t
  start := ket (q, ())
  start_isState := isState_ket _
  step _ := 1
  step_isUnitary _ := isUnitary_one
  output := Prod.fst

/-- The memory lasts from call to call: the first call returns `m`, and the second returns what the first was given. -/
theorem exchange_remembers (m q : Q) : (exchange m).IsValid ∧
    (idle q 1).probAgainst (exchange m) (· = m) = 1 ∧ (idle q 2).probAgainst (exchange m) (· = q) = 1 := by
  refine ⟨⟨isState_ket _, fun _ => isIsometry_basisMap Prod.swap_injective⟩, ?_, ?_⟩ <;>
  · simp only [QueryAlgorithm.probAgainst, QueryAlgorithm.jointState_succ, QueryAlgorithm.jointState_zero, one_kronecker_one,
      one_mulVec, tensor_ket, onOuter_basisMap, basisMap_mulVec_ket]
    exact (outcomeProb_ket _ _).trans (ite_eq_left rfl)

/-- Without `IsValid` the numbers need not be probabilities: against an oracle whose memory starts at the zero vector,
every event has the value 0. -/
theorem probAgainst_eq_zero (A : QueryAlgorithm Q Out) (S : StatefulOracle Q) (start : S.start = 0) (E : Out → Prop) :
    A.probAgainst S E = 0 := by
  have : tensor A.start S.start = 0 := funext fun _ => by simp [start]
  simp [QueryAlgorithm.probAgainst, QueryAlgorithm.jointState, this, outcomeProb]

/-- In `S.beside O`, the left interface is `S`, the right one is `O` and leaves the memory alone, and they do not mix. -/
theorem beside_call (S : StatefulOracle Q) (O : Op R) (t : ℕ) (q q' : Q) (r r' : R) (m m' : S.Memory) :
    (S.beside O).call t (.inl q, m) (.inl q', m') = S.call t (q, m) (q', m') ∧
    (S.beside O).call t (.inr r, m) (.inr r', m') = (if m = m' then O r r' else 0) ∧
    (S.beside O).call t (.inl q, m) (.inr r', m') = 0 ∧ (S.beside O).call t (.inr r, m) (.inl q', m') = 0 :=
  ⟨rfl, by simp [either, one_apply], rfl, rfl⟩

/-- The simulator that passes each call on to its own oracle. -/
@[reducible] def passOn (q : Q) : Simulator Q Q where
  Memory := Unit
  start := ket (q, ())
  start_isState := isState_ket _
  queries := 1
  step _ := basisMap fun z => (z.2.1, z.1, z.2.2)
  step_isUnitary _ := isIsometry_basisMap (Involutive.injective fun _ => rfl)

/-- With the simulator `passOn`, the ideal world for `O` is the real world in which the primitive is `O`. -/
theorem passOn_ideal_eq_real (q : Q) (O : Op Q) (O' : Op R) (A : QueryAlgorithm (Q ⊕ R) Out) (E : Out → Prop) :
    A.probAgainst (((passOn q).withOracle O).beside O') E = A.prob (either O O') E := by
  have call (t : ℕ) : ((passOn q).withOracle O).call t = O ⊗ₖ 1 := by
    let e : Equiv.Perm (Q × Q × Unit) := ⟨fun z => (z.2.1, z.1, z.2.2), fun z => (z.2.1, z.1, z.2.2), fun _ => rfl, fun _ => rfl⟩
    change (basisMap e * (1 : Op Q) ⊗ₖ (O ⊗ₖ (1 : Op Unit)) * 1) * basisMap e = _
    refine ext_ket fun z => funext fun w => ?_
    rw [Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, basisMap_mulVec_ket, basisMap_equiv_mulVec]
    simp [e, one_apply, Prod.ext_iff, mul_comm]
  refine A.probAgainst_of_stateless (passOn q).start_isState (fun t => ?_) E
  ext ⟨u | u, m⟩ ⟨v | v, m'⟩
  · exact congrFun₂ (call t) (u, m) (v, m')
  · exact (zero_mul _).symm
  · exact (zero_mul _).symm
  · rfl

/-- A call to a simulator depends on its oracle as `queries` queries do: the degree grows by at most that factor. -/
theorem degreeIn_simulator {Ω X : Type} {Y : X → Type} {table : Ω → ∀ x, Y x} {d : ℕ} {O : Ω → Op F}
    (h : DegreeIn table d O) (S : Simulator Q F) (t : ℕ) :
    DegreeIn (M := Op (Q × F × S.Memory)) table (d * S.queries) fun ω => (S.withOracle (O ω)).call t :=
  (DegreeIn.evolve (U := fun s ω => S.step (s + 1) * (1 : Op Q) ⊗ₖ (O ω ⊗ₖ (1 : Op S.Memory)))
    (fun s => h.map (fun P => S.step (s + 1) * (1 : Op Q) ⊗ₖ (P ⊗ₖ (1 : Op S.Memory))) fun _ _ => by
      rw [add_kronecker, kronecker_add, Matrix.mul_add]) S.queries).map (· * S.step 0) fun _ _ => Matrix.add_mul _ _ _

/-- A simulator that makes no query does not depend on its oracle. -/
theorem withOracle_eq_of_no_queries (S : Simulator Q F) (h : S.queries = 0) (O O' : Op F) :
    S.withOracle O = S.withOracle O' := by
  simp [Simulator.withOracle, h]

/-- An algorithm with a classical output is a channel without input. (`HasQueryChannel.exists_algorithm` is the converse.) -/
theorem exists_queryChannel [Fintype Out] [DecidableEq Out] (A : QueryAlgorithm Q Out) :
    ∃ B : QueryChannel Q Unit Out, B.queries = A.queries ∧ ∀ O E, B.prob O 1 E = A.prob O E := by
  let B : QueryChannel Q Unit Out :=
    { Work := A.Work, Discarded := Q × A.Work, queries := A.queries, prepare := of fun z _ => A.start z
      prepare_isIsometry := by ext; simpa [braket_def, Matrix.mul_apply] using A.start_isState.braket_self
      step := A.step, step_isUnitary := A.step_isUnitary, finish := basisMap fun z => (A.output z, z)
      finish_isIsometry := isIsometry_basisMap fun _ _ h => (Prod.ext_iff.1 h).2 }
  refine ⟨B, rfl, fun O E => ?_⟩
  have one : (1 : Op Unit) = ketbra (ket ()) (ket ()) := by ext; simp [ketbra_apply]
  have final : B.isometry O *ᵥ ket () = basisMap (fun z => (A.output z, z)) *ᵥ A.state O A.queries := by
    rw [QueryChannel.isometry, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_ket]; rfl
  rw [QueryChannel.prob, QueryChannel.run, one, conj_ketbra, expectation_proj_traceRight, expectation_proj_ketbra, final]
  classical
  rw [QueryAlgorithm.prob, outcomeProb_eq, outcomeProb_eq]
  symm
  refine sum_of_injOn (fun z => (A.output z, z)) (fun _ _ _ _ h => (Prod.ext_iff.1 h).2) (fun _ _ => mem_univ _)
    (fun w _ hw => ?_) fun z _ => ?_
  · have : (basisMap (fun z => (A.output z, z)) *ᵥ A.state O A.queries) w = 0 :=
      sum_eq_zero fun z _ => mul_eq_zero_of_left (ite_eq_right fun e => hw ⟨z, by simp, e.symm⟩) _
    simp [this]
  · rw [basisMap_mulVec_image fun _ _ h => (Prod.ext_iff.1 h).2]

/-- Without a query, a channel does not depend on the oracle. -/
theorem run_eq_of_no_queries {In : Type} [Fintype In] [DecidableEq In] [Fintype Out] (C : QueryChannel Q In Out)
    (h : C.queries = 0) (O O' : Op Q) : C.run O = C.run O' := by
  ext1 ρ
  simp [QueryChannel.run, QueryChannel.isometry, h]

/-- What is discarded is lost: a channel that copies its input there measures it. -/
theorem discarding_measures (q : Q) : ∃ B : QueryChannel Q R R, B.queries = 0 ∧ ∀ O ρ, B.run O ρ = diagonal ρ.diag := by
  refine ⟨{ Work := R, Discarded := Q × R, queries := 0, prepare := basisMap fun r => (q, r)
            prepare_isIsometry := isIsometry_basisMap fun _ _ h => (Prod.ext_iff.1 h).2
            step := fun _ => 1, step_isUnitary := fun _ => isUnitary_one, finish := basisMap fun z => (z.2, z)
            finish_isIsometry := isIsometry_basisMap fun _ _ h => (Prod.ext_iff.1 h).2 }, rfl, fun O ρ => ?_⟩
  ext r s
  simp only [QueryChannel.run, QueryChannel.isometry, evolve_zero, Matrix.mul_one, basisMap_mul_basisMap, traceRight, of_apply,
    Matrix.mul_apply, conjTranspose_apply, basisMap_apply, Fintype.sum_prod_type, Function.comp_apply, Prod.mk.injEq]
  by_cases h : r = s <;> simp [h, diagonal_apply, ite_and, eq_comm, apply_ite (starRingEnd ℂ)]

end Memory

end Shared.Quantum.Sanity.QuantumQueryMemory
