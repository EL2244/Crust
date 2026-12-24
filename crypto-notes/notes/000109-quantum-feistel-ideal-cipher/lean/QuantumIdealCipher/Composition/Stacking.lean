import QuantumIdealCipher.Composition.Memories
import QuantumIdealCipher.Composition.Substitution

/-! # One machine on top of another

A distinguisher calls a machine `S`, which may be an attacker or a simulator, and its queries are answered by a
simulator `S'`. The machine in the middle can be counted with `S'`, which gives one sequence of circuits, or with the
distinguisher, which gives one distinguisher. This is the whole argument behind composition and transitivity. -/

noncomputable section
namespace QuantumIdealCipher.UniversalSimulator
open Matrix Shared.Quantum
open scoped Kronecker

/-- The number of queries, on `k` qubits each, in the first `j` calls. -/
def before (S : UniversalSimulator) (k j : ℕ) : ℕ := ∑ i ∈ Finset.range j, ((S.call i).tidy k).queries

theorem before_succ (S : UniversalSimulator) (k j : ℕ) :
    S.before k (j + 1) = S.before k j + ((S.call j).tidy k).queries := Finset.sum_range_succ ..

theorem before_add_le (S : UniversalSimulator) (k : ℕ) {j q : ℕ} (lt : j < q) :
    S.before k j + ((S.call j).tidy k).queries ≤ S.before k q :=
  (S.before_succ k j).ge.trans (Finset.sum_le_sum_of_subset (Finset.range_mono lt))

/-- `S` with its queries answered by `S'`. The calls to `S` have `o` qubits, and those to `S'` have `k`. -/
def stack (o k : ℕ) (S S' : UniversalSimulator) : UniversalSimulator :=
  ⟨fun j => ((S.call j).tidy k).subst o k S'.call (S.before k j)⟩

section
open Complexity
variable {S S' : ℕ → UniversalSimulator} {o k : ℕ → ℕ}

theorem Generated.polyTime_before (generated : Generated S) (hk : PolyTime k) :
    PolyTime fun p : ℕ × ℕ => (S p.1).before (k p.1) p.2 := by
  unfold Generated at generated
  polytime

theorem Generated.stack (generated : Generated S) (ho : PolyTime o) (hk : PolyTime k) (generated' : Generated S') :
    Generated fun n => stack (o n) (k n) (S n) (S' n) := by
  unfold Generated at *
  simp only [UniversalSimulator.stack]
  polytime

end

variable {Q P R X Y X' Y' : Type} [Fintype Q] [DecidableEq Q] [Layout Q] [Fintype P] [DecidableEq P] [Layout P]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Layout X] [Fintype Y] [DecidableEq Y] [Layout Y]
  [AddCommGroup Y] [Layout X'] [Layout Y'] [AddCommGroup Y'] (S : UniversalSimulator) (fullQ : FullLayout Q) {m : ℕ}

/-- Call number `j` of `S`, on `m` qubits of memory, when the oracle `Z` answers its queries. -/
def callAtop (full : FullLayout P) (m : ℕ) (Z : StatefulOracle P) (j : ℕ) : Op ((Q × (Fin m → Bool)) × Z.Memory) :=
  let e := (Equiv.ofBijective _ (fullQ.ancillas m)).prodCongr (.refl Z.Memory)
  (((S.call j).tidy (width P)).withMemory (width Q + m) (rawCall full Z) (S.before (width P) j)).submatrix e e

/-- `S` and the oracle `Z` beneath it, as one oracle. -/
@[reducible] def atop (full : FullLayout P) (m : ℕ) (Z : StatefulOracle P) : StatefulOracle Q :=
  layered Z zeros (S.callAtop fullQ full m Z)

theorem isValid_atop (full : FullLayout P) {Z : StatefulOracle P} (valid : Z.IsValid) :
    (S.atop fullQ full m Z).IsValid :=
  isValid_layered valid (isState_ket _) fun _ =>
    isUnitary_reindex (Code.isUnitary_withMemory (fun j => isUnitary_reindex (valid.call_isUnitary j) _) ..) _

variable (D : QueryAlgorithm (Q ⊕ R) Bool) (below : ∀ j < D.queries, (S.call j).Below (width Q + m))

include below in
/-- The distinguisher can run `S` herself. -/
theorem exists_running_atop (full : FullLayout P) :
    ∃ D' : QueryAlgorithm (P ⊕ R) Bool, D'.queries = D.queries * (S.before (width P) D.queries + 1) ∧
      ∀ (Z : StatefulOracle P) (O), Z.IsValid → IsUnitary O →
        measuredAcceptance D' Z O = measuredAcceptance D (S.atop fullQ full m Z) O := by
  have := full.inhabited
  obtain ⟨D', queries, same⟩ := exists_inlined (K := {Z : StatefulOracle P // Z.IsValid} × {O : Op R // IsUnitary O})
    (S := (·.1.1)) (O := (·.2.1)) (n := S.before (width P) D.queries + 1) (·.1.2) (·.2.2) D (start := zeros)
    (isState_ket _) (S.callAtop fullQ full m ·.1.1) (·.2.1) (S.before (width P)) rfl
    (left := fun j lt => by
      rw [before_succ]
      exact ((Code.performs_calls full (below j lt).tidy (Code.tidy_tidy _) _).clean (fullQ.ancillas m).1
        fun k => .submatrix _ ((Equiv.ofBijective _ (fullQ.ancillas m)).prodCongr (.refl _))).mono
        (by have := S.before_add_le (width P) lt; omega))
    (right := fun j => Performs.ask.mono (by omega))
  exact ⟨D', queries, fun Z O valid unitary => same (⟨Z, valid⟩, ⟨O, unitary⟩)⟩

include below in
/-- Over a function, it is `S` with that function as its oracle. -/
theorem acceptance_atop_memoryless (full : FullLayout (X × Y)) (f : X → Y) {O : Op R} (unitary : IsUnitary O) :
    measuredAcceptance D (S.atop fullQ full m (memoryless (standardOracle f))) O =
      measuredAcceptance D (S.withOracle D.queries f) O := by
  rw [S.acceptance_eq_withQubits full fullQ f le_rfl below unitary]
  refine measuredAcceptance_of_actsOn D (S.isValid_withQubits full fullQ f m)
    (S.isValid_atop fullQ full (isValid_memoryless (isUnitary_standardOracle f))) unitary (ι := (·, ()))
    (fun _ _ h => congrArg Prod.fst h) (by simp) fun j _ => ?_
  have gate (j) : ActsOn (rawCall full (memoryless (standardOracle f)) j) (·, ()) (queryGate f).matrix :=
    (actsOn_rawCall full _ j).restrict ((Equiv.injective _).prodMap Function.injective_id)
      ((ActsOn.left _ ()).trans (actsOn_queryGate full f))
  have circuit := Code.actsOn_withMemory (N := width Q + m) (O := queryGate f) gate
    ((S.call j).tidy (queryGate f).arity) (S.before (width (X × Y)) j)
  rw [Code.matrix_tidy] at circuit
  let bits := Equiv.ofBijective _ (fullQ.ancillas m)
  exact (((ActsOn.reindex _ ((Equiv.prodAssoc ..).symm.trans (bits.prodCongr (.refl _)))).trans circuit).trans
    (.submatrix _ bits)).congr fun p => (Equiv.symm_apply_eq _).2 rfl

include below in
/-- Over a simulator, it is the stack of the two. -/
theorem acceptance_atop_simulator (full : FullLayout P) (full' : FullLayout (X' × Y')) {S' : UniversalSimulator}
    {m' : ℕ} (below' : ∀ j < S.before (width P) D.queries, (S'.call j).Below (width P + m')) (f : X' → Y') {O : Op R}
    (unitary : IsUnitary O) : measuredAcceptance D (S.atop fullQ full m (S'.withQubits m' f)) O =
      measuredAcceptance D ((stack (width Q) (width P) S S').withOracle D.queries f) O := by
  obtain ⟨size, room, fits⟩ := (stack (width Q) (width P) S S').exists_below D.queries (width Q) (2 * (m + m'))
  rw [acceptance_eq_withQubits _ full' fullQ f le_rfl fits unitary]
  refine (measuredAcceptance_of_actsOn D (S.isValid_atop fullQ full (S'.isValid_withQubits full' full f m'))
    (isValid_withQubits _ full' fullQ f size) unitary (Code.weave_injective room) (fun μ => ?_) fun j lt => ?_).symm
  · refine .trans ?_ (congrFun (tensor_ket ..) μ).symm
    exact ket_apply_congr ((Code.weave_injective room).eq_iff' Code.weave_false)
  have acts := Code.actsOn_subst (O := queryGate f) (body := S'.call) (j := S.before (width P) j) room
    (below j lt).tidy (Code.tidy_tidy _) fun i hi => below' i (hi.trans_le (S.before_add_le _ lt))
  have inner : (fun i => (S'.call i).asOracle (queryGate f) (width P) m') = rawCall full (S'.withQubits m' f) := by
    ext i a b
    exact congrArg₂ (fun u v => (S'.call i).matrix (queryGate f) _ (Fin.append u a.2) (Fin.append v b.2))
      (Equiv.ofBijective_apply_symm_apply _ full _).symm (Equiv.ofBijective_apply_symm_apply _ full _).symm
  rw [inner] at acts
  let e := (Equiv.ofBijective _ (fullQ.ancillas m)).prodCongr (.refl (Fin m' → Bool))
  exact (ActsOn.submatrix _ (.ofBijective _ (fullQ.ancillas size))).restrict (Equiv.injective _)
    ((acts.trans (.submatrix _ ((Equiv.prodAssoc ..).symm.trans e))).congr fun p => Code.weave_append ..)

include fullQ in
/-- The distinguisher together with `S` is one distinguisher, both against a function and against `S'`. -/
theorem exists_running (full : FullLayout (X × Y)) (full' : FullLayout (X' × Y')) (S' : UniversalSimulator) :
    ∃ D' : QueryAlgorithm (X × Y ⊕ R) Bool, D'.queries = D.queries * (S.before (width (X × Y)) D.queries + 1) ∧
      ∀ O, IsUnitary O →
        (∀ f : X → Y, measuredAcceptance D' (memoryless (standardOracle f)) O =
          measuredAcceptance D (S.withOracle D.queries f) O) ∧
        ∀ f : X' → Y', measuredAcceptance D' (S'.withOracle D'.queries f) O =
          measuredAcceptance D ((stack (width Q) (width (X × Y)) S S').withOracle D.queries f) O := by
  obtain ⟨m, -, below⟩ := S.exists_below D.queries (width Q) 0
  obtain ⟨D', queries, runs⟩ := S.exists_running_atop fullQ D below full
  refine ⟨D', queries, fun O unitary => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [runs _ O (isValid_memoryless (isUnitary_standardOracle f)) unitary,
      S.acceptance_atop_memoryless fullQ D below full f unitary]
  · obtain ⟨m', -, below'⟩ := S'.exists_below (D'.queries + S.before (width (X × Y)) D.queries) (width (X × Y)) 0
    rw [S'.acceptance_eq_withQubits full' full f le_rfl (fun j lt => below' j (by omega)) unitary,
      runs _ O (S'.isValid_withQubits full' full f m') unitary,
      S.acceptance_atop_simulator fullQ D below full full' (fun j lt => below' j (by omega)) f unitary]

end QuantumIdealCipher.UniversalSimulator
