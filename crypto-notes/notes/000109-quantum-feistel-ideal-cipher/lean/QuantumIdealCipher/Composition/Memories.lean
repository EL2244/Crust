import QuantumIdealCipher.Composition.RunningCircuits
import Shared.Quantum.Circuits.Measuring

/-! # The size of a universal simulator's memory does not matter

Its definition gives it a number of qubits that depends on `q`. It behaves in the same way with any number that is large
enough, so it learns nothing about `q`. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {Q R X Y : Type} [Layout Q] [Layout X] [Layout Y] [AddCommGroup Y] {N m o : ℕ}

/-- Further qubits that a circuit does not mention leave its matrix as it is. -/
theorem Code.matrix_append_unused {code : Code} (below : code.Below (o + m)) (O : QGate) {m' : ℕ} (ν : Fin m' → Bool)
    (u u' : Fin o → Bool) (μ μ' : Fin m → Bool) :
    code.matrix O (o + (m + m')) (Fin.append u (Fin.append μ ν)) (Fin.append u' (Fin.append μ' ν)) =
      code.matrix O (o + m) (Fin.append u μ) (Fin.append u' μ') := by
  let E : Fin (o + m) ↪ Fin (o + (m + m')) := Fin.castLEEmb (by omega)
  have assoc (u : Fin o → Bool) (μ : Fin m → Bool) (i) := (congrFun (Fin.append_assoc u μ ν) i).symm
  have front (u μ) : Fin.append u (Fin.append μ ν) ∘ E = Fin.append u μ :=
    funext fun i => (assoc u μ (i.castAdd m')).trans (Fin.append_left ..)
  have placed := matrix_rename (O := O) (ρ := id) E (fun _ => rfl) below
  rw [show code.rename id = code by simp [rename]] at placed
  rw [placed, onWires_of_agree, front, front]
  intro i outside
  obtain ⟨i, rfl⟩ := (finCongr (add_assoc o m m')).surjective i
  induction i using Fin.addCases with
  | left i => exact (outside ⟨i, rfl⟩).elim
  | right i => exact ((assoc ..).trans (Fin.append_right ..)).trans ((assoc ..).trans (Fin.append_right ..)).symm

namespace UniversalSimulator
variable (S : UniversalSimulator)

/-- The simulator, with `m` qubits. -/
@[reducible] def withQubits (m : ℕ) (f : X → Y) : StatefulOracle Q :=
  { Memory := Fin m → Bool, start := zeros, call := fun j => (S.call j).op f }

/-- The number of qubits that the definition gives it for `q` calls. -/
abbrev qubits (q : ℕ) : ℕ := ∑ j ∈ Finset.range q, ((S.call j).flatMap (·.2)).sum + 1

theorem below {q j : ℕ} (lt : j < q) (room : S.qubits q ≤ N) : (S.call j).Below N := fun g hg i hi =>
  calc i ≤ ((S.call j).flatMap (·.2)).sum := List.le_sum_of_mem (List.mem_flatMap.2 ⟨g, hg, hi⟩)
    _ ≤ ∑ j ∈ Finset.range q, ((S.call j).flatMap (·.2)).sum :=
      Finset.single_le_sum (f := fun j => ((S.call j).flatMap (·.2)).sum) (by simp) (Finset.mem_range.2 lt)
    _ < N := room

theorem exists_below (q o m : ℕ) : ∃ m' ≥ m, ∀ j < q, (S.call j).Below (o + m') :=
  ⟨m + S.qubits q, by omega, fun _ lt => S.below lt (by omega)⟩

variable [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] (full : FullLayout (X × Y)) (fullQ : FullLayout Q)
  (f : X → Y)
include full fullQ

theorem isValid_withQubits (m : ℕ) : (S.withQubits (Q := Q) m f).IsValid :=
  ⟨isState_ket _, fun _ =>
    isUnitary_reindex (Code.isUnitary_matrix (isUnitary_queryGate full.1 f) _) (.ofBijective _ (fullQ.ancillas m))⟩

theorem isValid_withOracle (q : ℕ) : (S.withOracle (Q := Q) q f).IsValid := by
  refine ⟨isState_ket _, fun j => ?_⟩
  dsimp only
  split_ifs
  exacts [(S.isValid_withQubits full fullQ f _).call_isUnitary j, isUnitary_one]

theorem acceptance_eq_withQubits {D : QueryAlgorithm (Q ⊕ R) Bool} {q : ℕ} (few : D.queries ≤ q)
    (below : ∀ j < D.queries, (S.call j).Below (width Q + m)) {O : Op R} (unitary : IsUnitary O) :
    measuredAcceptance D (S.withOracle q f) O = measuredAcceptance D (S.withQubits m f) O := by
  have valid := S.isValid_withQubits full fullQ f
  have more (m m') (below : ∀ j < D.queries, (S.call j).Below (width Q + m)) :
      measuredAcceptance D (S.withQubits (m + m') f) O = measuredAcceptance D (S.withQubits m f) O := by
    have injective : Function.Injective fun μ : Fin m → Bool => Fin.append μ fun _ : Fin m' => false :=
      FullLayout.injective_clean (Q := Fin m → Bool) Function.bijective_id m'
    have clean : (fun _ => false) = Fin.append (fun _ : Fin m => false) fun _ : Fin m' => false :=
      funext (Fin.addCases (by simp) (by simp))
    refine measuredAcceptance_of_actsOn D (valid _) (valid _) unitary injective (fun μ => ?_) fun j lt => ?_
    · exact ket_apply_congr (injective.eq_iff' clean.symm)
    · exact .of_entries (Function.injective_id.prodMap injective) ((valid _).call_isUnitary j)
        ((valid _).call_isUnitary j) fun a b =>
          Code.matrix_append_unused (below j lt) (queryGate f) (fun _ : Fin m' => false) (Layout.bits a.1)
            (Layout.bits b.1) a.2 b.2
  rw [← more m (S.qubits q) below, add_comm m, more _ m fun j lt => S.below (lt.trans_le few) (by omega)]
  refine measuredAcceptance_of_actsOn D (valid _) (S.isValid_withOracle full fullQ f q) unitary Function.injective_id
    (fun _ => rfl) fun j lt => ?_
  dsimp only
  rw [ite_eq_left (lt.trans_le few)]
  exact fun _ _ => rfl

/-- The bound on the number of queries makes no difference to the simulator. -/
theorem acceptance_eq_of_le {D : QueryAlgorithm (Q ⊕ R) Bool} {q : ℕ} (few : D.queries ≤ q) {O : Op R}
    (unitary : IsUnitary O) :
    measuredAcceptance D (S.withOracle q f) O = measuredAcceptance D (S.withOracle D.queries f) O := by
  obtain ⟨m, -, below⟩ := S.exists_below D.queries (width Q) 0
  rw [S.acceptance_eq_withQubits full fullQ f few below unitary,
    S.acceptance_eq_withQubits full fullQ f le_rfl below unitary]

end UniversalSimulator
end QuantumIdealCipher
