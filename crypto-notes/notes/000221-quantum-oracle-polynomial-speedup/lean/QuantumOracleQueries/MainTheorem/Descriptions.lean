import QuantumOracleQueries.Statements.Introduction
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Machine.PolyBd

/-! # A circuit of size `t` has a description of length `poly(t)` -/

noncomputable section
namespace QuantumOracleQueries
open Complexity

theorem size_enc_pair {β γ : Type} [Coded β] [Coded γ] (b : β) (c : γ) :
    (enc (b, c)).size = (enc b).size + (enc c).size + 1 := rfl

/-- A list of distinct qubits is short. -/
theorem size_enc_qubits {k q t : ℕ} {w : Fin k → Fin q} (distinct : Function.Injective w) (few : q ≤ t) :
    (enc (List.ofFn fun i => (w i).val)).size ≤ t * (2 * t + 1) + 1 := by
  refine (size_enc_list_le (k := 2 * t) fun _ h => ?_).trans ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    have := (w i).2
    rw [size_enc_nat]
    omega
  · have : k ≤ q := by simpa using Fintype.card_le_of_injective w distinct
    rw [List.length_ofFn]
    gcongr
    omega

theorem short_descriptions : ShortDescriptions := by
  classical
  intro G
  let entry (t : ℕ) := 2 * G.gates.length + t * (4 * t + 1) * 2 + 5
  have polynomial : PTime enc fun t : ℕ => t * (entry t + 1) + entry t + 12 * t + 12 := by unfold entry; ptime
  obtain ⟨c, -, hc⟩ := polynomial.pbound.exists_le_poly (t := fun t => t) 0
  refine ⟨c, fun n m S ℓ t A a (small : A.circuit.length + A.ancillas ≤ t) short => (hc t).trans' ?_⟩
  have qubits {k : ℕ} {w : Fin k → Fin S ⊕ Fin A.ancillas} (distinct : Function.Injective w) :
      (enc (List.ofFn fun i => (finSumFinEquiv (w i)).val)).size ≤ t * (4 * t + 1) * 2 + 1 :=
    (size_enc_qubits (t := 2 * t) (finSumFinEquiv.injective.comp distinct) (by omega)).trans_eq (by ring)
  have gates : (enc A.describe.gates).size ≤ t * (entry t + 1) + 1 := by
    refine (size_enc_list_le (k := entry t) fun _ h => ?_).trans (by gcongr; exact (List.length_map _).trans_le (by omega))
    obtain ⟨g | ⟨_, w⟩, -, rfl⟩ := List.mem_map.1 h
    · have name : (enc (some (G.gates.idxOf g.gate))).size = 2 * G.gates.idxOf g.gate + 1 + 2 := congrArg (· + 2) (size_enc_nat _)
      have := qubits g.wires.injective
      have := G.gates.idxOf_le_length (a := g.gate)
      simp only [size_enc_pair, entry]
      omega
    · have name : (enc (none : Option ℕ)).size = 1 := rfl
      have := qubits (w.injective.comp finSumFinEquiv.symm.injective)
      simp only [size_enc_pair, entry]
      omega
  have outputs : (enc A.describe.outputs).size ≤ entry t := (qubits A.output.injective).trans (by simp only [entry]; omega)
  have input := size_enc_list_le (l := List.ofFn a) (k := 3) fun b _ => by cases b <;> decide
  rw [List.length_ofFn] at input
  rw [codeLength_eq, size_enc_pair,
    show enc A.describe = enc (n, m, S, A.ancillas, A.describe.gates, A.describe.outputs) from rfl]
  simp only [size_enc_pair, size_enc_nat]
  omega

end QuantumOracleQueries
