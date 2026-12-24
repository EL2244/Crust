import Vrf.Symmetric.Rows.Proof.QuantumSum
import Vrf.Symmetric.Rows.QuantumFigures
import Vrf.Symmetric.Rows.Proof.QuantumKeys
import Vrf.Symmetric.Rows.Proof.QuantumNamed
import Vrf.Symmetric.Rows.Proof.EndingRows
import Vrf.Symmetric.Rows.Witness.Digests
/-! # Rows against quantum queries -/
namespace Vrf.Symmetric.Rows.Top
theorem aesSumQuantum : Apart ∧ SumQuantum := ⟨apart_holds, sumQuantum⟩
theorem runningAnyKey : RunningAnyKey := Rows.runningAnyKey
theorem kept : ToldKept ∧ EndedKept := ⟨toldKept, endedKept⟩
theorem served : ToldCorrect ∧ EndedCorrect := ⟨toldCorrect, endedCorrect⟩
theorem rowsLift : RowsLift := Rows.rowsLift
theorem namedSecret : NamedSecret := Rows.namedSecret
theorem ended : EndedRows := endedRows
end Vrf.Symmetric.Rows.Top
