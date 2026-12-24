import AnyHardCode.LargeField.Babai
import AnyHardCode.LargeField.Circuits
import Shared.Quantum.Circuits.Attackers

/-! # Quantum eavesdroppers

Quantum circuits can do whatever randomized circuits can, and they can be composed by deferring their measurements. The
reduction asks no more of a circuit. Each call of the eavesdropper has its own copy of her advice. -/

namespace AnyHardCode
open Complexity Cryptography
open Shared.Quantum (HasQCirc standardGates)

/-- Quantum circuits. Their size is counted in units of 13, which pays for one classical gate and one coin. -/
def CircuitModel.quantum (advice : Shared.Quantum.Advice) : CircuitModel where
  HasSize f S := HasQCirc standardGates advice f (13 * S)
  mono h _ := h.mono (by omega)
  classical h := (h.hasQCirc Set.subset_union_left).mono (by omega)
  withInput h := (h.withInput Set.subset_union_left).mono (by omega)
  bind hf hg := (hf.bind Set.subset_union_left hg).mono (by omega)

theorem CircuitModel.quantum_runs {advice m S} {D : Str m → Law F2} (circuit : HasQCirc standardGates advice D S)
    (few : m ≤ S) : (quantum advice).Runs (fun t => D (codeBits m t)) S := fun L =>
  ⟨fun v => D (resize L m v), (circuit.comp Set.subset_union_left (isProj_resize.hasCirc (s := 0))).mono (by simp; omega),
    fun _ short => congrArg D (resize_codeBits short)⟩

/-- **The remark after Theorem 1.2.** -/
theorem quantum_eavesdroppers : Statements.QuantumEavesdroppers := by
  intro babai P reduction advice
  obtain ⟨C, solver⟩ := reduction.exists_circuit (.quantum advice)
  obtain ⟨C', absorbs⟩ := babai.exists_exponent 13 C
  refine ⟨C', fun s x T hard S η ⟨gates, pos, m, few, D, eve, advantage⟩ => ?_⟩
  obtain ⟨G, graphs, bound⟩ := absorbs s
  obtain ⟨f, size, circuit, solves, small⟩ :=
    solver s x _ S G η gates pos (CircuitModel.quantum_runs eve few) advantage (graphs _ le_rfl)
  calc T < 13 * size := mod_cast hard f _ circuit solves
    _ ≤ _ := by grw [small]; exact bound S η

end AnyHardCode
