import OneWayToHiding.Statements
import OneWayToHiding.Walk.Extractors
import OneWayToHiding.Memory.Circuit

/-! # The two extractors with quantum random-access memory

Cut her into blocks, carry out the walk by Proposition 11.1, and apply Theorem 10.2 or 10.4. -/

noncomputable section
namespace OneWayToHiding

theorem detecting_circuit : DetectingCircuit := by
  intro a b A k h n l fits many few
  obtain ⟨B⟩ := fits.nonempty_blocks
  choose K uses using Memory.exists_programs B fits few
  exact ⟨fun t => (K t).detector, fun t => ⟨fun p => (uses t p).detector, (K t).falseAlarms⟩, Blocks.detector_loss K many⟩

theorem finding_circuit : FindingCircuit := by
  intro a b A k h n l fits few
  obtain ⟨B⟩ := fits.nonempty_blocks
  choose K uses using Memory.exists_programs B fits few
  exact ⟨fun t => (K t).finder l, fun t p => (uses t p).finder l, Blocks.finder_loss K few⟩

end OneWayToHiding
