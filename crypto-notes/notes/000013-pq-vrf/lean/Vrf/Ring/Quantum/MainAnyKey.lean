import Vrf.Ring.Quantum.Proof.Tables
/-! # Theorem 1, parts 1 and 2, against quantum queries -/
namespace Vrf.Ring
theorem qUnique : QUnique := Owned.qUnique
theorem qUnbiased : QUnbiased := Owned.qUnbiased
theorem qLifts : QLifts := Owned.qLifts
theorem qTrial : QTrialHits ∧ QTrialSteers := ⟨Owned.qTrialHits, Owned.qTrialSteers⟩
theorem qAnyKey : QAnyKey := Owned.qAnyKey
theorem qHits : QHits := Owned.qHits
theorem uponRandom : UponRandom := Owned.uponRandom
theorem wiredQSound : WiredFigure := Owned.wiredFigure
end Vrf.Ring
