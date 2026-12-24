import Vrf.Ring.Quantum.Proof.Trees.ForgeRoot
/-! # Extraction against quantum queries, and Theorem 1 for a verifier that holds a root -/
namespace Vrf.Ring
theorem wiredOpens : WiredOpens := Opened.wiredOpens
theorem qRooted : QRooted ∧ RootedBound := ⟨Opened.qRooted, Opened.rootedBound⟩
theorem rootedLifts : RootedLifts := Opened.rootedLifts
theorem qStrays : QStrays := Opened.qStrays
theorem ciphered : Ciphered ∧ KeyedFinders ∧ CipherLift := ⟨Opened.ciphered, Opened.keyedFinders, Opened.cipherLift⟩
theorem qForgeRoot : QForgeRoot := Opened.qForgeRoot
theorem Masks.frameRoot : QFrameRoot := qFrameRoot
theorem Masks.twins : QTwins := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
end Vrf.Ring
