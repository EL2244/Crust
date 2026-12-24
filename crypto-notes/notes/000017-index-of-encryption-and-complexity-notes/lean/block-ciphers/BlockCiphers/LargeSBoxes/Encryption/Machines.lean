import BlockCiphers.LargeSBoxes.Encryption.AllLengths
import ThreeXors.AnyPredicate.NoisyParities.WeakPseudorandomFunction
import ThreeXors.GeneralTheorem.Parameters.EncryptionAndObfuscation
import ThreeXors.Background.Translation.WeakeningBounds

/-! Encryption and obfuscation by polynomial-time machines, from the constructions of the companion project (note 000018). -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Pke.LookupMatrices Goldreich

theorem schemeByMachines (Ta : PseudorandomSumStep) (Ce : ExactCellsStep) (Lo : LookupFormStep) :
    SchemeAtAllLengths (ThreeXors.EncryptionExists fun j t => t ^ j)
      (ThreeXors.ObfuscatorWithSetupExists ∧ ThreeXors.ObfuscatorExists ∧ ThreeXors.EncryptionExists fun _ t => 2 ^ t) := by
  have co {κ : Type} {Concl : κ → ℕ → ℕ → Prop} (En : Pke.Schemes.ThreeObjectsGive Concl) : SchemeAtOneLength Concl :=
    schemeAtOneLength (Halving.mergeSt (Halving.refSt (Halving.rectSt (Halving.maskSt Halving.stepSt)) (Halving.longSt Halving.tileSt))) (Halving.gameSt Halving.startSt Halving.halveSt Halving.roundsSt)
      (Halving.playersSt Halving.startSt Halving.halveSt Halving.roundsSt) (Halving.padSt Halving.nodeSt Halving.glueSt) Ta Ce Lo NoisyParity.decSt En
  exact ((schemeAtAllLengths (A := True) (co (Pke.Schemes.engineObf (Pke.Schemes.paired Pke.Schemes.scaleU))) (fun _ _ => trivial) Schemes.pubEnd).and
    (schemeAtAllLengths (co (Pke.Schemes.engineCca (Pke.Schemes.paired Pke.Schemes.scaleU))) (fun c => (Schemes.ccaEnd c).1) fun c => (Schemes.ccaEnd c).2)).imp
    (fun h => Schemes.enc_of (fun _ _ h => ⟨Nat.pow_pos h, Nat.le_refl _⟩) h.2)
    fun ⟨⟨⟨U, _, N, p, q, h⟩, O, _, N', p', q', h'⟩, e⟩ =>
      ⟨⟨U, N, p, q, fun t ht => Adversaries.prob_not (h t ht).2 fun _ g => Schemes.hides_mono g (Nat.two_pow_pos t) (Schemes.four t)⟩,
        ⟨O, N', p', q', fun t ht => ⟨(h' t ht).2.1, Schemes.hides_mono (h' t ht).2.2 (Nat.two_pow_pos t) (Schemes.four t)⟩⟩,
        Schemes.enc_of (fun _ t _ => ⟨Nat.two_pow_pos t, Schemes.four t⟩) e⟩

end BlockCiphers.LargeSBoxes
