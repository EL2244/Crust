import Vrf.Ring.Quantum.Proof.SoundTold
import Vrf.Ring.Cipher.Proof.SoundCode
/-! # Soundness on hashed trees: top theorems -/
namespace Vrf.Ring.Top
theorem modelSound : ModelSound := Ring.modelSound
theorem calledSound : CalledSound := Ring.calledSound
theorem calledSimSound : CalledSimSound := Ring.calledSimSound
theorem soundFigures : SoundFigures := Ring.soundFigures
end Vrf.Ring.Top
