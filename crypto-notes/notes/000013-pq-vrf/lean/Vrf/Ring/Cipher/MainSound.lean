import Vrf.Ring.Cipher.Proof.SoundAesTold
import Vrf.Ring.Cipher.Proof.SoundCode
/-! # Soundness in the suite Aes: top theorems -/
namespace Vrf.Ring.Top
theorem aesSound : AesSound := Ring.aesSound
theorem aesSoundClassical : AesSoundClassical := Ring.aesSoundClassical
theorem aesSimSound : AesSimSound := Ring.aesSimSound
theorem codeBinds : CodeBinds := Ring.codeBinds
theorem aesFigures : AesFigures := Ring.aesFigures
end Vrf.Ring.Top
