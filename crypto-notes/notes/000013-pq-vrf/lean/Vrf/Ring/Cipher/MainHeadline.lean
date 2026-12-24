import Vrf.Ring.Cipher.Proof.Headline
import Vrf.Ring.Cipher.MainHide
import Vrf.Ring.Cipher.MainSound
/-! # The headline in the suite Aes -/
namespace Vrf.Ring
theorem suiteFacts : SuiteFacts := QHonest.suiteFacts
theorem aesOwned : AesOwned := QHonest.aesOwned
theorem aesKept : AesKept := QHonest.aesKept_of aesHides Top.aesSimSound
theorem aesQuantumAt : AesQuantumAt := QHonest.aesQuantumAt_of aesHides Top.aesSimSound Top.codeBinds Top.codeHideFigure
theorem joinedIdeal : JoinedIdeal := QHonest.joinedIdeal
end Vrf.Ring
