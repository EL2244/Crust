import Vrf.Transparency.Cipher.Proof.Forms
import Vrf.Transparency.Cipher.Proof.Totals
import Vrf.Transparency.Cipher.Main
import Vrf.Transparency.Quantum.Proof.Hidden.Bound
/-! The directories against quantum queries, at the four forms of proof. -/
namespace Vrf.Transparency.Post
theorem asconForms : AsconForms := asconForms_of hashedDigests hashedRunning cipherTrees coveredAt
theorem aesForms : AesForms := aesForms_of hashedDigests hashedRunning cipherTrees coveredAt
theorem historyForms : HistoryForms := historyForms_of hashedDigests hashedRunning cipherTrees coveredAt
theorem hiddenForms : HiddenForms := hiddenForms_of hashedDigests hashedRunning cipherTrees coveredAt hiddenBound
end Vrf.Transparency.Post
