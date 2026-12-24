import Garbling.Rejecting.Main
import Garbling.Blind.Main
import Garbling.Separation.Main

/-!
# The main theorems

Each separation is an attack on an ideal garbling oracle, followed by the choice of one table on which the primitive is
secure and the protocol is broken. Each of the three parts has a `Main` file that explains it.

* `Rejecting` (Section 6) has the idea of the paper: a garbled circuit is one postponed turn of its garbler, so a
  protocol with garbling is a conversation with a random oracle alone.
* `Separation` (Section 7) turns an attack on either oracle into a separation.
* `Blind` (Appendix A) is the much longer attack on the blind oracle, which Theorem 1.1 does not need.
-/

namespace Garbling

theorem noKeyAgreementFromGarbling : NoKeyAgreementFromGarbling := separation_of_attack attackOnRejectingOracle

theorem noKeyAgreementFromBlindGarbling : NoKeyAgreementFromBlindGarbling :=
  blindSeparation_of_attack attackOnBlindOracle

end Garbling
