import Vrf.Hash.Audit.Witness.Controls
import Vrf.Hash.Audit.Witness.Secrecy
import Vrf.Hash.Audit.Witness.Bias
import Vrf.Hash.Audit.Witness.Salted
import Vrf.Hash.Audit.Witness.Timed
import Vrf.Hash.Audit.Proof.Tied
import Vrf.Hash.Audit.Statement.Bias
/-! # The audit and the deadline hold -/
namespace Vrf.Hash.Audit
theorem theorem5 : Correct ∧ Reduces := ⟨correct, reduces⟩
theorem oracles : RandomOracle ∧ Registrar ∧ Hashed := ⟨randomOracle, registrar, hashed⟩
theorem deadlines : Deadline ∧ Deadline192 ∧ DeadlineOpens := ⟨deadline_holds, deadline192, deadlineOpens⟩
theorem games : Tied ∧ Born ∧ Witness.Split := ⟨tied, born, Witness.split⟩
theorem bias : Unbiased ∧ Small := ⟨unbiased, Witness.small⟩
theorem biasControls : Witness.Honest ∧ Witness.Loses ∧ Witness.AtBytes := ⟨Witness.honest, Witness.loses, Witness.atBytes⟩
theorem secrecy : Secrecy ∧ SecrecyPage := ⟨Secret.secrecy, Secret.page⟩
theorem secrecyControls : Witness.SecretControls := Witness.secretControls
theorem encoding : Separated ∧ Encoded := ⟨separated, encoded⟩
theorem cutHeads : Truncated := truncated_holds
theorem earlySalt : Corrupt ∧ Raced := ⟨corrupt, raced⟩
theorem bytes : Sizes := sizes
open Witness in
theorem controls : Tcr ∧ Audited ∧ Timed ∧ Members := ⟨tcr, audited, timed, members⟩
theorem hashedBias : Salted.Unbiased ∧ Salted.Small := ⟨Salted.unbiased, Salted.small⟩
theorem hashedBiasControls : Salted.Wired ∧ Salted.Honest ∧ Salted.Loses := ⟨Salted.wired, Salted.honest, Salted.loses⟩
theorem deadlineBias : Timed.Unbiased ∧ Timed.Unbiased192 ∧ Timed.Small := ⟨Timed.unbiased, Timed.unbiased192, Timed.small⟩
theorem deadlineBiasControls : Timed.Wired ∧ Timed.Honest ∧ Timed.Loses := ⟨Timed.wired, Timed.honest, Timed.loses⟩
end Vrf.Hash.Audit
