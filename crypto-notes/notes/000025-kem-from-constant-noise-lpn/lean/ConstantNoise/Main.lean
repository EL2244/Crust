import ConstantNoise.Coins
import ConstantNoise.Compression
import ConstantNoise.Decoding
import ConstantNoise.Failure
import ConstantNoise.LPN
import ConstantNoise.Programming
import ConstantNoise.RunCost
import ConstantNoise.Simulation
import ConstantNoise.Simulation.Correctness

/-!
# The theorems

The proof of security has six parts, each in a file and a folder of the same name.

* `Simulation`: an attacker gives a rare event that can be watched for without the secret keys.
* `RunCost`: watching for it costs hardly more than the attacker does.
* `LPN` and `Decoding`: the event stays rare when first the ciphertext and then the key are restored.
* `Compression` and `Failure`: the compression adds true noise, and the decoder nearly always finds the message.

The last two parts also prove the remaining statements: `compression_adds_noise`, `sim_is_exact`, `compression_coupling`,
`sizes`, `faint_channel` and `list_is_short`. The tools for the solvers are in `Coins` and `Programming`.
-/

namespace ConstantNoise

theorem failures_are_rare : FailuresAreRare := failures_are_rare_of compression_coupling

theorem correctness : Correctness := correctness_of (mean_failure_le compression_coupling)

theorem security : Security :=
  security_of columns_stay_rare keys_stay_rare failures_are_rare compression_adds_noise experiments_are_cheap

theorem main_theorem : MainTheorem := security.mainTheorem

end ConstantNoise
