import Vrf.Math.Ideal.Proof.CoefficientMean
import Vrf.Math.Ideal.Proof.CoefficientMulti
/-! # The H-coefficient method and the counts that go with it

* `coefficient : Coefficient`; `coefficient_state`, where the bad event reads the whole state of the ideal world.
* `expectation`, `expectation_state`: the form with a loss for each transcript.
* `perm_count`, `cipher_count`, `holds_step`, `holds_step_le`, `table_agrees`, `hom_hits`: chances of given entries.
* `hits`, `multicollision`, `choose_le`: adaptive calls to a uniform table among other oracles.
* `run_count`, `run_agrees`: what holds of each transcript that occurs. -/
example : Vrf.Ideal.Coefficient := Vrf.Ideal.coefficient
