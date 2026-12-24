import RangeAvoidance.Sanity.Avoidance
import RangeAvoidance.Sanity.Loose
import RangeAvoidance.Sanity.OracleCircuits
import RangeAvoidance.Sanity.Repeats
import RangeAvoidance.Sanity.Smart
import RangeAvoidance.HardLanguage
import RangeAvoidance.Smart.DecisionTrees

/-!
# Checks on the definitions

The classes are the paper's.
* `circuitProblem_inMA`, `reducesTo_circuitProblem`: its problem about circuits is complete for promise-MA.
* `inFP_iff_circuits`, `mem_ELoose_iff_circuits`: so `FP ^ prMA` and `E ^ prMA` can be defined with that problem alone.
* `some_solution_circuits`: the same for Proposition 7.1, with its count of questions.
* `solvedBy_yes`, `InFP.any_answers`, `ELoose_any_answers`: there is a consistent oracle, and it may as well choose its
  answers during the run.
* `oracleCircuitProblem_reduces`, `reducesTo_oracleCircuitProblem`, `inFP_iff_oracleCircuits`,
  `mem_ELoose_iff_oracleCircuits`: relative to an oracle, the same holds for its problem about oracle circuits.
* `oracle_mem_prMAWith`, `prMAWith_directed`, `withLookup_reduces`: a machine with an oracle from `prMA ^ A` can query `A` as
  well.
* `mem_ESmart_of_reducesTo`: so its smart machines are among ours.

They are neither too large nor too small.
* `PLoose_promiseP`, `ELoose_promiseP`: with an oracle that is no help, the classes are `P` and `E`.
* `PNP_subset`, `MA_subset`, `PLoose_subset_EXP`: `P ^ prMA` lies where it should.
* `inSize_and`, `inSize_table`, `inOracleSize_oracle`, `not_atMost`: gates, probes and questions are counted.
* `prMAWith_empty`, `inSize_of_inOracleSize`, `inOracleSize_of_inSize`: the empty oracle changes nothing.
* `exists_oracleInstance`, `run_oracleGate`, `exists_oracle_for`: an oracle circuit can be an ordinary circuit, can read its
  oracle, and so can stand for any black box.
* `E_subset_ESmart`, `mem_ESmart`, `mem_ESmart_of_long`, `mem_ESmart_of_advice`, `promise_of_no_coins`,
  `ESmart_subset_ELoose`: what smart machines can do.
* `SmartlyOutputs.mayOutput_iff`, `exists_range_question`, `exists_smart_correct`: the same for a black box.
* `exists_not_misses`, `exists_correct_not_smart`: a solution has to look at the circuit, and `NoSmartAlgorithm` applies to
  some algorithm.
* `no_smart_reader`: the limit on decision trees applies to machines that are given a black box.
-/
