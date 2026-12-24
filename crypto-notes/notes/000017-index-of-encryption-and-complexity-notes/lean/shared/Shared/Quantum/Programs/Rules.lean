import Shared.Quantum.Programs.Rotation
import Shared.Quantum.Programs.Dilation
import Shared.Quantum.Programs.Extraction

/-! # Rules for counting gates

`Runs c V` says that one circuit of at most `c` gates applies the isometry `V H` when the oracle is `H`. `Reads` is the same with a
register that is only read, and `Creates` with no input. This file gathers their rules.

- `Model`, `Realizes`, `Runs`: the definitions; composition, tensor products, inverses and ancillas. A given circuit enters by
  `runs_circuit`.
- `Reads`: the same rules for `Reads` and `Creates`.
- `Recodes`, `Reversible`: classical functions, gate by gate or from a Boolean circuit.
- `Reflection`: signs, tests for zero, and reflections about a prepared state.
- `Phase`, `Rotation`: arbitrary phases and rotations at 2¹⁷ gates, and arbitrary states of a small register.
- `Dilation`: a circuit as a projective measurement.
- `Extraction`: back to a list of gates, by `Runs.exists_algorithm`. -/
