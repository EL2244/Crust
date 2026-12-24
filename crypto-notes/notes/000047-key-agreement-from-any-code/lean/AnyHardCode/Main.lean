import AnyHardCode.Advice.Corollaries
import AnyHardCode.Examples
import AnyHardCode.Examples.Advice
import AnyHardCode.Examples.Graphs
import AnyHardCode.Examples.Quantum
import AnyHardCode.Examples.Unbounded
import AnyHardCode.Examples.WeaklyHard
import AnyHardCode.Exponential.Main
import AnyHardCode.LargeField.OneHardCode
import AnyHardCode.LargeField.Quantum
import AnyHardCode.LargeField.SampledCodes

/-! # Key agreement from any one hard code

A hard code seems to have symmetries that it cannot have, and a proof that it cannot have them can be run as a
conversation.

* `Calculus/` says what such a proof is. A *line* is a way of writing a secret with masked codes, and a *derivation* is a
  series of short exchanges that lead from one line to another.
* `Protocol/` turns a derivation of a line that anybody can read into a bit agreement. Whoever breaks it can read the
  first line.
* `LargeField/` has the derivation for a prime field larger than the length, and the solver that goes with it. Start at
  `LargeField/EveryCode.lean`.
* `Advice/` does the same for a fixed field, with advice. Start at `Advice/Descent.lean`.
* `Exponential/` does it for a fixed field and an exponentially hard code. Start at `Exponential/Main.lean`.

## Words and notation

* `A ⊢ B` is the type of derivations from the line `A` to the line `B`. A *refutation* is a derivation of `Line.clear`, the line
  that anybody can read. The paper's front page calls it a staircase, and Part I calls it a chain.
* A `Gate` is a linear secret-sharing scheme, and `gate Ξ A` writes share `i` with the line `A i`. The lines `⋀ i, A i`, `A ⋏ B`,
  `⋁ i, A i` and `A ⋎ B` are special cases. In `LargeField/` a *chain* is the 1-chain of Section 8, that is, a sharing
  among edges.
* `d ≫ d'` is one derivation after another, and `derive` begins a derivation that is written as a proof in natural deduction
  (`Calculus/Deduction.lean`). Inside it, `d ⟮a, b⟯` applies the derivation `d` to known lines.
* `PTime e f` says that `f a` is computed in polynomial time from the input `e a`, and `PApprox e μ` that `μ a` can be drawn to
  any accuracy. The input `ext e X` has an element of `X a` in addition. A type is `Listed` if its elements can be listed in
  polynomial time, and `Bounded` if they are short.
* `@[efficient]` states and proves that a definition takes polynomial time (`Tactic/Efficient.lean`). -/

namespace AnyHardCode

example : Statements.EveryCode := every_code
example : Statements.OneHardCode := one_hard_code
example : Statements.QuantumEavesdroppers := quantum_eavesdroppers
example : Statements.SampledCodes := sampled_codes
example : Statements.KeyAgreementFromCodes := key_agreement_from_codes
example : Statements.SecureProtocolOrSolver := secure_protocol_or_solver
example : Statements.OneHardCodeWithAdvice := one_hard_code_with_advice
example : Statements.KeyAgreementFromWorstCase := key_agreement_from_worst_case
example : Statements.ExponentiallyHardCode := exponentially_hard_code

end AnyHardCode
