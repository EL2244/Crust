import OneUnknown.Rounding
import OneUnknown.Dither
import OneUnknown.ShortSecrets
import OneUnknown.KeyExchange
import OneUnknown.KeyExchange.Agreement
import OneUnknown.FewMoreUnknowns
import OneUnknown.SameDimension
import OneUnknown.Gaussian
import OneUnknown.NumericalCases
import OneUnknown.Tests.Errors
import OneUnknown.Tests.Circuits
import OneUnknown.Tests.Sanity

/-!
# Rounding costs one unknown

What is proved is in `OneUnknown.Statements`. The idea of the paper is in `OneUnknown.Rounding.Repair`. The proofs use
this vocabulary, from the folder `Background`.

* `𝔼 x ← μ, f x` is a mean over `x` drawn from `μ`, and `𝔼 x : _, f x` a mean over a uniform `x`.
* The tactic `fix x` holds the draw `x` fixed on both sides of a comparison of means.
* `samples χ s` is the law of `(A, A s + e)` for a fixed secret `s`, with `e` drawn from `χ`.
* `decision σ μ` and `search σ μ` are the problems with a secret `s` from `σ` and an instance from `μ s`. `ReducesBoth`
  is a reduction for both at once. A budget is written `⟨modulus, steps, calls, programs⟩`.
* `program; cost` builds a program by following the definition of a function, and checks its number of steps.
-/
