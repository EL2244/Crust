import LpnToLwe.Statements
import LpnToLwe.Errors.Main
import LpnToLwe.FromLPNAlone
import LpnToLwe.OneWay.FromLPN
import LpnToLwe.OneWay.Standard
import LpnToLwe.WithOneWayFunction

/-!
# The proof

**Large coefficients and small values.** LPN gives noisy codewords `z` that look random modulo 2, and then
`z₀ + 2 z₁ + 4 z₂ + …` looks random modulo `Q` (`LPN/Digits`). But its errors are as large as `Q / 2`. So we put these
sums into the *matrix*, one for each column, and break each of them into about `Q` shares with small errors. An entry of
the secret is a *gate* if it has that many *checks* against earlier entries, of which only a few fail at a time
(`Circuits/Checked`). Every share is attached to one check. Then all shares enter the gate's column and hide it, while
only those of the failing checks enter the equations (`Garbling`).

**The secret is the record of a computation.** The input wires have no earlier entries, so their columns are covered by
pads (`LPN/Pads`). The keys of the pads are encrypted under the LPN secret (`LPN/Locks`), and the garbled circuit
decrypts them and removes the pads. This gives a pseudorandom system with a uniform matrix and with errors that are rare
and small (`Reduction`). Further noise makes the errors Gaussian (`Errors`).

**What limits the modulus** is the size of a *reader*: an encoding of the LPN secret, with gates that read its bits and
have about `Q` checks (`Circuits/Reader`).

* For Theorem 1.1 the reader is made of determinants (`Determinant`, `FromLPNAlone`).
* For Theorem 1.2 the one-way function gives very short seeds (`OneWay`, `Generator`), which have a small reader for
  every polynomial modulus (`Matching`). Computations on the seeds bring the number of shares down to 128 (`Shares`,
  `WithOneWayFunction`), and then products of eight bits can read the LPN secret (`Reduction/Matrix`).
* For Theorem 1.3 the shares are also sparse and free of errors (`Relation`), so the system is an instance of subset sum
  (`SubsetSum`). The companion paper (note 000056) goes on from there. This theorem is in `NearlySquareRoot`, so that the present file
  does not depend on that paper.
-/

namespace LpnToLwe

/-- **Theorem 1.1.** -/
theorem fromLPNAlone : FromLPNAlone := fun _ h0 h1 lpn C => (smallErrors_of_lpn h0 h1 lpn C).lwe

theorem roundingFromLPNAlone : RoundingFromLPNAlone := fun _ h0 h1 lpn C => (smallErrors_of_lpn h0 h1 lpn C).lwr

theorem withWeakOneWayFunction : WithWeakOneWayFunction := fun _ h0 _ lpn oneWay =>
  let ⟨c, pos, small⟩ := smallErrors_of_oneWay h0 lpn oneWay
  ⟨c, pos, small.lwe, small.lwr⟩

/-- **Theorem 1.2.** -/
theorem withOneWayFunction : WithOneWayFunction := fun φ h0 h1 lpn oneWay =>
  let ⟨c, pos, lwe, _⟩ := withWeakOneWayFunction φ h0 h1 lpn (weakOneWay_of_exists oneWay)
  ⟨c, pos, lwe⟩

theorem roundingWithOneWayFunction : RoundingWithOneWayFunction := fun φ h0 h1 lpn oneWay =>
  let ⟨c, pos, _, lwr⟩ := withWeakOneWayFunction φ h0 h1 lpn (weakOneWay_of_exists oneWay)
  ⟨c, pos, lwr⟩

theorem fromSubexponentialLPN : FromSubexponentialLPN := fun φ h0 h1 lpn _ hψ _ subexponential =>
  withOneWayFunction φ h0 h1 lpn (subexponential.oneWayFunctionExists hψ)

end LpnToLwe
