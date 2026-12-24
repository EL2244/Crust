import OneWayHelp.Conjecture
import OneWayHelp.Generator.Main
import OneWayHelp.Often.Theorem
import OneWayHelp.Protocol.Falsifiable
import OneWayHelp.Protocol.Together
import OneWayHelp.Separation.BothSecure
import OneWayHelp.Separation.FullyBlackBox
import OneWayHelp.Separation.SemiBlackBox

/-!
# The theorems

Five of the statements are proved where their parts end:

* `helperIsFalsifiablePrimitive` in `Protocol.Falsifiable`;
* `bothCanBeSecure` in `Separation.BothSecure`;
* `noFullyBlackBoxReduction` in `Separation.FullyBlackBox`;
* `separatingOracle` and `noSemiBlackBoxReduction` in `Separation.SemiBlackBox`.

The other three join several parts. The remarks are proved in the folder `Remarks`.
-/

namespace OneWayHelp

/-- **Theorem 5.1(a).** A one-way function gives a generator, and a generator and the helper give key agreement. -/
theorem togetherTheyGiveKeyAgreement : TogetherTheyGiveKeyAgreement :=
  exists_generator.elim Generator.togetherTheyGiveKeyAgreement

/-- **Corollary 7.6.** -/
theorem oneWayFunctionsAreNotUseless : OneWayFunctionsAreNotUseless :=
  notUseless_of togetherTheyGiveKeyAgreement noFullyBlackBoxReduction noSemiBlackBoxReduction

/-- **Proposition 14.1.** -/
theorem helperSufficesInfinitelyOften : HelperSufficesInfinitelyOften :=
  sufficesInfinitelyOften_of togetherTheyGiveKeyAgreement

end OneWayHelp
