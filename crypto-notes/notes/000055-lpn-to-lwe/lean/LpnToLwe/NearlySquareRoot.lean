import DecodingToLWE.Main
import LpnToLwe.OneWay.Machine
import LpnToLwe.SubsetSum.Companion

/-!
# Theorem 1.3

The companion paper *Hard decoding implies high-noise LWE* gets to LWE from LPN at every rate and from two kinds of
sparse subset sum. It needs more than polynomial hardness only to show that the second kind, with long lists and a large
modulus, is hard. Here the one-way function does that instead (`subsetSum_hard`, in `SubsetSum/Main.lean`).

    LPN at every rate ──► binary lists ──► long lists ──► short lists ──► LWE
                                               ▲
                                       one-way function

The last two arrows are the companion paper's (Proposition 18.2 (b)), and their proofs are imported from its project.
-/

namespace LpnToLwe

/-- **Theorem 1.3**, from weak one-wayness. -/
theorem nearlySquareRootWithWeakOneWayFunction : NearlySquareRootWithWeakOneWayFunction := fun hard oneWay _ ε0 _ =>
  have ⟨_, _, shorten, conclude⟩ := DecodingToLWE.four_implications .classical
  have lpn : DecodingToLWE.AllRatesLPN .classical := allRatesLPN hard
  have short : DecodingToLWE.ShortLists .classical := shorten _ lpn (binaryLists hard) (longLists hard oneWay)
  have lwe : DecodingToLWE.Conclusions .classical := conclude lpn short
  ⟨lweHardUpTo_of_powersOfTwo lwe.powersOfTwo ε0, lweHardForEveryModulus_of_anyModulus lwe.anyModulus ε0⟩

/-- **Theorem 1.3.** -/
theorem nearlySquareRoot : NearlySquareRoot := fun hard oneWay =>
  nearlySquareRootWithWeakOneWayFunction hard oneWay.weak

end LpnToLwe
