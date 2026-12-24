import OTThreshold.Channels
import OTThreshold.CoinTossing
import OTThreshold.Criterion
import OTThreshold.Dichotomy
import OTThreshold.Headline
import OTThreshold.PlainCommunication
import OTThreshold.Privacy
import OTThreshold.Privacy.ForFree
import OTThreshold.Sanity.ChosenInputs
import OTThreshold.Sanity.CoinTossing
import OTThreshold.Sanity.Examples
import OTThreshold.Sanity.FromLPN
import OTThreshold.Sanity.NotForFree
import OTThreshold.Sanity.PrivateFromOT
import OTThreshold.Threshold
import OTThreshold.WeakOT.ForFree
import OTThreshold.WeakOT.FromOutputs
import OTThreshold.WeakOT.Regions
import OTThreshold.WeakOT.Useless

/-! # All the statements are proved

The argument is one chain.

1. `Threshold`: noise, XOR and distillation make an OT from any source with `α > √(ab)`.
2. `Criterion`: boosting carries that over to protocols and efficient parties.
3. `Headline`: Alice outputs her estimate, and this is past the threshold unless Bob can compute it.
4. `Dichotomy`: without OT, the rounded estimates serve as a transcript of constant length.

`PlainCommunication` and `Channels` show that the threshold is exact. `CoinTossing`, `WeakOT` and `Privacy` are the
applications, and `Sanity` tests the definitions. `Interaction` turns descriptions of protocols into Turing machines. -/

namespace OTThreshold

example : BobKnowsOrPastThreshold := bob_knows_or_past_threshold
example : WithoutOTBobKnows := without_ot_bob_knows
example : PlainCommunication := plain_communication
example : ThresholdForSources := threshold_for_sources
example : ThresholdIsExact := threshold_is_exact
example : EightyTwoPercent := eighty_two_percent
example : RabinsChannel := rabins_channel
example : UnfairChannels := unfair_channels
example : ThresholdForProtocols := threshold_for_protocols
example : AmplifiersWorkOnProtocols := amplifiers_work_on_protocols
example : CommonForecast := common_forecast
example : Dichotomy := dichotomy
example : WeakOTNeedsOT := weak_ot_needs_ot
example : WeakOTForFree := weak_ot_for_free
example : FairCoinTossNeedsOT := fair_coin_toss_needs_ot
example : WeakOTFromOutputs := weak_ot_from_outputs
example : UselessOutputs := useless_outputs
example : PrivacyNeedsOT := privacy_needs_ot
example : PrivacyForFree := privacy_for_free
example : ThresholdAgainstAdvice := threshold_against_advice
example : WeakOTAgainstAdvice := weak_ot_against_advice
example : PrivacyAgainstAdvice := privacy_against_advice

end OTThreshold
