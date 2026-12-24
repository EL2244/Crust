import VrfRefine.AsconRing.Proof.AesFigures
/-! # The crate ascon-ring-vrf: top theorems -/
namespace VrfRefine.AsconRing.Main
open ascon_ring_vrf
theorem verifies [Ext] (u T) : Verifies u T := AsconRing.verifies
theorem parses : Parses := AsconRing.parses
theorem loads [Ext] (u T) : Loads u T := AsconRing.loads
theorem evaluates [Ext] (u T) : Evaluates u T := AsconRing.evaluates
theorem proves [Ext] (u T) : Proves u T ∧ Rereads u T := ⟨AsconRing.proves, rereads⟩
theorem accepts : Accepts := AsconRing.accepts
theorem plays : Plays := AsconRing.plays
theorem anyKey : AnyKey := AsconRing.anyKey
theorem unbiased : Unbiased := AsconRing.unbiased
theorem honest : Honest := AsconRing.honest
theorem secrecy : Secret := AsconRing.secrecy
theorem own : Own := AsconRing.own
theorem figures : Figures := AsconRing.figures
theorem routes : Routes := AsconRing.routes
theorem carries : AesCarries ∧ ShakeCarries := ⟨aesCarries, shakeCarries⟩
theorem aesOwn : AesOwn := AsconRing.aesOwn
theorem transfers : Transfers := AsconRing.transfers
theorem aesCorrect : AesCorrect := AsconRing.aesCorrect
theorem shakeAnyKey : ShakeAnyKey := AsconRing.shakeAnyKey
open Vrf.Ring.Top
theorem shakeHonest : ShakeHonest := shakeHonest_of calledSimSound
theorem aesAnyKey : AesAnyKey := aesAnyKey_of aesSound aesSoundClassical codeBinds
theorem aesHonest : AesHonest := aesHonest_of aesHides aesSimSound codeBinds
theorem figured : AesFigured ∧ ShakeFigured := ⟨aesFigured_of aesAnyKey aesHonest codeBinds, shakeFigured_of shakeHonest⟩
end VrfRefine.AsconRing.Main
