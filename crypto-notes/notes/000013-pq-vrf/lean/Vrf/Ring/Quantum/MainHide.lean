import Vrf.Ring.Quantum.Proof.Hide.Top
/-! # Zero knowledge on the code's calls, against quantum queries -/
namespace Vrf.Ring
theorem simulatorLifts : ToldLifts := toldLifts
theorem hidesCalled : CalledHides := calledHides
theorem hidesCalledAt : CalledHidesAt := calledHidesAt
theorem hidesFigures : PrefixFigures := prefixFigures
end Vrf.Ring
