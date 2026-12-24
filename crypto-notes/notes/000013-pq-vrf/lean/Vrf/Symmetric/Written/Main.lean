import Vrf.Symmetric.Written.Proof.Coded
import Vrf.Symmetric.Many.Main
/-! # Simulators, quantum counts and the ideal permutation, on strings -/
namespace Vrf.Symmetric.Written
theorem delta : WrittenDelta := writtenDelta
theorem counts : WrittenCounts := writtenCounts
theorem simulators : Coded.Simulators := Coded.simulators
theorem bridge : Coded.Bridge := Coded.bridge Many.Main.crateBridge
theorem deltaBridge : Coded.DeltaBridge := Coded.deltaBridge Many.Main.crateDelta
end Vrf.Symmetric.Written
