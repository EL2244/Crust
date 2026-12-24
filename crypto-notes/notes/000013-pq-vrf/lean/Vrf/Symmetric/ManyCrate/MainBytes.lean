import Vrf.Symmetric.ManyCrate.Witness.BytesThird
/-! # The bounds for many owners against quantum queries, on the crate's bytes -/
namespace Vrf.Symmetric.ManyCrate.Main
theorem bytesQuantum : Coded.ManyQuantum := Coded.manyQuantum
theorem bytesJoined : Coded.ManyJoined := Coded.manyJoined
theorem bytesApplied : Coded.BytesApplied := Coded.bytesApplied
end Vrf.Symmetric.ManyCrate.Main
