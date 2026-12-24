import Vrf.Math.Streams.Swap
/-! # A swap leaves a uniform string uniform -/
namespace Vrf.Streams
open Common
theorem swap_unif {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] (W : Swap S A) :
    ((unif S).bind fun s => (unif A).map (W.fill s)) = unif S := W.fill_unif
end Vrf.Streams
