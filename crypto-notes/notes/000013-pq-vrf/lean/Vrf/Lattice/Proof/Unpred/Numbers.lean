import Vrf.Lattice.Proof.Unpred.Plan
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Lattice.Proof.Bytes.Small
import Vrf.Math.Negacyclic.Proof.Widths
/-! # The four sets have the margins -/
namespace Vrf.Lattice.Unpred
open Vrf.Lattice.Streams Vrf.Math.Negacyclic
theorem margins : Margins := by
  have l := Main.sets.1
  refine ⟨⟨allSized.1, l _ (by simp), primes.1, ?_, ?_, ?_, ?_⟩, ⟨allSized.2.1, l _ (by simp), primes.2.1, ?_, ?_, ?_, ?_⟩,
    ⟨allSized.2.2.1, l _ (by simp), primes.2.1, ?_, ?_, ?_, ?_⟩, ⟨allSized.2.2.2, l _ (by simp), primes.1, ?_, ?_, ?_, ?_⟩⟩ <;>
  (try unfold Below) <;> decide +kernel
end Vrf.Lattice.Unpred
