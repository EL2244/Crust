import VrfRust.LatticeVrf.Types
/-! # The cache module of the crate lattice-vrf, as a call that leaves the translated code -/
open Aeneas Aeneas.Std Result
namespace lattice_vrf

class Cache where
  shared : Usize → Result ring.Matrix

def cache.shared [D : Cache] := D.shared
end lattice_vrf
