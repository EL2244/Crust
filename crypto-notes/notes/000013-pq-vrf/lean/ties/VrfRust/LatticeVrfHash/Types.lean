-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.Primitives.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf_hash

/-- [lattice_vrf::hash::Stream]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[reducible]
def _root_.lattice_vrf_hash.hash.Stream := vrf_primitives.keccak.Stream

/-- [lattice_vrf::hash::KeyHash]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[reducible]
def _root_.lattice_vrf_hash.hash.KeyHash := vrf_primitives.keccak.Xof

/-- [lattice_vrf::hash::InputHash]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[reducible]
def _root_.lattice_vrf_hash.hash.InputHash := vrf_primitives.keccak.Xof

end lattice_vrf_hash
