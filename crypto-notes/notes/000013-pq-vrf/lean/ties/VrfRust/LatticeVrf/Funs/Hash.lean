-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::hash::CHALLENGE]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.hash.CHALLENGE : Std.U8 := 1#u8

/-- [lattice_vrf::hash::OUTPUT]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.hash.OUTPUT : Std.U8 := 2#u8

/-- [lattice_vrf::hash::INPUT]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.hash.INPUT : Std.U8 := 0#u8

/-- [lattice_vrf::hash::SHARED_MATRIX]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.hash.SHARED_MATRIX : Std.U8 := 0#u8

/-- [lattice_vrf::hash::SECRETS]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.hash.SECRETS : Std.U8 := 1#u8

/-- [lattice_vrf::hash::BINDING_MATRIX]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.hash.BINDING_MATRIX : Std.U8 := 2#u8

/-- [lattice_vrf::hash::COINS]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.hash.COINS : Std.U8 := 3#u8

end lattice_vrf
