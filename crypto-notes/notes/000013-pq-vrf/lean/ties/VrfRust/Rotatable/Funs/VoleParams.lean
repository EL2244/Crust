-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::params::CHECKS]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.params.CHECKS : Std.Usize := 4#usize

/-- [rotatable_vrf::vole::params::BLINDERS]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.params.BLINDERS : Std.Usize := 8#usize

/-- [rotatable_vrf::vole::params::GROUPS]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.params.GROUPS : Std.Usize := 11#usize

/-- [rotatable_vrf::vole::params::MAX_OPENED_SEEDS]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.vole.params.MAX_OPENED_SEEDS : Std.Usize := 106#usize

/-- [rotatable_vrf::vole::params::DEGREE]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.params.DEGREE : Std.Usize := 9#usize

/-- [rotatable_vrf::vole::params::GROUP_SIZE]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.vole.params.GROUP_SIZE : Std.Usize := 2048#usize

/-- [rotatable_vrf::vole::params::GROUP_BITS]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.params.GROUP_BITS : Std.Usize := 11#usize

/-- [rotatable_vrf::vole::params::DELTA_BITS]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.vole.params.DELTA_BITS : Std.Usize := 121#usize

/-- [rotatable_vrf::vole::params::GRINDING_BITS]
    Source: 'designs/d-sys-transparency/rust/src/vole/params.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.params.GRINDING_BITS : Std.U32 := 9#u32

end rotatable_vrf
