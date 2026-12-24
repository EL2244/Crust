-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::DEGREE_MASKS]
    Source: 'designs/d-symmetric/rust/src/lean/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.DEGREE_MASKS : Result Std.Usize := ascon.constraints.DEGREE - 1#usize

/-- [ascon_vrf::lean::LINES]
    Source: 'designs/d-symmetric/rust/src/lean/mod.rs' -/
@[global_simps, irreducible] def _root_.ascon_vrf.lean.LINES : Std.Usize := 4#usize

/-- [ascon_vrf::lean::MASKS]
    Source: 'designs/d-symmetric/rust/src/lean/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.MASKS : Result Std.Usize := do
  let i ← lean.DEGREE_MASKS
  i + lean.LINES

end ascon_vrf
