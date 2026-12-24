-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.Primitives.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf_hash

/-- [ascon_vrf::primitives::backend::chosen::Block]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block := Std.U128

end ascon_vrf_hash
