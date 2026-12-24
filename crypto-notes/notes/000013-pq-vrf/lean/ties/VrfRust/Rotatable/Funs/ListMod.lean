-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ListMultilinear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::messages_per_layer]:
    Source: 'designs/d-sys-transparency/rust/src/list/mod.rs' -/
def _root_.rotatable_vrf.list.messages_per_layer
  (log_rows : Std.Usize) (gates : Std.Usize) : Result Std.Usize := do
  let i ← 2#usize * log_rows
  let i1 ← list.multilinear.variables gates
  let i2 ← 2#usize * i1
  let i3 ← i + i2
  i3 + 3#usize

end rotatable_vrf
