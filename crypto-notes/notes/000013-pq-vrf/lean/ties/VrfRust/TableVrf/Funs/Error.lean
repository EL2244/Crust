-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::error::check_length]:
    Source: 'designs/d-hash/rust/src/error.rs' -/
def _root_.table_vrf.error.check_length
  (bytes : Slice Std.U8) (expected : Std.Usize) :
  Result (core.result.Result Unit error.Error)
  := do
  let actual := Slice.len bytes
  if actual = expected
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (error.Error.Length expected actual))

end table_vrf
