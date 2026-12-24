-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.Primitives.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_hash

/-- [rotatable_vrf::hash::Text]
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
structure hash.Text where
  xof : vrf_primitives.keccak.Xof

/-- [rotatable_vrf::vole::proof::First]
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
structure vole.proof.First where
  salt : Std.U128
  layout : Array (Array Std.Usize 2#usize) 9#usize
  commitments : alloc.vec.Vec (Array Std.U8 32#usize)
  corrections : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  garbled : alloc.vec.Vec (alloc.vec.Vec Std.U64)

end rotatable_hash
