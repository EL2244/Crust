-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf_hash

/-- [table_vrf::sha256::Sha256]
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
structure sha256.Sha256 (W : Type) where
  state : Array W 8#usize
  block : Array W 16#usize
  words_absorbed : Std.U64

/-- Trait declaration: [table_vrf::sha256::Word]
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
structure sha256.Word (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  splat : Std.U32 → Result Self
  compress : Array Self 8#usize → Array Self 16#usize → Result (Array Self
    8#usize)

/-- [table_vrf::node::Node]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf_hash.node.Node (W : Type) := Array W 8#usize

/-- [table_vrf::node::Lanes]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf_hash.node.Lanes := Array Std.U32 16#usize

end table_vrf_hash
