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

/-- [lattice_vrf::expand::{impl core::clone::Clone for lattice_vrf::expand::Response}::clone]:
    Source: 'designs/d-lattice/rust/src/expand.rs' -/
def _root_.lattice_vrf.expand.Response.Insts.CoreCloneClone.clone
  (self : expand.Response) : Result expand.Response := do
  let a ← core.array.CloneArray.clone core.clone.CloneI32 self.c
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI32) self.z
  ok { c := a, z := v }

end lattice_vrf
