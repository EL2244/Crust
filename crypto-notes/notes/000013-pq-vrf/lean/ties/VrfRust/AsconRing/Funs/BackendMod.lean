-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendPortable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::backend::BATCH]
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.backend.BATCH : Std.Usize := 8#usize

/-- [ascon_ring_vrf::backend::mul]:
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
def _root_.ascon_ring_vrf.backend.mul
  (a : primitives.field.Gf128) (b : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  backend.portable.mul a b

/-- [ascon_ring_vrf::backend::dot]:
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
def _root_.ascon_ring_vrf.backend.dot
  (a : Slice primitives.field.Gf128) (b : Slice primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  massert (i = i1)
  backend.portable.dot a b

/-- [ascon_ring_vrf::backend::mul_each]:
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
def _root_.ascon_ring_vrf.backend.mul_each
  {N : Std.Usize} (a : Array primitives.field.Gf128 N)
  (b : Array primitives.field.Gf128 N) :
  Result (Array primitives.field.Gf128 N)
  := do
  backend.portable.mul_each a b

end ascon_ring_vrf
