-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.PrimitivesBits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::ascon::state::STATE_BITS]
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.state.STATE_BITS : Std.Usize := 320#usize

/-- [ascon_vrf::ascon::state::STATE_BYTES]
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.state.STATE_BYTES : Result Std.Usize :=
  ascon.state.STATE_BITS / 8#usize

/-- [ascon_vrf::ascon::state::state_bytes]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.state.state_bytes_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (state : vrf_primitives.ascon.State Std.U64) (bytes : Array Std.U8 40#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (vrf_primitives.ascon.State Std.U64) × (Array Std.U8 40#usize)) (Array
    Std.U8 40#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Array.index_usize state i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let a ← Array.update bytes i i6
    ok (cont (iter1, state, a))

/-- [ascon_vrf::ascon::state::state_bytes]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.state.state_bytes_loop
  (iter : core.ops.range.Range Std.Usize)
  (state : vrf_primitives.ascon.State Std.U64) (bytes : Array Std.U8 40#usize)
  :
  Result (Array Std.U8 40#usize)
  := do
  loop
    (fun (iter1, state1, bytes1) => ascon.state.state_bytes_loop.body iter1
      state1 bytes1)
    (iter, state, bytes)

/-- [ascon_vrf::ascon::state::state_bytes]:
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
def _root_.ascon_vrf.ascon.state.state_bytes
  (state : vrf_primitives.ascon.State Std.U64) :
  Result (Array Std.U8 40#usize)
  := do
  let bytes := Array.repeat 40#usize 0#u8
  let i ← ascon.state.STATE_BYTES
  ascon.state.state_bytes_loop { start := 0#usize, «end» := i } state bytes

/-- [ascon_vrf::ascon::state::load_state]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.state.load_state_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (lanes : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← «at» + i1
    let i3 ← primitives.bits.load bytes i2 8#usize
    let i4 ← lift (UScalar.cast .U64 i3)
    let a ← Array.update lanes i i4
    ok (cont (iter1, a))

/-- [ascon_vrf::ascon::state::load_state]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.state.load_state_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (lanes : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, lanes1) => ascon.state.load_state_loop.body bytes «at» iter1
      lanes1)
    (iter, lanes)

/-- [ascon_vrf::ascon::state::load_state]:
    Source: 'designs/d-symmetric/rust/src/ascon/state.rs' -/
def _root_.ascon_vrf.ascon.state.load_state
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  let lanes := Array.repeat 5#usize 0#u64
  let lanes1 ←
    ascon.state.load_state_loop { start := 0#usize, «end» := 5#usize } bytes
      «at» lanes
  ok lanes1

end ascon_vrf
