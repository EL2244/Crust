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

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::input_mask]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.input_mask
  (self : ascon.function.Key) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  let i ← lift (UScalar.cast .U64 self.k3)
  ok (Array.make 5#usize [ self.k1, 0#u64, i, 0#u64, self.k2 ])

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::middle_state]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.middle_state
  (self : ascon.function.Key) (point : vrf_primitives.ascon.State Std.U64) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  let s ← ascon.function.Key.input_mask self
  let s1 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane point s
  vrf_primitives.ascon.State.forwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s1
    0#usize 6#usize

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::lifted]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.lifted
  (self : ascon.function.Key) : Result (Array Std.U64 4#usize) := do
  let i ← lift (self.k1 &&& self.k2)
  let i1 ← lift (UScalar.cast .U64 self.k3)
  ok (Array.make 4#usize [ self.k1, self.k2, i, i1 ])

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::output_mask]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.output_mask
  (self : ascon.function.Key) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  ok (Array.make 5#usize [ 0#u64, 0#u64, 0#u64, self.k1, self.k2 ])

/-- [ascon_vrf::ascon::function::LIFTED_KEY_BYTES]
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.function.LIFTED_KEY_BYTES : Std.Usize := 25#usize

/-- [ascon_vrf::ascon::function::{impl core::clone::Clone for ascon_vrf::ascon::function::Key}::clone]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.Insts.CoreCloneClone.clone
  (self : ascon.function.Key) : Result ascon.function.Key := do
  ok self

/-- Trait implementation: [ascon_vrf::ascon::function::{impl core::clone::Clone for ascon_vrf::ascon::function::Key}]
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.function.Key.Insts.CoreCloneClone : core.clone.Clone
  ascon.function.Key := {
  clone := ascon.function.Key.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::ascon::function::{impl core::marker::Copy for ascon_vrf::ascon::function::Key}]
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.function.Key.Insts.CoreMarkerCopy : core.marker.Copy
  ascon.function.Key := {
  cloneInst := ascon.function.Key.Insts.CoreCloneClone
}

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::BYTES]
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.function.Key.BYTES : Std.Usize := 17#usize

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::from_bytes]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.from_bytes
  (bytes : Array Std.U8 17#usize) : Result ascon.function.Key := do
  let s ← lift (Array.to_slice bytes)
  let i ← primitives.bits.load s 0#usize 8#usize
  let i1 ← lift (UScalar.cast .U64 i)
  let s1 ← lift (Array.to_slice bytes)
  let i2 ← primitives.bits.load s1 8#usize 8#usize
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Array.index_usize bytes 16#usize
  ok { k1 := i1, k2 := i3, k3 := i4 }

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::to_bytes]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.to_bytes
  (self : ascon.function.Key) : Result (Array Std.U8 17#usize) := do
  let bytes := Array.repeat 17#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := 8#usize }
  let a ← lift (core.num.U64.to_le_bytes self.k1)
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let bytes1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes1
      { start := 8#usize, «end» := 16#usize }
  let a1 ← lift (core.num.U64.to_le_bytes self.k2)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let bytes2 := index_mut_back1 s5
  Array.update bytes2 16#usize self.k3

/-- [ascon_vrf::ascon::function::{ascon_vrf::ascon::function::Key}::evaluate]:
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
def _root_.ascon_vrf.ascon.function.Key.evaluate
  (self : ascon.function.Key) (point : vrf_primitives.ascon.State Std.U64) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  let mask ← ascon.function.Key.output_mask self
  let mask1 ←
    vrf_primitives.ascon.State.linear vrf_primitives.U64.Insts.Vrf_primitivesAsconLane mask
  let s ← ascon.function.Key.middle_state self point
  let s1 ←
    vrf_primitives.ascon.State.forwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s
      6#usize 12#usize
  vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s1 mask1

end ascon_vrf
