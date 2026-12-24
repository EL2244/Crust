-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Claim
import VrfRust.LatticeVrf.Funs.Ct
import VrfRust.LatticeVrf.Funs.ExpandFan
import VrfRust.LatticeVrf.Funs.Function
import VrfRust.LatticeVrf.Funs.Hash
import VrfRust.LatticeVrf.Funs.Keys
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.U256
import VrfRust.LatticeVrf.Models.Cache
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]
variable [D : Cache]

/-- [lattice_vrf::expand::message::BINDING_CELL_BYTES]
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.expand.message.BINDING_CELL_BYTES : Std.Usize := 3#usize

/-- [lattice_vrf::expand::message::BYTES_PER_TEST]
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.expand.message.BYTES_PER_TEST : Result Std.Usize := do
  let i ← params.BINDING_ROWS * ring.DEGREE
  let i1 ← i * expand.message.BINDING_CELL_BYTES
  let i2 ← params.SCALARS * function.SCALAR_BYTES
  i1 + i2

/-- [lattice_vrf::expand::message::value_cells]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.message.value_cells_loop.body
  (claim1 : claim.Claim) (c : Std.I32) (unit_bits : Std.U32)
  (dot : Array u256.U256 4#usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (guard : ct.RangeChecks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × ct.RangeChecks) ((alloc.vec.Vec Std.U8) × ct.RangeChecks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes, guard))
  | some i =>
    let u ← Array.index_usize dot i
    let a ← claim.Claim.impl.centres claim1
    let u1 ← Array.index_usize a i
    let i1 ← lift (IScalar.cast .I64 c)
    let u2 ← u256.U256.Insts.CoreConvertFromI64.from i1
    let u3 ← u256.U256.Insts.CoreOpsArithMulU256U256.mul u1 u2
    let psi ← u256.U256.Insts.CoreOpsArithSubU256U256.sub u u3
    let i2 ← unit_bits + params.SLACK_BITS
    let cell ← u256.U256.round_down psi i2
    let a1 ← u256.U256.to_le_bytes cell
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := function.SCALAR_BYTES }
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    let i3 ← unit_bits - 1#u32
    let i4 ← params.SLACK_BITS + 1#u32
    let i5 ← u256.U256.bits psi i3 i4
    let half_units ← lift (UScalar.hcast .I32 i5)
    let i6 ← lift (c &&& 1#i32)
    let i7 ← 2#i32 <<< params.SLACK_BITS
    let guard1 ← ct.RangeChecks.keeps_from_ends guard half_units i6 i7
    ok (cont (iter1, bytes1, guard1))

/-- [lattice_vrf::expand::message::value_cells]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.message.value_cells_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (claim1 : claim.Claim) (c : Std.I32) (guard : ct.RangeChecks)
  (unit_bits : Std.U32) (dot : Array u256.U256 4#usize) :
  Result ((alloc.vec.Vec Std.U8) × ct.RangeChecks)
  := do
  loop
    (fun (iter1, bytes1, guard1) => expand.message.value_cells_loop.body claim1
      c unit_bits dot iter1 bytes1 guard1)
    (iter, bytes, guard)

/-- [lattice_vrf::expand::message::value_cells]:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
def _root_.lattice_vrf.expand.message.value_cells
  (bytes : alloc.vec.Vec Std.U8) (input : function.HashedInput)
  (claim1 : claim.Claim) (c : Std.I32) (z : Slice (Array Std.I32 256#usize))
  (guard : ct.RangeChecks) :
  Result ((alloc.vec.Vec Std.U8) × ct.RangeChecks)
  := do
  let unit_bits ← claim.Claim.unit_bits claim1
  let dot ← function.HashedInput.dot input z
  expand.message.value_cells_loop { start := 0#usize, «end» := params.SCALARS }
    bytes claim1 c guard unit_bits dot

/-- [lattice_vrf::expand::message::binding_cells]: loop body 1:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.message.binding_cells_loop0_loop0.body
  (cells : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (encoded : Array Std.U8 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    768#usize)) (Array Std.U8 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done encoded)
  | some n =>
    let i ← Array.index_usize cells n
    let cell ← lift (IScalar.hcast .U32 i)
    let i1 ← 3#usize * n
    let i2 ← lift (UScalar.cast .U8 cell)
    let encoded1 ← Array.update encoded i1 i2
    let i3 ← cell >>> 8#i32
    let i4 ← 3#usize * n
    let i5 ← i4 + 1#usize
    let i6 ← lift (UScalar.cast .U8 i3)
    let encoded2 ← Array.update encoded1 i5 i6
    let i7 ← cell >>> 16#i32
    let i8 ← 3#usize * n
    let i9 ← i8 + 2#usize
    let i10 ← lift (UScalar.cast .U8 i7)
    let a ← Array.update encoded2 i9 i10
    ok (cont (iter1, a))

/-- [lattice_vrf::expand::message::binding_cells]: loop 1:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.message.binding_cells_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cells : Array Std.I32 256#usize)
  (encoded : Array Std.U8 768#usize) :
  Result (Array Std.U8 768#usize)
  := do
  loop
    (fun (iter1, encoded1) => expand.message.binding_cells_loop0_loop0.body
      cells iter1 encoded1)
    (iter, encoded)

/-- [lattice_vrf::expand::message::binding_cells]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.message.binding_cells_loop0.body
  (c : Std.I32) (phase : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (guard : ct.RangeChecks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × ct.RangeChecks) ((alloc.vec.Vec Std.U8) × ct.RangeChecks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes, guard))
  | some row =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) phase row
    let i ← lift (c &&& 1#i32)
    let (cells, guard1) ← expand.fan.round a i guard
    let encoded := Array.repeat 768#usize 0#u8
    let encoded1 ←
      expand.message.binding_cells_loop0_loop0
        { start := 0#usize, «end» := ring.DEGREE } cells encoded
    let s ← lift (Array.to_slice encoded1)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1, guard1))

/-- [lattice_vrf::expand::message::binding_cells]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.message.binding_cells_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (c : Std.I32) (guard : ct.RangeChecks)
  (phase : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec Std.U8) × ct.RangeChecks)
  := do
  loop
    (fun (iter1, bytes1, guard1) => expand.message.binding_cells_loop0.body c
      phase iter1 bytes1 guard1)
    (iter, bytes, guard)

/-- [lattice_vrf::expand::message::binding_cells]:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
def _root_.lattice_vrf.expand.message.binding_cells
  (bytes : alloc.vec.Vec Std.U8) (key : keys.PublicKey) (c : Std.I32)
  (z : Slice (Array Std.I32 256#usize)) (guard : ct.RangeChecks) :
  Result ((alloc.vec.Vec Std.U8) × ct.RangeChecks)
  := do
  let constant := Array.repeat 256#usize 0#i32
  let constant1 ← Array.update constant 0#usize c
  let phase ← keys.PublicKey.phase key 6#usize constant1 z
  expand.message.binding_cells_loop0
    { start := 0#usize, «end» := params.BINDING_ROWS } bytes c guard phase

/-- [lattice_vrf::expand::message::first_message]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.message.first_message_loop0.body
  (key : keys.PublicKey) (c : Array Std.I32 256#usize)
  (responses : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks ×
    (alloc.vec.Vec Std.U8)) (ct.RangeChecks × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (guard, bytes))
  | some j =>
    let i ← Array.index_usize c j
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I32 256#usize))) responses j
    let s := alloc.vec.Vec.deref v
    let (bytes1, guard1) ← expand.message.binding_cells bytes key i s guard
    ok (cont (iter1, guard1, bytes1))

/-- [lattice_vrf::expand::message::first_message]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.message.first_message_loop0
  (iter : core.ops.range.Range Std.Usize) (key : keys.PublicKey)
  (c : Array Std.I32 256#usize) (guard : ct.RangeChecks)
  (responses : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ct.RangeChecks × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, guard1, bytes1) => expand.message.first_message_loop0.body key
      c responses iter1 guard1 bytes1)
    (iter, guard, bytes)

/-- [lattice_vrf::expand::message::first_message]: loop body 1:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.message.first_message_loop1.body
  (input : function.HashedInput) (claim1 : claim.Claim)
  (c : Array Std.I32 256#usize)
  (responses : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks ×
    (alloc.vec.Vec Std.U8)) (ct.RangeChecks × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (guard, bytes))
  | some j =>
    let i ← Array.index_usize c j
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I32 256#usize))) responses j
    let s := alloc.vec.Vec.deref v
    let (bytes1, guard1) ←
      expand.message.value_cells bytes input claim1 i s guard
    ok (cont (iter1, guard1, bytes1))

/-- [lattice_vrf::expand::message::first_message]: loop 1:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.message.first_message_loop1
  (iter : core.ops.range.Range Std.Usize) (input : function.HashedInput)
  (claim1 : claim.Claim) (c : Array Std.I32 256#usize) (guard : ct.RangeChecks)
  (responses : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ct.RangeChecks × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, guard1, bytes1) => expand.message.first_message_loop1.body
      input claim1 c responses iter1 guard1 bytes1)
    (iter, guard, bytes)

/-- [lattice_vrf::expand::message::first_message]:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
def _root_.lattice_vrf.expand.message.first_message
  (key : keys.PublicKey) (input : function.HashedInput) (claim1 : claim.Claim)
  (c : Array Std.I32 256#usize)
  (stretched : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result expand.message.FirstMessage
  := do
  let guard ← ct.RangeChecks.new
  let (responses, guard1) ← expand.fan.fan key c stretched guard
  let s ← claim.Claim.as_bytes claim1
  let length := Slice.len s
  let i ← 2#usize + length
  let i1 ← expand.message.BYTES_PER_TEST
  let i2 ← params.TESTS * i1
  let i3 ← i + i2
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i3
  let i4 ← lift (UScalar.cast .U16 length)
  let a ← lift (core.num.U16.to_le_bytes i4)
  let s1 ← lift (Array.to_slice a)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let s2 ← claim.Claim.as_bytes claim1
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s2
  let (guard2, bytes3) ←
    expand.message.first_message_loop0
      { start := 0#usize, «end» := params.TESTS } key c guard1 responses bytes2
  let (guard3, bytes4) ←
    expand.message.first_message_loop1
      { start := 0#usize, «end» := params.TESTS } input claim1 c guard2
      responses bytes3
  let c1 ← ct.RangeChecks.passed guard3
  ok { bytes := bytes4, guard_passed := c1 }

/-- [lattice_vrf::expand::message::challenge]:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
def _root_.lattice_vrf.expand.message.challenge
  (input : function.HashedInput) (message : expand.message.FirstMessage) :
  Result expand.message.Challenge
  := do
  let bits := Array.repeat 16#usize 0#u8
  let s := alloc.vec.Vec.deref message.bytes
  let s1 ← hash.InputHash.stream input.hash hash.CHALLENGE s
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut bits)
  let (_, s3) ← hash.Stream.fill s1 s2
  let bits1 := to_slice_mut_back s3
  ok bits1

/-- [lattice_vrf::expand::message::{lattice_vrf::expand::message::Challenge}::bit]:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
def _root_.lattice_vrf.expand.message.Challenge.bit
  (self : expand.message.Challenge) (j : Std.Usize) : Result ct.Choice := do
  let i ← j / 8#usize
  let i1 ← Array.index_usize self i
  let i2 ← j % 8#usize
  let i3 ← i1 >>> i2
  let i4 ← lift (UScalar.cast .U64 i3)
  ct.Choice.odd i4

/-- [lattice_vrf::expand::message::{lattice_vrf::expand::message::Challenge}::is_answered_by]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.message.Challenge.is_answered_by_loop.body
  (self : expand.message.Challenge) (c : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let c1 ← expand.message.Challenge.bit self j
    let b ← ct.Choice.declassify c1
    let i ← Array.index_usize c j
    let i1 ← lift (i &&& 1#i32)
    ok (cont (iter1, all && (b = (i1 = 1#i32))))

/-- [lattice_vrf::expand::message::{lattice_vrf::expand::message::Challenge}::is_answered_by]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.message.Challenge.is_answered_by_loop
  (iter : core.ops.range.Range Std.Usize) (self : expand.message.Challenge)
  (c : Array Std.I32 256#usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => expand.message.Challenge.is_answered_by_loop.body
      self c iter1 all1)
    (iter, all)

/-- [lattice_vrf::expand::message::{lattice_vrf::expand::message::Challenge}::is_answered_by]:
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[reducible]
def _root_.lattice_vrf.expand.message.Challenge.is_answered_by
  (self : expand.message.Challenge) (c : Array Std.I32 256#usize) :
  Result Bool
  := do
  expand.message.Challenge.is_answered_by_loop
    { start := 0#usize, «end» := params.TESTS } self c true

end lattice_vrf
