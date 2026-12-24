-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconCommitment
import VrfRust.AsconVrf.Funs.AsconFunction
import VrfRust.AsconVrf.Funs.AsconState
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
import VrfRust.AsconVrf.Funs.PrimitivesBlock
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::LEN]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.statement.WitnessBits.LEN : Std.Usize := 840#usize

/-- [ascon_vrf::ascon::statement::input_point]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.input_point
  (commitment : ascon.commitment.KeyCommitment) (input : Slice Std.U8) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  let a ← oracle.input_point commitment input
  let s ← lift (Array.to_slice a)
  ascon.state.load_state s 0#usize

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::Statement<'a>}::evaluate]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.Statement.evaluate
  (commitment : ascon.commitment.KeyCommitment) (input : Slice Std.U8)
  (key : ascon.function.Key) :
  Result ascon.statement.Statement
  := do
  let s ← ascon.statement.input_point commitment input
  let s1 ← ascon.function.Key.evaluate key s
  let value ← ascon.state.state_bytes s1
  ok { commitment, input, value }

/-- [ascon_vrf::ascon::statement::join]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.join
  (low : Std.U64) (high : Std.U64) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U128 low)
  let i1 ← lift (UScalar.cast .U128 high)
  let i2 ← i1 <<< 64#i32
  ok (i ||| i2)

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::Statement<'a>}::witness]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.Statement.witness
  (self : ascon.statement.Statement) (key : ascon.function.Key) :
  Result ascon.statement.WitnessBits
  := do
  let k ← ascon.function.Key.lifted key
  let s ← ascon.statement.input_point self.commitment self.input
  let s1 ← ascon.function.Key.middle_state key s
  let s2 ← ascon.commitment.KeyCommitment.point self.commitment
  let s3 ← ascon.function.Key.middle_state key s2
  let i ← Array.index_usize k 0#usize
  let i1 ← Array.index_usize k 1#usize
  let i2 ← ascon.statement.join i i1
  let i3 ← Array.index_usize k 2#usize
  let i4 ← Array.index_usize s1 0#usize
  let i5 ← ascon.statement.join i3 i4
  let i6 ← Array.index_usize s1 1#usize
  let i7 ← Array.index_usize s1 2#usize
  let i8 ← ascon.statement.join i6 i7
  let i9 ← Array.index_usize s1 3#usize
  let i10 ← Array.index_usize s1 4#usize
  let i11 ← ascon.statement.join i9 i10
  let i12 ← Array.index_usize s3 0#usize
  let i13 ← Array.index_usize s3 1#usize
  let i14 ← ascon.statement.join i12 i13
  let i15 ← Array.index_usize s3 2#usize
  let i16 ← Array.index_usize s3 3#usize
  let i17 ← ascon.statement.join i15 i16
  let i18 ← Array.index_usize s3 4#usize
  let i19 ← Array.index_usize k 3#usize
  let i20 ← ascon.statement.join i18 i19
  ok (Array.make 7#usize [ i2, i5, i8, i11, i14, i17, i20 ])

/-- [ascon_vrf::ascon::statement::{impl core::clone::Clone for ascon_vrf::ascon::statement::WitnessBits}::clone]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.WitnessBits.Insts.CoreCloneClone.clone
  (self : ascon.statement.WitnessBits) :
  Result ascon.statement.WitnessBits
  := do
  ok self

/-- Trait implementation: [ascon_vrf::ascon::statement::{impl core::clone::Clone for ascon_vrf::ascon::statement::WitnessBits}]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.statement.WitnessBits.Insts.CoreCloneClone : core.clone.Clone
  ascon.statement.WitnessBits := {
  clone := ascon.statement.WitnessBits.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::ascon::statement::{impl core::marker::Copy for ascon_vrf::ascon::statement::WitnessBits}]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.statement.WitnessBits.Insts.CoreMarkerCopy : core.marker.Copy
  ascon.statement.WitnessBits := {
  cloneInst := ascon.statement.WitnessBits.Insts.CoreCloneClone
}

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::WORDS]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.statement.WitnessBits.WORDS : Result Std.Usize :=
  core.num.Usize.div_ceil ascon.statement.WitnessBits.LEN 128#usize

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::TAIL_BYTES]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.statement.WitnessBits.TAIL_BYTES : Result Std.Usize := do
  let i ← ascon.statement.WitnessBits.LEN / 8#usize
  i - primitives.block.Block.BYTES

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::ZERO]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.statement.WitnessBits.ZERO : ascon.statement.WitnessBits :=
  let a := Array.repeat 7#usize 0#u128
  a

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::load_tail]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.statement.WitnessBits.load_tail_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U128 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    7#usize)) (Array Std.U128 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← 16#usize * i1
    let i3 ← «at» + i2
    let i4 ← primitives.bits.load bytes i3 16#usize
    let a ← Array.update words i i4
    ok (cont (iter1, a))

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::load_tail]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.statement.WitnessBits.load_tail_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (words : Array Std.U128 7#usize) :
  Result (Array Std.U128 7#usize)
  := do
  loop
    (fun (iter1, words1) => ascon.statement.WitnessBits.load_tail_loop.body
      bytes «at» iter1 words1)
    (iter, words)

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::load_tail]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.WitnessBits.load_tail
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result ascon.statement.WitnessBits
  := do
  let words := Array.repeat 7#usize 0#u128
  let i ← ascon.statement.WitnessBits.WORDS
  let i1 ← i - 1#usize
  let words1 ←
    ascon.statement.WitnessBits.load_tail_loop
      { start := 1#usize, «end» := i1 } bytes «at» words
  let i2 ← «at» + 80#usize
  let i3 ← primitives.bits.load bytes i2 9#usize
  let i4 ← ascon.statement.WitnessBits.WORDS
  let i5 ← i4 - 1#usize
  let words2 ← Array.update words1 i5 i3
  ok words2

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::store_tail]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.statement.WitnessBits.store_tail_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : ascon.statement.WitnessBits)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ascon.statement.WitnessBits × (alloc.vec.Vec Std.U8))
    (ascon.statement.WitnessBits × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, bytes))
  | some i =>
    let i1 ← Array.index_usize self i
    let bytes1 ← primitives.bits.store bytes i1 16#usize
    ok (cont (iter1, self, bytes1))

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::store_tail]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.statement.WitnessBits.store_tail_loop
  (iter : core.ops.range.Range Std.Usize) (self : ascon.statement.WitnessBits)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ascon.statement.WitnessBits × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, bytes1) =>
      ascon.statement.WitnessBits.store_tail_loop.body iter1 self1 bytes1)
    (iter, self, bytes)

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::store_tail]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.WitnessBits.store_tail
  (self : ascon.statement.WitnessBits) (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← ascon.statement.WitnessBits.WORDS
  let i1 ← i - 1#usize
  let (self1, bytes1) ←
    ascon.statement.WitnessBits.store_tail_loop
      { start := 1#usize, «end» := i1 } self bytes
  let i2 ← ascon.statement.WitnessBits.WORDS
  let i3 ← i2 - 1#usize
  let i4 ← Array.index_usize self1 i3
  primitives.bits.store bytes1 i4 9#usize

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::head]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.WitnessBits.head
  (self : ascon.statement.WitnessBits) :
  Result primitives.backend.chosen.Block
  := do
  let i ← Array.index_usize self 0#usize
  primitives.backend.chosen.Block.new i

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::bit]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.WitnessBits.bit
  (self : ascon.statement.WitnessBits) (index : Std.Usize) : Result Bool := do
  let i ← index / 128#usize
  let i1 ← Array.index_usize self i
  let i2 ← index % 128#usize
  primitives.bits.bit i1 i2

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::add]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.statement.WitnessBits.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : ascon.statement.WitnessBits)
  (other : ascon.statement.WitnessBits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ascon.statement.WitnessBits × ascon.statement.WitnessBits)
    ascon.statement.WitnessBits)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize other i
    let i2 ← Array.index_usize self i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update self i i3
    ok (cont (iter1, a, other))

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::add]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.statement.WitnessBits.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : ascon.statement.WitnessBits)
  (other : ascon.statement.WitnessBits) :
  Result ascon.statement.WitnessBits
  := do
  loop
    (fun (iter1, self1, other1) => ascon.statement.WitnessBits.add_loop.body
      iter1 self1 other1)
    (iter, self, other)

/-- [ascon_vrf::ascon::statement::{ascon_vrf::ascon::statement::WitnessBits}::add]:
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
def _root_.ascon_vrf.ascon.statement.WitnessBits.add
  (self : ascon.statement.WitnessBits) (other : ascon.statement.WitnessBits) :
  Result ascon.statement.WitnessBits
  := do
  let i ← ascon.statement.WitnessBits.WORDS
  ascon.statement.WitnessBits.add_loop { start := 0#usize, «end» := i } self
    other

end ascon_vrf
