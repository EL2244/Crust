-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchBlock
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.FieldGf128
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::bitslice::BLOCK_VARIABLES]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.list.bitslice.BLOCK_VARIABLES : Std.Usize := 9#usize

/-- [rotatable_vrf::list::bitslice::BLOCK_ROWS]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.list.bitslice.BLOCK_ROWS : Std.Usize := 512#usize

/-- [rotatable_vrf::list::bitslice::TABLE_WIRES]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.list.bitslice.TABLE_WIRES : Std.Usize := 6#usize

/-- [rotatable_vrf::list::bitslice::TABLE_SIZE]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.list.bitslice.TABLE_SIZE : Std.Usize := 64#usize

/-- [rotatable_vrf::list::bitslice::TABLES]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.bitslice.TABLES : Std.Usize := 4#usize

/-- [rotatable_vrf::list::bitslice::BATCH_WIRES]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.list.bitslice.BATCH_WIRES : Std.Usize := 24#usize

/-- [rotatable_vrf::list::bitslice::{impl core::clone::Clone for rotatable_vrf::list::bitslice::Planes}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.Planes.Insts.CoreCloneClone.clone
  (self : list.bitslice.Planes) : Result list.bitslice.Planes := do
  ok self

/-- Trait implementation: [rotatable_vrf::list::bitslice::{impl core::clone::Clone for rotatable_vrf::list::bitslice::Planes}]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.bitslice.Planes.Insts.CoreCloneClone : core.clone.Clone
  list.bitslice.Planes := {
  clone := list.bitslice.Planes.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Planes}::zero]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.Planes.zero : Result list.bitslice.Planes := do
  let b ← arch.block.Block.splat 0#u64
  let a := Array.repeat 64#usize b
  let b1 ← arch.block.Block.splat 0#u64
  let a1 := Array.repeat 64#usize b1
  ok { low := a, high := a1 }

/-- [rotatable_vrf::list::bitslice::exchange]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.exchange_loop.body
  (N : Std.Usize) (mask : arch.block.Block)
  (iter : core.ops.range.Range Std.Usize)
  (rows : Array arch.block.Block 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.block.Block 64#usize)) (Array arch.block.Block 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let i1 ← i / N
    let i2 ← i1 * N
    let upper ← i + i2
    let a ← Array.index_usize rows upper
    let i3 ← upper + N
    let b ← Array.index_usize rows i3
    let i4 ← lift (UScalar.cast .U32 N)
    let b1 ← arch.block.Block.shift_down a i4
    let b2 ← arch.block.Block.xor b1 b
    let difference ← arch.block.Block.and b2 mask
    let b3 ← arch.block.Block.xor b difference
    let i5 ← upper + N
    let rows1 ← Array.update rows i5 b3
    let i6 ← lift (UScalar.cast .U32 N)
    let b4 ← arch.block.Block.shift_up difference i6
    let b5 ← arch.block.Block.xor a b4
    let a1 ← Array.update rows1 upper b5
    ok (cont (iter1, a1))

/-- [rotatable_vrf::list::bitslice::exchange]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.exchange_loop
  (N : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Array arch.block.Block 64#usize) (mask : arch.block.Block) :
  Result (Array arch.block.Block 64#usize)
  := do
  loop
    (fun (iter1, rows1) => list.bitslice.exchange_loop.body N mask iter1 rows1)
    (iter, rows)

/-- [rotatable_vrf::list::bitslice::exchange]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.exchange
  (N : Std.Usize) (rows : Array arch.block.Block 64#usize) (mask : Std.U64) :
  Result (Array arch.block.Block 64#usize)
  := do
  let mask1 ← arch.block.Block.splat mask
  list.bitslice.exchange_loop N { start := 0#usize, «end» := 32#usize } rows
    mask1

/-- [rotatable_vrf::list::bitslice::transpose_squares]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.transpose_squares
  (rows : Array arch.block.Block 64#usize) :
  Result (Array arch.block.Block 64#usize)
  := do
  let rows1 ← list.bitslice.exchange 1#usize rows 6148914691236517205#u64
  let rows2 ← list.bitslice.exchange 2#usize rows1 3689348814741910323#u64
  let rows3 ← list.bitslice.exchange 4#usize rows2 1085102592571150095#u64
  let rows4 ← list.bitslice.exchange 8#usize rows3 71777214294589695#u64
  let rows5 ← list.bitslice.exchange 16#usize rows4 281470681808895#u64
  list.bitslice.exchange 32#usize rows5 4294967295#u64

/-- [rotatable_vrf::list::bitslice::scatter]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.scatter_loop.body
  (i : Std.Usize) (low : Array Std.U64 8#usize) (high : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (elements : Array arch.poly.Gf128 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Gf128 512#usize)) (Array arch.poly.Gf128 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done elements)
  | some word =>
    let q ← word / 2#usize
    let i1 ← word % 2#usize
    let i2 ← 64#usize * i1
    let j ← i2 + i
    let i3 ← Array.index_usize low word
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← Array.index_usize high word
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i6 <<< 64#i32
    let i8 ← lift (i4 ||| i7)
    let g ← arch.poly.Gf128.new i8
    let i9 ← 4#usize * j
    let i10 ← i9 + q
    let a ← Array.update elements i10 g
    ok (cont (iter1, a))

/-- [rotatable_vrf::list::bitslice::scatter]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.scatter_loop
  (iter : core.ops.range.Range Std.Usize)
  (elements : Array arch.poly.Gf128 512#usize) (i : Std.Usize)
  (low : Array Std.U64 8#usize) (high : Array Std.U64 8#usize) :
  Result (Array arch.poly.Gf128 512#usize)
  := do
  loop
    (fun (iter1, elements1) => list.bitslice.scatter_loop.body i low high iter1
      elements1)
    (iter, elements)

/-- [rotatable_vrf::list::bitslice::scatter]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.scatter
  (elements : Array arch.poly.Gf128 512#usize) (i : Std.Usize)
  (low : arch.block.Block) (high : arch.block.Block) :
  Result (Array arch.poly.Gf128 512#usize)
  := do
  let low1 ← arch.block.Block.words low
  let high1 ← arch.block.Block.words high
  list.bitslice.scatter_loop { start := 0#usize, «end» := 8#usize } elements i
    low1 high1

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Planes}::into_elements]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Planes.into_elements_loop.body
  (low : Array arch.block.Block 64#usize)
  (high : Array arch.block.Block 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (elements : Array arch.poly.Gf128 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Gf128 512#usize)) (Array arch.poly.Gf128 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done elements)
  | some i =>
    let b ← Array.index_usize low i
    let b1 ← Array.index_usize high i
    let elements1 ← list.bitslice.scatter elements i b b1
    ok (cont (iter1, elements1))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Planes}::into_elements]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Planes.into_elements_loop
  (iter : core.ops.range.Range Std.Usize)
  (low : Array arch.block.Block 64#usize)
  (high : Array arch.block.Block 64#usize)
  (elements : Array arch.poly.Gf128 512#usize) :
  Result (Array arch.poly.Gf128 512#usize)
  := do
  loop
    (fun (iter1, elements1) => list.bitslice.Planes.into_elements_loop.body low
      high iter1 elements1)
    (iter, elements)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Planes}::into_elements]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.Planes.into_elements
  (self : list.bitslice.Planes) :
  Result (Array arch.poly.Gf128 512#usize)
  := do
  let low ← list.bitslice.transpose_squares self.low
  let high ← list.bitslice.transpose_squares self.high
  let g ← field.gf128.Gf128.zero
  let elements := Array.repeat 512#usize g
  list.bitslice.Planes.into_elements_loop
    { start := 0#usize, «end» := 64#usize } low high elements

/-- [rotatable_vrf::list::bitslice::wire_or_zero]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.wire_or_zero
  (wires : Slice arch.block.Block) (i : Std.Usize) :
  Result arch.block.Block
  := do
  let i1 := Slice.len wires
  if i < i1
  then Slice.index_usize wires i
  else arch.block.Block.splat 0#u64

/-- [rotatable_vrf::list::bitslice::sums]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.sums
  (wires : Slice arch.block.Block) (start : Std.Usize) :
  Result (Array arch.block.Block 8#usize)
  := do
  let a ← list.bitslice.wire_or_zero wires start
  let i ← start + 1#usize
  let b ← list.bitslice.wire_or_zero wires i
  let i1 ← start + 2#usize
  let c ← list.bitslice.wire_or_zero wires i1
  let ab ← arch.block.Block.xor a b
  let b1 ← arch.block.Block.splat 0#u64
  let b2 ← arch.block.Block.xor a c
  let b3 ← arch.block.Block.xor b c
  let b4 ← arch.block.Block.xor ab c
  ok (Array.make 8#usize [ b1, a, b, ab, c, b2, b3, b4 ])

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::new]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.Tables.new : Result list.bitslice.Tables := do
  let b ← arch.block.Block.splat 0#u64
  let a := Array.repeat 64#usize b
  let a1 := Array.repeat 4#usize a
  ok a1

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::fill]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Tables.fill_loop0_loop0_loop0.body
  (table : Std.Usize) (low : Array arch.block.Block 8#usize)
  (high : Array arch.block.Block 8#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables)
    list.bitslice.Tables)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let b ← Array.index_usize low j
    let b1 ← Array.index_usize high i
    let b2 ← arch.block.Block.xor b b1
    let i1 ← 8#usize * i
    let i2 ← i1 + j
    let (a, index_mut_back) ← Array.index_mut_usize self table
    let a1 ← Array.update a i2 b2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::fill]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Tables.fill_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables)
  (table : Std.Usize) (low : Array arch.block.Block 8#usize)
  (high : Array arch.block.Block 8#usize) (i : Std.Usize) :
  Result list.bitslice.Tables
  := do
  loop
    (fun (iter1, self1) => list.bitslice.Tables.fill_loop0_loop0_loop0.body
      table low high i iter1 self1)
    (iter, self)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::fill]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Tables.fill_loop0_loop0.body
  (table : Std.Usize) (low : Array arch.block.Block 8#usize)
  (high : Array arch.block.Block 8#usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables)
    list.bitslice.Tables)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ←
      list.bitslice.Tables.fill_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } self table low high i
    ok (cont (iter1, self1))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::fill]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Tables.fill_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables)
  (table : Std.Usize) (low : Array arch.block.Block 8#usize)
  (high : Array arch.block.Block 8#usize) :
  Result list.bitslice.Tables
  := do
  loop
    (fun (iter1, self1) => list.bitslice.Tables.fill_loop0_loop0.body table low
      high iter1 self1)
    (iter, self)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::fill]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Tables.fill_loop0.body
  (wires : Slice arch.block.Block) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables)
    list.bitslice.Tables)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some table =>
    let i ← list.bitslice.TABLE_WIRES * table
    let i1 ← start + i
    let low ← list.bitslice.sums wires i1
    let i2 ← list.bitslice.TABLE_WIRES * table
    let i3 ← start + i2
    let i4 ← i3 + 3#usize
    let high ← list.bitslice.sums wires i4
    let self1 ←
      list.bitslice.Tables.fill_loop0_loop0
        { start := 0#usize, «end» := 8#usize } self table low high
    ok (cont (iter1, self1))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::fill]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Tables.fill_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables)
  (wires : Slice arch.block.Block) (start : Std.Usize) :
  Result list.bitslice.Tables
  := do
  loop
    (fun (iter1, self1) => list.bitslice.Tables.fill_loop0.body wires start
      iter1 self1)
    (iter, self)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::fill]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.bitslice.Tables.fill
  (self : list.bitslice.Tables) (wires : Slice arch.block.Block)
  (start : Std.Usize) :
  Result list.bitslice.Tables
  := do
  list.bitslice.Tables.fill_loop0
    { start := 0#usize, «end» := list.bitslice.TABLES } self wires start

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::add_to]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Tables.add_to_loop0_loop0.body
  (subsets : Array (Array Std.U8 4#usize) 64#usize) (plane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables)
  (sum : arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables
    × arch.block.Block) (list.bitslice.Tables × arch.block.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some table =>
    let a ← Array.index_usize subsets plane
    let i ← Array.index_usize a table
    let i1 ← lift (UScalar.cast .Usize i)
    let subset ← i1 % list.bitslice.TABLE_SIZE
    let a1 ← Array.index_usize self table
    let b ← Array.index_usize a1 subset
    let sum1 ← arch.block.Block.xor sum b
    ok (cont (iter1, self, sum1))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::add_to]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Tables.add_to_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables)
  (subsets : Array (Array Std.U8 4#usize) 64#usize) (plane : Std.Usize)
  (sum : arch.block.Block) :
  Result (list.bitslice.Tables × arch.block.Block)
  := do
  loop
    (fun (iter1, self1, sum1) => list.bitslice.Tables.add_to_loop0_loop0.body
      subsets plane iter1 self1 sum1)
    (iter, self, sum)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::add_to]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Tables.add_to_loop0.body
  (subsets : Array (Array Std.U8 4#usize) 64#usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables)
  (planes : Array arch.block.Block 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables
    × (Array arch.block.Block 64#usize)) (Array arch.block.Block 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some plane =>
    let sum ← Array.index_usize planes plane
    let (self1, sum1) ←
      list.bitslice.Tables.add_to_loop0_loop0
        { start := 0#usize, «end» := list.bitslice.TABLES } self subsets plane
        sum
    let a ← Array.update planes plane sum1
    ok (cont (iter1, self1, a))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::add_to]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Tables.add_to_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.bitslice.Tables)
  (subsets : Array (Array Std.U8 4#usize) 64#usize)
  (planes : Array arch.block.Block 64#usize) :
  Result (Array arch.block.Block 64#usize)
  := do
  loop
    (fun (iter1, self1, planes1) => list.bitslice.Tables.add_to_loop0.body
      subsets iter1 self1 planes1)
    (iter, self, planes)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Tables}::add_to]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.bitslice.Tables.add_to
  (self : list.bitslice.Tables)
  (subsets : Array (Array Std.U8 4#usize) 64#usize)
  (planes : Array arch.block.Block 64#usize) :
  Result (Array arch.block.Block 64#usize)
  := do
  list.bitslice.Tables.add_to_loop0 { start := 0#usize, «end» := 64#usize }
    self subsets planes

/-- [rotatable_vrf::list::bitslice::enter]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.enter_loop.body
  (i : Std.Usize) (half : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (planes : Array (Array Std.U8 4#usize) 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    4#usize) 64#usize)) (Array (Array Std.U8 4#usize) 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some plane =>
    let i1 ← half >>> plane
    let i2 ← lift (i1 &&& 1#u64)
    let bit ← lift (UScalar.cast .U8 i2)
    let i3 ← i % list.bitslice.TABLE_WIRES
    let i4 ← bit <<< i3
    let i5 ← i / list.bitslice.TABLE_WIRES
    let a ← Array.index_usize planes plane
    let i6 ← Array.index_usize a i5
    let i7 ← lift (i6 ||| i4)
    let (a1, index_mut_back) ← Array.index_mut_usize planes plane
    let a2 ← Array.update a1 i5 i7
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [rotatable_vrf::list::bitslice::enter]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.enter_loop
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array (Array Std.U8 4#usize) 64#usize) (i : Std.Usize)
  (half : Std.U64) :
  Result (Array (Array Std.U8 4#usize) 64#usize)
  := do
  loop
    (fun (iter1, planes1) => list.bitslice.enter_loop.body i half iter1
      planes1)
    (iter, planes)

/-- [rotatable_vrf::list::bitslice::enter]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.bitslice.enter
  (planes : Array (Array Std.U8 4#usize) 64#usize) (i : Std.Usize)
  (half : Std.U64) :
  Result (Array (Array Std.U8 4#usize) 64#usize)
  := do
  list.bitslice.enter_loop { start := 0#usize, «end» := 64#usize } planes i
    half

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Combination}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Combination.new_loop.body
  (weights : Slice arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (subsets : alloc.vec.Vec (Array (Array (Array Std.U8 4#usize) 64#usize)
  2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array (Array Std.U8 4#usize) 64#usize) 2#usize))) (alloc.vec.Vec (Array
    (Array (Array Std.U8 4#usize) 64#usize) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done subsets)
  | some i =>
    let g ← Slice.index_usize weights i
    let bits1 ← arch.poly.Gf128.bits g
    let i1 ← i / list.bitslice.BATCH_WIRES
    let (planes, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array (Array Std.U8 4#usize) 64#usize) 2#usize)) subsets i1
    let (a, index_mut_back1) ← Array.index_mut_usize planes 0#usize
    let i2 ← i % list.bitslice.BATCH_WIRES
    let i3 ← lift (UScalar.cast .U64 bits1)
    let a1 ← list.bitslice.enter a i2 i3
    let planes1 := index_mut_back1 a1
    let (a2, index_mut_back2) ← Array.index_mut_usize planes1 1#usize
    let i4 ← i % list.bitslice.BATCH_WIRES
    let i5 ← bits1 >>> 64#i32
    let i6 ← lift (UScalar.cast .U64 i5)
    let a3 ← list.bitslice.enter a2 i4 i6
    let a4 := index_mut_back2 a3
    let v := index_mut_back a4
    ok (cont (iter1, v))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Combination}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Combination.new_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice arch.poly.Gf128)
  (subsets : alloc.vec.Vec (Array (Array (Array Std.U8 4#usize) 64#usize)
  2#usize)) :
  Result (alloc.vec.Vec (Array (Array (Array Std.U8 4#usize) 64#usize)
    2#usize))
  := do
  loop
    (fun (iter1, subsets1) => list.bitslice.Combination.new_loop.body weights
      iter1 subsets1)
    (iter, subsets)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Combination}::new]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.Combination.new
  (weights : Slice arch.poly.Gf128) : Result list.bitslice.Combination := do
  let i := Slice.len weights
  let batches ← core.num.Usize.div_ceil i list.bitslice.BATCH_WIRES
  let a := Array.repeat 4#usize 0#u8
  let a1 := Array.repeat 64#usize a
  let a2 := Array.repeat 2#usize a1
  let subsets ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize (core.clone.CloneArray
      64#usize (core.clone.CloneArray 4#usize core.clone.CloneU8))) a2 batches
  let i1 := Slice.len weights
  let subsets1 ←
    list.bitslice.Combination.new_loop { start := 0#usize, «end» := i1 }
      weights subsets
  ok { subsets := subsets1 }

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Combination}::accumulate]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.bitslice.Combination.accumulate_loop.body
  (v : alloc.vec.Vec (Array (Array (Array Std.U8 4#usize) 64#usize) 2#usize))
  (wires : Slice arch.block.Block) (iter : core.ops.range.Range Std.Usize)
  (tables : list.bitslice.Tables) (sum : list.bitslice.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables
    × list.bitslice.Planes) (list.bitslice.Tables × list.bitslice.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tables, sum))
  | some batch =>
    let i ← list.bitslice.BATCH_WIRES * batch
    let tables1 ← list.bitslice.Tables.fill tables wires i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        (Array Std.U8 4#usize) 64#usize) 2#usize)) v batch
    let a1 ← Array.index_usize a 0#usize
    let a2 ← list.bitslice.Tables.add_to tables1 a1 sum.low
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        (Array Std.U8 4#usize) 64#usize) 2#usize)) v batch
    let a4 ← Array.index_usize a3 1#usize
    let a5 ← list.bitslice.Tables.add_to tables1 a4 sum.high
    ok (cont (iter1, tables1, { low := a2, high := a5 }))

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Combination}::accumulate]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.bitslice.Combination.accumulate_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (Array (Array Std.U8 4#usize) 64#usize) 2#usize))
  (tables : list.bitslice.Tables) (wires : Slice arch.block.Block)
  (sum : list.bitslice.Planes) :
  Result (list.bitslice.Tables × list.bitslice.Planes)
  := do
  loop
    (fun (iter1, tables1, sum1) =>
      list.bitslice.Combination.accumulate_loop.body v wires iter1 tables1
      sum1)
    (iter, tables, sum)

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Combination}::accumulate]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.Combination.accumulate
  (self : list.bitslice.Combination) (tables : list.bitslice.Tables)
  (wires : Slice arch.block.Block) (sum : list.bitslice.Planes) :
  Result (list.bitslice.Tables × list.bitslice.Planes)
  := do
  let i := alloc.vec.Vec.len self.subsets
  list.bitslice.Combination.accumulate_loop { start := 0#usize, «end» := i }
    self.subsets tables wires sum

/-- [rotatable_vrf::list::bitslice::{rotatable_vrf::list::bitslice::Combination}::evaluate]:
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
def _root_.rotatable_vrf.list.bitslice.Combination.evaluate
  (self : list.bitslice.Combination) (tables : list.bitslice.Tables)
  (wires : Slice arch.block.Block) :
  Result ((Array arch.poly.Gf128 512#usize) × list.bitslice.Tables)
  := do
  let sum ← list.bitslice.Planes.zero
  let (tables1, sum1) ←
    list.bitslice.Combination.accumulate self tables wires sum
  let a ← list.bitslice.Planes.into_elements sum1
  ok (a, tables1)

end rotatable_vrf
