-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchBlock
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.ListBitslice
import VrfRust.Rotatable.Funs.ListMultilinear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::block]:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
def _root_.rotatable_vrf.list.rows.Rows.block
  (self : list.rows.Rows) (block : Std.Usize) :
  Result (Slice arch.block.Block)
  := do
  let i ← block * self.width
  let i1 ← block + 1#usize
  let i2 ← i1 * self.width
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    arch.block.Block) self.columns { start := i, «end» := i2 }

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::blocks]:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
def _root_.rotatable_vrf.list.rows.Rows.blocks (self : list.rows.Rows) : Result Std.Usize := do
  let i ← self.log_len - list.bitslice.BLOCK_VARIABLES
  1#usize <<< i

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::log_len]:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
def _root_.rotatable_vrf.list.rows.Rows.impl.log_len
  (self : list.rows.Rows) : Result Std.Usize := do
  ok self.log_len

/-- [rotatable_vrf::list::rows::CHUNK_VARIABLES]
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.list.rows.CHUNK_VARIABLES : Std.Usize := 6#usize

/-- [rotatable_vrf::list::rows::CHUNK_BLOCKS]
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.rows.CHUNK_BLOCKS : Std.Usize := 64#usize

/-- [rotatable_vrf::list::rows::MIN_LOG_ROWS]
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.rows.MIN_LOG_ROWS : Std.Usize := 15#usize

/-- [rotatable_vrf::list::rows::gather]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.rows.gather_loop0_loop0.body
  {WORDS : Std.Usize} (word : Std.Usize) (rows : Slice (Array Std.U64 WORDS))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some square =>
    let i1 ← 64#usize * square
    let i2 ← i1 + i
    let a ← Slice.index_usize rows i2
    let i3 ← Array.index_usize a word
    let a1 ← Array.update words square i3
    ok (cont (iter1, a1))

/-- [rotatable_vrf::list::rows::gather]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.rows.gather_loop0_loop0
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (word : Std.Usize) (rows : Slice (Array Std.U64 WORDS)) (i : Std.Usize)
  (words : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, words1) => list.rows.gather_loop0_loop0.body word rows i iter1
      words1)
    (iter, words)

/-- [rotatable_vrf::list::rows::gather]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.rows.gather_loop0.body
  {WORDS : Std.Usize} (word : Std.Usize) (rows : Slice (Array Std.U64 WORDS))
  (iter : core.ops.range.Range Std.Usize)
  (squares : Array arch.block.Block 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.block.Block 64#usize)) (Array arch.block.Block 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares)
  | some i =>
    let words := Array.repeat 8#usize 0#u64
    let words1 ←
      list.rows.gather_loop0_loop0 { start := 0#usize, «end» := 8#usize } word
        rows i words
    let b ← arch.block.Block.new words1
    let a ← Array.update squares i b
    ok (cont (iter1, a))

/-- [rotatable_vrf::list::rows::gather]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.rows.gather_loop0
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (word : Std.Usize) (rows : Slice (Array Std.U64 WORDS))
  (squares : Array arch.block.Block 64#usize) :
  Result (Array arch.block.Block 64#usize)
  := do
  loop
    (fun (iter1, squares1) => list.rows.gather_loop0.body word rows iter1
      squares1)
    (iter, squares)

/-- [rotatable_vrf::list::rows::gather]:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
def _root_.rotatable_vrf.list.rows.gather
  {WORDS : Std.Usize} (rows : Slice (Array Std.U64 WORDS)) (start : Std.Usize)
  (word : Std.Usize) :
  Result (Array arch.block.Block 64#usize)
  := do
  let i ← start + list.bitslice.BLOCK_ROWS
  let rows1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      (Array Std.U64 WORDS)) rows { start, «end» := i }
  let b ← arch.block.Block.splat 0#u64
  let squares := Array.repeat 64#usize b
  list.rows.gather_loop0 { start := 0#usize, «end» := 64#usize } word rows1
    squares

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::new]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.rows.Rows.new_loop0_loop0.body
  {WORDS : Std.Usize} (rows : Slice (Array Std.U64 WORDS)) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.block.Block)) (alloc.vec.Vec arch.block.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some word =>
    let i ← list.bitslice.BLOCK_ROWS * block
    let squares ← list.rows.gather rows i word
    let squares1 ← list.bitslice.transpose_squares squares
    let s ← lift (Array.to_slice squares1)
    let columns1 ←
      alloc.vec.Vec.extend_from_slice arch.block.Block.Insts.CoreCloneClone
        columns s
    ok (cont (iter1, columns1))

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::new]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.rows.Rows.new_loop0_loop0
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array Std.U64 WORDS))
  (columns : alloc.vec.Vec arch.block.Block) (block : Std.Usize) :
  Result (alloc.vec.Vec arch.block.Block)
  := do
  loop
    (fun (iter1, columns1) => list.rows.Rows.new_loop0_loop0.body rows block
      iter1 columns1)
    (iter, columns)

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.rows.Rows.new_loop0.body
  {WORDS : Std.Usize} (rows : Slice (Array Std.U64 WORDS))
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.block.Block)) (alloc.vec.Vec arch.block.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some block =>
    let columns1 ←
      list.rows.Rows.new_loop0_loop0 { start := 0#usize, «end» := WORDS } rows
        columns block
    ok (cont (iter1, columns1))

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.rows.Rows.new_loop0
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array Std.U64 WORDS))
  (columns : alloc.vec.Vec arch.block.Block) :
  Result (alloc.vec.Vec arch.block.Block)
  := do
  loop
    (fun (iter1, columns1) => list.rows.Rows.new_loop0.body rows iter1
      columns1)
    (iter, columns)

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::new]:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
def _root_.rotatable_vrf.list.rows.Rows.new
  {WORDS : Std.Usize} (log_len : Std.Usize)
  (rows : Slice (Array Std.U64 WORDS)) :
  Result list.rows.Rows
  := do
  let width ← 64#usize * WORDS
  let i ← log_len - list.bitslice.BLOCK_VARIABLES
  let blocks ← 1#usize <<< i
  let i1 ← width * blocks
  let columns := alloc.vec.Vec.with_capacity arch.block.Block i1
  let columns1 ←
    list.rows.Rows.new_loop0 { start := 0#usize, «end» := blocks } rows columns
  ok { columns := columns1, width, log_len }

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::evaluate]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.rows.Rows.evaluate_loop.body
  (self : list.rows.Rows) (eq_block : alloc.vec.Vec arch.poly.Gf128)
  (eq_row : alloc.vec.Vec arch.poly.Gf128)
  (eq_chunk : alloc.vec.Vec arch.poly.Gf128)
  (combination : list.bitslice.Combination)
  (iter : core.ops.range.Range Std.Usize) (tables : list.bitslice.Tables)
  (sum : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables
    × arch.poly.Gf128) arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some block =>
    let s ← list.rows.Rows.block self block
    let (values, tables1) ←
      list.bitslice.Combination.evaluate combination tables s
    let i ← block % list.rows.CHUNK_BLOCKS
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq_block i
    let i1 ← block / list.rows.CHUNK_BLOCKS
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq_chunk i1
    let eq ← arch.poly.Gf128.mul g g1
    let s1 ← lift (Array.to_slice values)
    let s2 := alloc.vec.Vec.deref eq_row
    let g2 ← field.gf128.dot s1 s2
    let g3 ← arch.poly.Gf128.mul g2 eq
    let sum1 ← arch.poly.Gf128.add sum g3
    ok (cont (iter1, tables1, sum1))

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::evaluate]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.rows.Rows.evaluate_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.rows.Rows)
  (eq_block : alloc.vec.Vec arch.poly.Gf128)
  (eq_row : alloc.vec.Vec arch.poly.Gf128)
  (eq_chunk : alloc.vec.Vec arch.poly.Gf128)
  (combination : list.bitslice.Combination) (tables : list.bitslice.Tables)
  (sum : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, tables1, sum1) => list.rows.Rows.evaluate_loop.body self
      eq_block eq_row eq_chunk combination iter1 tables1 sum1)
    (iter, tables, sum)

/-- [rotatable_vrf::list::rows::{rotatable_vrf::list::rows::Rows}::evaluate]:
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
def _root_.rotatable_vrf.list.rows.Rows.evaluate
  (self : list.rows.Rows) (weights : Slice arch.poly.Gf128)
  (point : Slice arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.poly.Gf128) point { «end» := list.rows.CHUNK_VARIABLES }
  let eq_block ← list.multilinear.eq_table s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      arch.poly.Gf128) point
      { start := list.rows.CHUNK_VARIABLES, «end» := list.rows.MIN_LOG_ROWS }
  let eq_row ← list.multilinear.eq_table s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice arch.poly.Gf128) point
      { start := list.rows.MIN_LOG_ROWS }
  let eq_chunk ← list.multilinear.eq_table s2
  let combination ← list.bitslice.Combination.new weights
  let tables ← list.bitslice.Tables.new
  let sum ← field.gf128.Gf128.zero
  let i ← list.rows.Rows.blocks self
  list.rows.Rows.evaluate_loop { start := 0#usize, «end» := i } self eq_block
    eq_row eq_chunk combination tables sum

end rotatable_vrf
