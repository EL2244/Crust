-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.FieldGf128
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::multilinear::variables]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.multilinear.variables_loop.body
  (len : Std.Usize) (count : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← 1#usize <<< count
  if i < len
  then let count1 ← count + 1#usize
       ok (cont count1)
  else ok (done count)

/-- [rotatable_vrf::list::multilinear::variables]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.multilinear.variables_loop
  (len : Std.Usize) (count : Std.Usize) : Result Std.Usize := do
  loop
    (fun count1 => list.multilinear.variables_loop.body len count1)
    count

/-- [rotatable_vrf::list::multilinear::variables]:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.multilinear.variables (len : Std.Usize) : Result Std.Usize := do
  list.multilinear.variables_loop len 0#usize

/-- [rotatable_vrf::list::multilinear::eq_table]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.multilinear.eq_table_loop0_loop0.body
  (point : Slice arch.poly.Gf128) («variable» : Std.Usize) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table i
    let g1 ← Slice.index_usize point «variable»
    let at_one ← arch.poly.Gf128.mul g g1
    let i1 ← half + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table i1
    let table1 := index_mut_back at_one
    let g2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table1 i
    let g3 ← arch.poly.Gf128.add g2 at_one
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table1 i
    let table2 := index_mut_back1 g3
    ok (cont (iter1, table2))

/-- [rotatable_vrf::list::multilinear::eq_table]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.multilinear.eq_table_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (point : Slice arch.poly.Gf128)
  (table : alloc.vec.Vec arch.poly.Gf128) («variable» : Std.Usize)
  (half : Std.Usize) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, table1) => list.multilinear.eq_table_loop0_loop0.body point
      «variable» half iter1 table1)
    (iter, table)

/-- [rotatable_vrf::list::multilinear::eq_table]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.multilinear.eq_table_loop0.body
  (point : Slice arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some «variable» =>
    let half ← 1#usize <<< «variable»
    let table1 ←
      list.multilinear.eq_table_loop0_loop0 { start := 0#usize, «end» := half }
        point table «variable» half
    ok (cont (iter1, table1))

/-- [rotatable_vrf::list::multilinear::eq_table]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.multilinear.eq_table_loop0
  (iter : core.ops.range.Range Std.Usize) (point : Slice arch.poly.Gf128)
  (table : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, table1) => list.multilinear.eq_table_loop0.body point iter1
      table1)
    (iter, table)

/-- [rotatable_vrf::list::multilinear::eq_table]:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
def _root_.rotatable_vrf.list.multilinear.eq_table
  (point : Slice arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let g ← field.gf128.Gf128.one
  let i := Slice.len point
  let i1 ← 1#usize <<< i
  let table ← alloc.vec.from_elem arch.poly.Gf128.Insts.CoreCloneClone g i1
  let i2 := Slice.len point
  list.multilinear.eq_table_loop0 { start := 0#usize, «end» := i2 } point table

/-- [rotatable_vrf::list::multilinear::fold]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.multilinear.fold_loop.body
  (t : arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some i =>
    let i1 ← 2#usize * i
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table i3
    let slope ← arch.poly.Gf128.add g g1
    let i4 ← 2#usize * i
    let g2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table i4
    let g3 ← arch.poly.Gf128.mul t slope
    let g4 ← arch.poly.Gf128.add g2 g3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) table i
    let table1 := index_mut_back g4
    ok (cont (iter1, table1))

/-- [rotatable_vrf::list::multilinear::fold]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.multilinear.fold_loop
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec arch.poly.Gf128) (t : arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, table1) => list.multilinear.fold_loop.body t iter1 table1)
    (iter, table)

/-- [rotatable_vrf::list::multilinear::fold]:
    Source: 'designs/d-sys-transparency/rust/src/list/multilinear.rs' -/
def _root_.rotatable_vrf.list.multilinear.fold
  (table : alloc.vec.Vec arch.poly.Gf128) (t : arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let i := alloc.vec.Vec.len table
  let half ← i / 2#usize
  let table1 ←
    list.multilinear.fold_loop { start := 0#usize, «end» := half } table t
  alloc.vec.Vec.truncate Global table1 half

end rotatable_vrf
