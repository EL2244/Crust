-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchBlock
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.ListCircuit
import VrfRust.Rotatable.Funs.ListRows
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::trace::run]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.run
  (instruction : list.trace.Instruction)
  (registers : Slice (Array arch.block.Block 4#usize)) (rows : list.rows.Rows)
  (first : Std.Usize) (masks : Slice Std.U64) :
  Result (Array arch.block.Block 4#usize)
  := do
  let left ← lift (UScalar.cast .Usize instruction.left)
  let right ← lift (UScalar.cast .Usize instruction.right)
  if instruction.kind = list.circuit.XOR
  then
    let a ← Slice.index_usize registers left
    let b ← Slice.index_usize registers right
    let b1 ← Array.index_usize a 0#usize
    let b2 ← Array.index_usize b 0#usize
    let b3 ← arch.block.Block.xor b1 b2
    let b4 ← Array.index_usize a 1#usize
    let b5 ← Array.index_usize b 1#usize
    let b6 ← arch.block.Block.xor b4 b5
    let b7 ← Array.index_usize a 2#usize
    let b8 ← Array.index_usize b 2#usize
    let b9 ← arch.block.Block.xor b7 b8
    let b10 ← Array.index_usize a 3#usize
    let b11 ← Array.index_usize b 3#usize
    let b12 ← arch.block.Block.xor b10 b11
    ok (Array.make 4#usize [ b3, b6, b9, b12 ])
  else
    if instruction.kind = list.circuit.AND
    then
      let a ← Slice.index_usize registers left
      let b ← Slice.index_usize registers right
      let b1 ← Array.index_usize a 0#usize
      let b2 ← Array.index_usize b 0#usize
      let b3 ← arch.block.Block.and b1 b2
      let b4 ← Array.index_usize a 1#usize
      let b5 ← Array.index_usize b 1#usize
      let b6 ← arch.block.Block.and b4 b5
      let b7 ← Array.index_usize a 2#usize
      let b8 ← Array.index_usize b 2#usize
      let b9 ← arch.block.Block.and b7 b8
      let b10 ← Array.index_usize a 3#usize
      let b11 ← Array.index_usize b 3#usize
      let b12 ← arch.block.Block.and b10 b11
      ok (Array.make 4#usize [ b3, b6, b9, b12 ])
    else
      if instruction.kind = list.circuit.ROW
      then
        let s ← list.rows.Rows.block rows first
        let b ← Slice.index_usize s left
        let i ← first + 1#usize
        let s1 ← list.rows.Rows.block rows i
        let b1 ← Slice.index_usize s1 left
        let i1 ← first + 2#usize
        let s2 ← list.rows.Rows.block rows i1
        let b2 ← Slice.index_usize s2 left
        let i2 ← first + 3#usize
        let s3 ← list.rows.Rows.block rows i2
        let b3 ← Slice.index_usize s3 left
        ok (Array.make 4#usize [ b, b1, b2, b3 ])
      else
        let i ← Slice.index_usize masks left
        let b ← arch.block.Block.splat i
        ok (Array.repeat 4#usize b)

/-- [rotatable_vrf::list::trace::STRIDE]
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.trace.STRIDE : Std.Usize := 4#usize

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::evaluate]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.Trace.evaluate_loop0.body
  (key : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some i =>
    let b ← bits.Bit.of key i
    let i1 ← bits.Bit.mask b
    let masks1 ← alloc.vec.Vec.push masks i1
    ok (cont (iter1, masks1))

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::evaluate]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.Trace.evaluate_loop0
  (iter : core.ops.range.Range Std.Usize) (key : Slice Std.U64)
  (masks : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, masks1) => list.trace.Trace.evaluate_loop0.body key iter1
      masks1)
    (iter, masks)

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::evaluate]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.Trace.evaluate_loop1_loop0.body
  (v : alloc.vec.Vec list.trace.Instruction) (rows : list.rows.Rows)
  (masks : alloc.vec.Vec Std.U64) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array arch.block.Block 4#usize))
  (registers : alloc.vec.Vec (Array arch.block.Block 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    arch.block.Block 4#usize)) × (alloc.vec.Vec (Array arch.block.Block
    4#usize))) ((alloc.vec.Vec (Array arch.block.Block 4#usize)) ×
    (alloc.vec.Vec (Array arch.block.Block 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, registers))
  | some i =>
    let instruction ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.trace.Instruction) v i
    let s := alloc.vec.Vec.deref registers
    let i1 ← list.trace.STRIDE * stride
    let s1 := alloc.vec.Vec.deref masks
    let value ← list.trace.run instruction s rows i1 s1
    let i2 ← lift (UScalar.cast .Usize instruction.target)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        arch.block.Block 4#usize)) registers i2
    if instruction.keep
    then
      let v2 ← alloc.vec.Vec.push v1 value
      let registers1 := index_mut_back value
      ok (cont (iter1, v2, registers1))
    else
      let registers1 := index_mut_back value
      ok (cont (iter1, v1, registers1))

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::evaluate]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.Trace.evaluate_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec list.trace.Instruction)
  (v1 : alloc.vec.Vec (Array arch.block.Block 4#usize)) (rows : list.rows.Rows)
  (masks : alloc.vec.Vec Std.U64)
  (registers : alloc.vec.Vec (Array arch.block.Block 4#usize))
  (stride : Std.Usize) :
  Result ((alloc.vec.Vec (Array arch.block.Block 4#usize)) × (alloc.vec.Vec
    (Array arch.block.Block 4#usize)))
  := do
  loop
    (fun (iter1, v2, registers1) => list.trace.Trace.evaluate_loop1_loop0.body
      v rows masks stride iter1 v2 registers1)
    (iter, v1, registers)

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::evaluate]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.Trace.evaluate_loop1.body
  (v : alloc.vec.Vec list.trace.Instruction) (rows : list.rows.Rows)
  (masks : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array arch.block.Block 4#usize))
  (registers : alloc.vec.Vec (Array arch.block.Block 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    arch.block.Block 4#usize)) × (alloc.vec.Vec (Array arch.block.Block
    4#usize))) (alloc.vec.Vec (Array arch.block.Block 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some stride =>
    let i := alloc.vec.Vec.len v
    let (v2, registers1) ←
      list.trace.Trace.evaluate_loop1_loop0 { start := 0#usize, «end» := i } v
        v1 rows masks registers stride
    ok (cont (iter1, v2, registers1))

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::evaluate]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.Trace.evaluate_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec list.trace.Instruction)
  (v1 : alloc.vec.Vec (Array arch.block.Block 4#usize)) (rows : list.rows.Rows)
  (masks : alloc.vec.Vec Std.U64)
  (registers : alloc.vec.Vec (Array arch.block.Block 4#usize)) :
  Result (alloc.vec.Vec (Array arch.block.Block 4#usize))
  := do
  loop
    (fun (iter1, v2, registers1) => list.trace.Trace.evaluate_loop1.body v rows
      masks iter1 v2 registers1)
    (iter, v1, registers)

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::evaluate]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.Trace.evaluate
  (self : list.trace.Trace) (rows : list.rows.Rows) (key : Slice Std.U64)
  (key_bits : Std.Usize) :
  Result list.trace.Trace
  := do
  let i ← key_bits + 1#usize
  let masks := alloc.vec.Vec.with_capacity Std.U64 i
  let masks1 ←
    list.trace.Trace.evaluate_loop0 { start := 0#usize, «end» := key_bits } key
      masks
  let masks2 ← alloc.vec.Vec.push masks1 core.num.U64.MAX
  let b ← arch.block.Block.splat 0#u64
  let a := Array.repeat 4#usize b
  let registers ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize
      arch.block.Block.Insts.CoreCloneClone) a self.registers
  let v ← alloc.vec.Vec.clear Global self.values
  let i1 ← list.rows.Rows.blocks rows
  let i2 ← i1 / list.trace.STRIDE
  let i3 ← i2 * self.width
  let v1 ← alloc.vec.Vec.reserve Global v i3
  let i4 ← list.rows.Rows.blocks rows
  let i5 ← i4 / list.trace.STRIDE
  let v2 ←
    list.trace.Trace.evaluate_loop1 { start := 0#usize, «end» := i5 }
      self.program v1 rows masks2 registers
  ok { self with values := v2 }

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::read]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.Trace.read_loop.body
  (block : Std.Usize) (columns : Slice Std.Usize)
  (values : Slice (Array arch.block.Block 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.block.Block)) (alloc.vec.Vec arch.block.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize columns i
    let i2 ← block % list.trace.STRIDE
    let a ← Slice.index_usize values i1
    let b ← Array.index_usize a i2
    let out1 ← alloc.vec.Vec.push out b
    ok (cont (iter1, out1))

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::read]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.Trace.read_loop
  (iter : core.ops.range.Range Std.Usize) (block : Std.Usize)
  (columns : Slice Std.Usize) (out : alloc.vec.Vec arch.block.Block)
  (values : Slice (Array arch.block.Block 4#usize)) :
  Result (alloc.vec.Vec arch.block.Block)
  := do
  loop
    (fun (iter1, out1) => list.trace.Trace.read_loop.body block columns values
      iter1 out1)
    (iter, out)

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::read]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.Trace.read
  (self : list.trace.Trace) (block : Std.Usize) (columns : Slice Std.Usize)
  (out : alloc.vec.Vec arch.block.Block) :
  Result (alloc.vec.Vec arch.block.Block)
  := do
  let i ← block / list.trace.STRIDE
  let start ← i * self.width
  let i1 ← start + self.width
  let values ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      arch.block.Block 4#usize)) self.values { start, «end» := i1 }
  let i2 := Slice.len columns
  list.trace.Trace.read_loop { start := 0#usize, «end» := i2 } block columns
    out values

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::column]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.Trace.column
  (self : list.trace.Trace) (wire : Std.U32) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize wire)
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.columns i

/-- [rotatable_vrf::list::trace::keep_operand]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.keep_operand
  (circuit : list.circuit.Circuit) (keep : Slice Bool) (wire : Std.Usize)
  (operand : Std.Usize) :
  Result (Slice Bool)
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      list.circuit.Node) circuit.nodes wire
  let source ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      list.circuit.Node) circuit.nodes operand
  if source.depth < node.depth
  then
    if source.kind = list.circuit.KEY
    then
      if node.kind = list.circuit.XOR
      then ok keep
      else Slice.update keep operand true
    else Slice.update keep operand true
  else ok keep

/-- [rotatable_vrf::list::trace::kept]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.kept_loop0.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (keep : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keep)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) keep
        i2
    let keep1 := index_mut_back true
    ok (cont (iter1, keep1))

/-- [rotatable_vrf::list::trace::kept]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.kept_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (keep : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, keep1) => list.trace.kept_loop0.body v iter1 keep1)
    (iter, keep)

/-- [rotatable_vrf::list::trace::kept]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.kept_loop1.body
  (v : alloc.vec.Vec list.circuit.Node) (v1 : alloc.vec.Vec list.circuit.Layer)
  (i : Std.Usize) (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (keep : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keep)
  | some wire =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v wire
    if node.kind >= list.circuit.XOR
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keep)
      let i2 ← lift (UScalar.cast .Usize node.left)
      let s1 ←
        list.trace.keep_operand
          {
            nodes := v,
            layers := v1,
            row_bits := i,
            key_bits := i1,
            outputs := v2
          } s wire i2
      let keep1 := deref_mut_back s1
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut keep1)
      let i3 ← lift (UScalar.cast .Usize node.right)
      let s3 ←
        list.trace.keep_operand
          {
            nodes := v,
            layers := v1,
            row_bits := i,
            key_bits := i1,
            outputs := v2
          } s2 wire i3
      let keep2 := deref_mut_back1 s3
      ok (cont (iter1, keep2))
    else ok (cont (iter1, keep))

/-- [rotatable_vrf::list::trace::kept]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.kept_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (v1 : alloc.vec.Vec list.circuit.Layer) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.U32) (keep : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, keep1) => list.trace.kept_loop1.body v v1 i i1 v2 iter1 keep1)
    (iter, keep)

/-- [rotatable_vrf::list::trace::kept]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.kept
  (circuit : list.circuit.Circuit) : Result (alloc.vec.Vec Bool) := do
  let i := alloc.vec.Vec.len circuit.nodes
  let keep ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := alloc.vec.Vec.len circuit.outputs
  let keep1 ←
    list.trace.kept_loop0 { start := 0#usize, «end» := i1 } circuit.outputs
      keep
  let i2 := alloc.vec.Vec.len circuit.nodes
  list.trace.kept_loop1 { start := 0#usize, «end» := i2 } circuit.nodes
    circuit.layers circuit.row_bits circuit.key_bits circuit.outputs keep1

/-- [rotatable_vrf::list::trace::last_uses]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.last_uses_loop.body
  (v : alloc.vec.Vec list.circuit.Node) (iter : core.ops.range.Range Std.Usize)
  (last_use : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last_use)
  | some wire =>
    let last_use1 ← alloc.vec.Vec.push last_use wire
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v wire
    if node.kind >= list.circuit.XOR
    then
      let i ← lift (UScalar.cast .Usize node.left)
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) last_use1 i
      let last_use2 := index_mut_back wire
      let i1 ← lift (UScalar.cast .Usize node.right)
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) last_use2 i1
      let last_use3 := index_mut_back1 wire
      ok (cont (iter1, last_use3))
    else ok (cont (iter1, last_use1))

/-- [rotatable_vrf::list::trace::last_uses]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.last_uses_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (last_use : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last_use1) => list.trace.last_uses_loop.body v iter1
      last_use1)
    (iter, last_use)

/-- [rotatable_vrf::list::trace::last_uses]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.last_uses
  (circuit : list.circuit.Circuit) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len circuit.nodes
  let last_use := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := alloc.vec.Vec.len circuit.nodes
  list.trace.last_uses_loop { start := 0#usize, «end» := i1 } circuit.nodes
    last_use

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.trace.Trace.new_loop.body
  (v : alloc.vec.Vec list.circuit.Node) (keep : alloc.vec.Vec Bool)
  (last_use : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (program : alloc.vec.Vec list.trace.Instruction)
  (free : alloc.vec.Vec Std.U32) (registers : Std.U32)
  (columns : alloc.vec.Vec Std.Usize) (width : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.trace.Instruction) × (alloc.vec.Vec Std.U32) × Std.U32 ×
    (alloc.vec.Vec Std.Usize) × Std.Usize) ((alloc.vec.Vec
    list.trace.Instruction) × Std.U32 × (alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, registers, columns, width))
  | some wire =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v wire
    let (free1, iter2, left, right) ←
      if node.kind >= list.circuit.XOR
      then
        do
        let i ← lift (UScalar.cast .Usize node.left)
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            list.trace.Instruction) program i
        let i2 ← lift (UScalar.cast .Usize node.right)
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            list.trace.Instruction) program i2
        let i4 ← lift (UScalar.cast .Usize node.left)
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            last_use i4
        let free2 ←
          if i5 = wire
          then alloc.vec.Vec.push free i1.target
          else ok free
        let i6 ← lift (UScalar.cast .Usize node.right)
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            last_use i6
        let v1 ←
          if i7 = wire
          then
            if node.right != node.left
            then alloc.vec.Vec.push free2 i3.target
            else ok free2
          else ok free2
        ok (v1, iter1, i1.target, i3.target)
      else ok (free, iter1, node.left, node.right)
    let (o1, free2) ← alloc.vec.Vec.pop Global free1
    let target ←
      match o1 with
      | none => ok registers
      | some register => ok register
    let registers1 ←
      if target = registers
      then registers + 1#u32
      else ok registers
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) keep
        wire
    let program1 ←
      alloc.vec.Vec.push program
        ({ kind := node.kind, left, right, target, keep := b } :
        list.trace.Instruction)
    let columns1 ← alloc.vec.Vec.push columns width
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) keep
        wire
    if b1
    then
      let width1 ← width + 1#usize
      ok (cont (iter2, program1, free2, registers1, columns1, width1))
    else ok (cont (iter2, program1, free2, registers1, columns1, width))

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.trace.Trace.new_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (keep : alloc.vec.Vec Bool) (last_use : alloc.vec.Vec Std.Usize)
  (program : alloc.vec.Vec list.trace.Instruction)
  (free : alloc.vec.Vec Std.U32) (registers : Std.U32)
  (columns : alloc.vec.Vec Std.Usize) (width : Std.Usize) :
  Result ((alloc.vec.Vec list.trace.Instruction) × Std.U32 × (alloc.vec.Vec
    Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, program1, free1, registers1, columns1, width1) =>
      list.trace.Trace.new_loop.body v keep last_use iter1 program1 free1
      registers1 columns1 width1)
    (iter, program, free, registers, columns, width)

/-- [rotatable_vrf::list::trace::{rotatable_vrf::list::trace::Trace}::new]:
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
def _root_.rotatable_vrf.list.trace.Trace.new
  (circuit : list.circuit.Circuit) : Result list.trace.Trace := do
  let keep ← list.trace.kept circuit
  let last_use ← list.trace.last_uses circuit
  let i := alloc.vec.Vec.len circuit.nodes
  let program := alloc.vec.Vec.with_capacity list.trace.Instruction i
  let i1 := alloc.vec.Vec.len circuit.nodes
  let (program1, registers, columns, width) ←
    list.trace.Trace.new_loop { start := 0#usize, «end» := i1 } circuit.nodes
      keep last_use program (alloc.vec.Vec.new Std.U32) 0#u32
      (alloc.vec.Vec.new Std.Usize) 0#usize
  let i2 ← lift (UScalar.cast .Usize registers)
  ok
    {
      program := program1,
      registers := i2,
      columns,
      width,
      values := (alloc.vec.Vec.new (Array arch.block.Block 4#usize))
    }

end rotatable_vrf
