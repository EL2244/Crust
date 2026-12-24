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

/-- [lattice_vrf::pack::unpack]: loop body 0:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.pack.unpack_loop.body
  (bytes : Slice Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (buffer : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done buffer)
  | some i =>
    let i1 ← Slice.index_usize bytes i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i - first
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let buffer1 ← lift (buffer ||| i5)
    ok (cont (iter1, buffer1))

/-- [lattice_vrf::pack::unpack]: loop 0:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
@[rust_loop]
def _root_.lattice_vrf.pack.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (first : Std.Usize) (buffer : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, buffer1) => pack.unpack_loop.body bytes first iter1 buffer1)
    (iter, buffer)

/-- [lattice_vrf::pack::unpack]:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
def _root_.lattice_vrf.pack.unpack
  (bytes : Slice Std.U8) (start : Std.Usize) (width : Std.Usize) :
  Result Std.I64
  := do
  let first ← start / 8#usize
  let i ← start + width
  let i1 ← i - 1#usize
  let last ← i1 / 8#usize
  let i2 := Slice.len bytes
  let i3 ← i2 - first
  if i3 >= 8#usize
  then
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i4 ← first + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := first, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let buffer ← lift (core.num.U64.from_le_bytes word1)
    let i5 ← start % 8#usize
    let i6 ← buffer >>> i5
    let i7 ← 1#u64 <<< width
    let i8 ← i7 - 1#u64
    let i9 ← lift (i6 &&& i8)
    ok (UScalar.hcast .I64 i9)
  else
    let i4 ← last + 1#usize
    let buffer ←
      pack.unpack_loop { start := first, «end» := i4 } bytes first 0#u64
    let i5 ← start % 8#usize
    let i6 ← buffer >>> i5
    let i7 ← 1#u64 <<< width
    let i8 ← i7 - 1#u64
    let i9 ← lift (i6 &&& i8)
    ok (UScalar.hcast .I64 i9)

/-- [lattice_vrf::pack::pack]: loop body 1:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.pack.pack_loop0_loop0.body
  (bytes : alloc.vec.Vec Std.U8) (buffer : Std.U64) (held : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize))
  := do
  if held >= 8#usize
  then
    let i ← lift (UScalar.cast .U8 buffer)
    let bytes1 ← alloc.vec.Vec.push bytes i
    let buffer1 ← buffer >>> 8#i32
    let held1 ← held - 8#usize
    ok (cont (bytes1, buffer1, held1))
  else ok (done (bytes, buffer, held))

/-- [lattice_vrf::pack::pack]: loop 1:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
@[rust_loop]
def _root_.lattice_vrf.pack.pack_loop0_loop0
  (bytes : alloc.vec.Vec Std.U8) (buffer : Std.U64) (held : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
  := do
  loop
    (fun (bytes1, buffer1, held1) => pack.pack_loop0_loop0.body bytes1 buffer1
      held1)
    (bytes, buffer, held)

/-- [lattice_vrf::pack::pack]: loop body 0:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.pack.pack_loop0.body
  (numbers : Slice Std.I64) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (buffer : Std.U64) (held : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let i3 ← i2 <<< held
    let buffer1 ← lift (buffer ||| i3)
    let held1 ← held + width
    let (bytes1, buffer2, held2) ← pack.pack_loop0_loop0 bytes buffer1 held1
    ok (cont (iter1, bytes1, buffer2, held2))

/-- [lattice_vrf::pack::pack]: loop 0:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
@[rust_loop]
def _root_.lattice_vrf.pack.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (numbers : Slice Std.I64) (width : Std.Usize) (buffer : Std.U64)
  (held : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1, buffer1, held1) => pack.pack_loop0.body numbers width
      iter1 bytes1 buffer1 held1)
    (iter, bytes, buffer, held)

/-- [lattice_vrf::pack::pack]:
    Source: 'designs/d-lattice/rust/src/pack.rs' -/
def _root_.lattice_vrf.pack.pack
  (bytes : alloc.vec.Vec Std.U8) (numbers : Slice Std.I64) (width : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len numbers
  pack.pack_loop0 { start := 0#usize, «end» := i } bytes numbers width 0#u64
    0#usize

end lattice_vrf
