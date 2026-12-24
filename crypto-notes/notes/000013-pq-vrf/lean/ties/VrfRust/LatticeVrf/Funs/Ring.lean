-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.RingNtt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::expand::fan::{lattice_vrf::params::FanLayer}::copy_part]: loop body 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.FanLayer.copy_part_loop0_loop0.body
  (source : Array Std.I32 256#usize) («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (target : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done target)
  | some k =>
    let i ← «from» + k
    let i1 ← Array.index_usize source i
    let i2 ← «to» + k
    let a ← Array.update target i2 i1
    ok (cont (iter1, a))

/-- [lattice_vrf::expand::fan::{lattice_vrf::params::FanLayer}::copy_part]: loop 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.FanLayer.copy_part_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (source : Array Std.I32 256#usize)
  (target : Array Std.I32 256#usize) («from» : Std.Usize) («to» : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, target1) => expand.fan.FanLayer.copy_part_loop0_loop0.body
      source «from» «to» iter1 target1)
    (iter, target)

/-- [lattice_vrf::expand::fan::{lattice_vrf::params::FanLayer}::copy_part]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.FanLayer.copy_part_loop0.body
  (i : Std.Usize) (source : Array Std.I32 256#usize) («from» : Std.Usize)
  («to» : Std.Usize) (period : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (target : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done target)
  | some run =>
    let i1 ← run * period
    let i2 ← «from» * i
    let from1 ← i1 + i2
    let i3 ← run * period
    let i4 ← «to» * i
    let to1 ← i3 + i4
    let target1 ←
      expand.fan.FanLayer.copy_part_loop0_loop0
        { start := 0#usize, «end» := i } source target from1 to1
    ok (cont (iter1, target1))

/-- [lattice_vrf::expand::fan::{lattice_vrf::params::FanLayer}::copy_part]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.FanLayer.copy_part_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (source : Array Std.I32 256#usize) («from» : Std.Usize)
  (target : Array Std.I32 256#usize) («to» : Std.Usize) (period : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, target1) => expand.fan.FanLayer.copy_part_loop0.body i source
      «from» «to» period iter1 target1)
    (iter, target)

/-- [lattice_vrf::expand::fan::{lattice_vrf::params::FanLayer}::copy_part]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.FanLayer.copy_part
  (self : params.FanLayer) (source : Array Std.I32 256#usize)
  («from» : Std.Usize) (target : Array Std.I32 256#usize) («to» : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  let period ← self.radix * self.stride
  let i ← ring.DEGREE / period
  expand.fan.FanLayer.copy_part_loop0 { start := 0#usize, «end» := i }
    self.stride source «from» target «to» period

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::sum_of_products]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.Matrix.sum_of_products_loop.body
  (v : alloc.vec.Vec ring.ntt.Spectra) (other : ring.Matrix)
  (v1 : ring.ntt.Spectra) (w : ring.ntt.Spectra)
  (iter : core.ops.range.Range Std.Usize)
  (result : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done result)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.ntt.Spectra) v i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.ntt.Spectra) other.rows i
    let a ← ring.ntt.sum_of_inner_products s v1 s1 w
    let result1 ← alloc.vec.Vec.push result a
    ok (cont (iter1, result1))

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::sum_of_products]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.Matrix.sum_of_products_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec ring.ntt.Spectra)
  (other : ring.Matrix) (v1 : ring.ntt.Spectra) (w : ring.ntt.Spectra)
  (result : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, result1) => ring.Matrix.sum_of_products_loop.body v other v1 w
      iter1 result1)
    (iter, result)

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::sum_of_products]:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
def _root_.lattice_vrf.ring.Matrix.sum_of_products
  (self : ring.Matrix) (v : Slice (Array Std.I32 256#usize))
  (other : ring.Matrix) (w : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let v1 ← ring.ntt.Spectra.of_vector v
  let w1 ← ring.ntt.Spectra.of_vector w
  let i := alloc.vec.Vec.len self.rows
  let result := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) i
  let i1 := alloc.vec.Vec.len self.rows
  ring.Matrix.sum_of_products_loop { start := 0#usize, «end» := i1 } 
    self.rows other v1 w1 result

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::new]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.Matrix.new_loop.body
  (entries : Slice (Array Std.I64 256#usize)) (columns : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec ring.ntt.Spectra) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.ntt.Spectra)) (alloc.vec.Vec ring.ntt.Spectra))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let i1 ← i * columns
    let i2 ← i + 1#usize
    let i3 ← i2 * columns
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 256#usize)) entries { start := i1, «end» := i3 }
    let s1 ← ring.ntt.Spectra.of_row s
    let rows1 ← alloc.vec.Vec.push rows s1
    ok (cont (iter1, rows1))

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::new]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.Matrix.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice (Array Std.I64 256#usize)) (columns : Std.Usize)
  (rows : alloc.vec.Vec ring.ntt.Spectra) :
  Result (alloc.vec.Vec ring.ntt.Spectra)
  := do
  loop
    (fun (iter1, rows1) => ring.Matrix.new_loop.body entries columns iter1
      rows1)
    (iter, rows)

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::new]:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
def _root_.lattice_vrf.ring.Matrix.new
  (entries : Slice (Array Std.I64 256#usize)) (columns : Std.Usize) :
  Result ring.Matrix
  := do
  let i := Slice.len entries
  let i1 ← i / columns
  let rows ←
    ring.Matrix.new_loop { start := 0#usize, «end» := i1 } entries columns
      (alloc.vec.Vec.new ring.ntt.Spectra)
  ok { rows }

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::product]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.Matrix.product_loop.body
  (v : alloc.vec.Vec ring.ntt.Spectra) (v1 : ring.ntt.Spectra)
  (iter : core.ops.range.Range Std.Usize)
  (result : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done result)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.ntt.Spectra) v i
    let a ← ring.ntt.inner_product s v1
    let result1 ← alloc.vec.Vec.push result a
    ok (cont (iter1, result1))

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::product]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.Matrix.product_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec ring.ntt.Spectra)
  (v1 : ring.ntt.Spectra) (result : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, result1) => ring.Matrix.product_loop.body v v1 iter1 result1)
    (iter, result)

/-- [lattice_vrf::ring::{lattice_vrf::ring::Matrix}::product]:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
def _root_.lattice_vrf.ring.Matrix.product
  (self : ring.Matrix) (v : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let v1 ← ring.ntt.Spectra.of_vector v
  let i := alloc.vec.Vec.len self.rows
  let result := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) i
  let i1 := alloc.vec.Vec.len self.rows
  ring.Matrix.product_loop { start := 0#usize, «end» := i1 } self.rows v1
    result

/-- [lattice_vrf::ring::multiply_by_x]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.multiply_by_x_loop.body
  (old : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (f : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some n =>
    let i ← n - 1#usize
    let i1 ← Array.index_usize old i
    let a ← Array.update f n i1
    ok (cont (iter1, a))

/-- [lattice_vrf::ring::multiply_by_x]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.multiply_by_x_loop
  (iter : core.ops.range.Range Std.Usize) (f : Array Std.I32 256#usize)
  (old : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, f1) => ring.multiply_by_x_loop.body old iter1 f1)
    (iter, f)

/-- [lattice_vrf::ring::multiply_by_x]:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
def _root_.lattice_vrf.ring.multiply_by_x
  (f : Array Std.I32 256#usize) : Result (Array Std.I32 256#usize) := do
  let i ← ring.DEGREE - 1#usize
  let i1 ← Array.index_usize f i
  let i2 ← -. i1
  let a ← Array.update f 0#usize i2
  ring.multiply_by_x_loop { start := 1#usize, «end» := ring.DEGREE } a f

end lattice_vrf
