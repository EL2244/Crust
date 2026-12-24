-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.RingField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::ring::ntt::HALF]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ring.ntt.HALF : Std.Usize := 128#usize

/-- [lattice_vrf::ring::ntt::inverse_stage]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.inverse_stage_loop.body
  («from» : Array ring.field.Fq 256#usize)
  (twiddles : Array ring.field.Constant 128#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize)) (Array ring.field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← 2#usize * i
    let u ← Array.index_usize «from» i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let v ← Array.index_usize «from» i3
    let f ← ring.field.Fq.Insts.CoreOpsArithAddFqFq.add u v
    let to1 ← Array.update «to» i f
    let f1 ← ring.field.Fq.Insts.CoreOpsArithSubFqFq.sub u v
    let c ← Array.index_usize twiddles i
    let f2 ← ring.field.Fq.Insts.CoreOpsArithMulConstantFq.mul f1 c
    let i4 ← i + ring.ntt.HALF
    let a ← Array.update to1 i4 f2
    ok (cont (iter1, a))

/-- [lattice_vrf::ring::ntt::inverse_stage]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.inverse_stage_loop
  (iter : core.ops.range.Range Std.Usize)
  («from» : Array ring.field.Fq 256#usize)
  («to» : Array ring.field.Fq 256#usize)
  (twiddles : Array ring.field.Constant 128#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, to1) => ring.ntt.inverse_stage_loop.body «from» twiddles iter1
      to1)
    (iter, «to»)

/-- [lattice_vrf::ring::ntt::inverse_stage]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.ntt.inverse_stage
  («from» : Array ring.field.Fq 256#usize)
  («to» : Array ring.field.Fq 256#usize)
  (twiddles : Array ring.field.Constant 128#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  ring.ntt.inverse_stage_loop { start := 0#usize, «end» := ring.ntt.HALF }
    «from» «to» twiddles

/-- [lattice_vrf::ring::ntt::power]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.power_loop.body
  (exponent : Std.I64) (result : Std.I128) (square : Std.I128) :
  Result (ControlFlow (Std.I64 × Std.I128 × Std.I128) Std.I128)
  := do
  if exponent > 0#i64
  then
    let i ← exponent % 2#i64
    let result1 ←
      if i = 1#i64
      then
        do
        let i1 ← result * square
        let i2 ← lift (IScalar.cast .I128 params.PRIME)
        i1 % i2
      else ok result
    let i1 ← square * square
    let i2 ← lift (IScalar.cast .I128 params.PRIME)
    let square1 ← i1 % i2
    let exponent1 ← exponent / 2#i64
    ok (cont (exponent1, result1, square1))
  else ok (done result)

/-- [lattice_vrf::ring::ntt::power]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.power_loop
  (exponent : Std.I64) (result : Std.I128) (square : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (exponent1, result1, square1) => ring.ntt.power_loop.body exponent1
      result1 square1)
    (exponent, result, square)

/-- [lattice_vrf::ring::ntt::power]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.power (base : Std.I64) (exponent : Std.I64) : Result Std.I64 := do
  let square ← lift (IScalar.cast .I128 base)
  let result ← ring.ntt.power_loop exponent 1#i128 square
  ok (IScalar.cast .I64 result)

/-- [lattice_vrf::ring::ntt::STAGES]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ring.ntt.STAGES : Std.Usize := 8#usize

/-- [lattice_vrf::ring::ntt::twiddles]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.twiddles_loop.body
  (root : Std.I64)
  (table : Array (Array ring.field.Constant 128#usize) 8#usize) (k : Std.Usize)
  :
  Result (ControlFlow ((Array (Array ring.field.Constant 128#usize) 8#usize) ×
    Std.Usize) (Array (Array ring.field.Constant 128#usize) 8#usize))
  := do
  let i ← ring.ntt.STAGES * ring.ntt.HALF
  if k < i
  then
    let stage ← k / ring.ntt.HALF
    let i1 ← k % ring.ntt.HALF
    let i2 ← 1#usize <<< stage
    let i3 ← 1#usize <<< stage
    let i4 ← i1 % i3
    let factor ← i2 + i4
    let i5 ← lift (UScalar.cast .U8 factor)
    let i6 ← core.num.U8.reverse_bits i5
    let i7 ← lift (UScalar.hcast .I64 i6)
    let i8 ← ring.ntt.power root i7
    let c ← ring.field.Constant.new i8
    let (a, index_mut_back) ← Array.index_mut_usize table stage
    let a1 ← Array.update a i1 c
    let k1 ← k + 1#usize
    let a2 := index_mut_back a1
    ok (cont (a2, k1))
  else ok (done table)

/-- [lattice_vrf::ring::ntt::twiddles]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.twiddles_loop
  (root : Std.I64)
  (table : Array (Array ring.field.Constant 128#usize) 8#usize) (k : Std.Usize)
  :
  Result (Array (Array ring.field.Constant 128#usize) 8#usize)
  := do
  loop
    (fun (table1, k1) => ring.ntt.twiddles_loop.body root table1 k1)
    (table, k)

/-- [lattice_vrf::ring::ntt::twiddles]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.twiddles
  (root : Std.I64) :
  Result (Array (Array ring.field.Constant 128#usize) 8#usize)
  := do
  let c ← ring.field.Constant.new 0#i64
  let a := Array.repeat 128#usize c
  let table := Array.repeat 8#usize a
  ring.ntt.twiddles_loop root table 0#usize

/-- [lattice_vrf::ring::ntt::INVERSE_ROOT]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.ntt.INVERSE_ROOT : Std.I64 := 58431343920990#i64

/-- [lattice_vrf::ring::ntt::INVERSE]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.ntt.INVERSE
  : Result (Array (Array ring.field.Constant 128#usize) 8#usize) :=
  ring.ntt.twiddles ring.ntt.INVERSE_ROOT

/-- [lattice_vrf::ring::ntt::inverse]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.inverse_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize)
  (scratch : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize) × (Array ring.field.Fq 256#usize)) (Array ring.field.Fq
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some pair =>
    let a ← ring.ntt.INVERSE
    let i ← ring.ntt.STAGES - 1#usize
    let i1 ← 2#usize * pair
    let i2 ← i - i1
    let a1 ← Array.index_usize a i2
    let scratch1 ← ring.ntt.inverse_stage values scratch a1
    let a2 ← ring.ntt.INVERSE
    let i3 ← ring.ntt.STAGES - 2#usize
    let i4 ← 2#usize * pair
    let i5 ← i3 - i4
    let a3 ← Array.index_usize a2 i5
    let values1 ← ring.ntt.inverse_stage scratch1 values a3
    ok (cont (iter1, values1, scratch1))

/-- [lattice_vrf::ring::ntt::inverse]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.inverse_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize)
  (scratch : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1, scratch1) => ring.ntt.inverse_loop.body iter1 values1
      scratch1)
    (iter, values, scratch)

/-- [lattice_vrf::ring::ntt::inverse]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.inverse
  (values : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  let scratch := Array.repeat 256#usize ring.field.Fq.ZERO
  let i ← ring.ntt.STAGES / 2#usize
  ring.ntt.inverse_loop { start := 0#usize, «end» := i } values scratch

/-- [lattice_vrf::ring::ntt::coefficients]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.coefficients_loop.body
  (values : Array ring.field.Fq 256#usize)
  (iter : core.ops.range.Range Std.Usize) (result : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done result)
  | some n =>
    let f ← Array.index_usize values n
    let i ← ring.field.Fq.canonical f
    let a ← Array.update result n i
    ok (cont (iter1, a))

/-- [lattice_vrf::ring::ntt::coefficients]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.coefficients_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) (result : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, result1) => ring.ntt.coefficients_loop.body values iter1
      result1)
    (iter, result)

/-- [lattice_vrf::ring::ntt::coefficients]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.coefficients
  (values : Array ring.field.Fq 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  let values1 ← ring.ntt.inverse values
  let result := Array.repeat 256#usize 0#i64
  ring.ntt.coefficients_loop { start := 0#usize, «end» := ring.DEGREE } values1
    result

/-- [lattice_vrf::ring::ntt::store]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.store_loop.body
  (group : Std.Usize) (sums : Array ring.field.Accumulator 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize)) (Array ring.field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some lane =>
    let a ← Array.index_usize sums lane
    let f ← ring.field.Accumulator.finish a
    let i ← group * ring.field.LANES
    let i1 ← i + lane
    let a1 ← Array.update values i1 f
    ok (cont (iter1, a1))

/-- [lattice_vrf::ring::ntt::store]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.store_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) (group : Std.Usize)
  (sums : Array ring.field.Accumulator 4#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1) => ring.ntt.store_loop.body group sums iter1 values1)
    (iter, values)

/-- [lattice_vrf::ring::ntt::store]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.ntt.store
  (values : Array ring.field.Fq 256#usize) (group : Std.Usize)
  (sums : Array ring.field.Accumulator 4#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  ring.ntt.store_loop { start := 0#usize, «end» := ring.field.LANES } values
    group sums

/-- [lattice_vrf::ring::ntt::accumulate]: loop body 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.accumulate_loop0_loop0.body
  (a : Slice ring.ntt.Tile) (z : Slice ring.ntt.Tile) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array ring.field.Accumulator 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ring.field.Accumulator 4#usize)) (Array ring.field.Accumulator 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some lane =>
    let a1 ← Array.index_usize sums lane
    let t ← Slice.index_usize a index
    let f ← Array.index_usize t lane
    let t1 ← Slice.index_usize z index
    let f1 ← Array.index_usize t1 lane
    let a2 ← ring.field.Accumulator.add_product a1 f f1
    let a3 ← Array.update sums lane a2
    ok (cont (iter1, a3))

/-- [lattice_vrf::ring::ntt::accumulate]: loop 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.accumulate_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array ring.field.Accumulator 4#usize) (a : Slice ring.ntt.Tile)
  (z : Slice ring.ntt.Tile) (index : Std.Usize) :
  Result (Array ring.field.Accumulator 4#usize)
  := do
  loop
    (fun (iter1, sums1) => ring.ntt.accumulate_loop0_loop0.body a z index iter1
      sums1)
    (iter, sums)

/-- [lattice_vrf::ring::ntt::accumulate]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.accumulate_loop0.body
  (a : Slice ring.ntt.Tile) (z : Slice ring.ntt.Tile)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array ring.field.Accumulator 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ring.field.Accumulator 4#usize)) (Array ring.field.Accumulator 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some index =>
    let sums1 ←
      ring.ntt.accumulate_loop0_loop0
        { start := 0#usize, «end» := ring.field.LANES } sums a z index
    ok (cont (iter1, sums1))

/-- [lattice_vrf::ring::ntt::accumulate]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.accumulate_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array ring.field.Accumulator 4#usize) (a : Slice ring.ntt.Tile)
  (z : Slice ring.ntt.Tile) :
  Result (Array ring.field.Accumulator 4#usize)
  := do
  loop
    (fun (iter1, sums1) => ring.ntt.accumulate_loop0.body a z iter1 sums1)
    (iter, sums)

/-- [lattice_vrf::ring::ntt::accumulate]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.accumulate
  (sums : Array ring.field.Accumulator 4#usize) (row : ring.ntt.Spectra)
  (vector : ring.ntt.Spectra) (group : Std.Usize) :
  Result (Array ring.field.Accumulator 4#usize)
  := do
  let i ← group * row.rank
  let i1 ← group + 1#usize
  let i2 ← i1 * row.rank
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      ring.ntt.Tile) row.tiles { start := i, «end» := i2 }
  let i3 ← group * row.rank
  let i4 ← group + 1#usize
  let i5 ← i4 * row.rank
  let z ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      ring.ntt.Tile) vector.tiles { start := i3, «end» := i5 }
  ring.ntt.accumulate_loop0 { start := 0#usize, «end» := row.rank } sums a z

/-- [lattice_vrf::ring::ntt::GROUPS]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.ntt.GROUPS : Result Std.Usize := ring.DEGREE / ring.field.LANES

/-- [lattice_vrf::ring::ntt::sum_of_inner_products]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.sum_of_inner_products_loop.body
  (a : ring.ntt.Spectra) (v : ring.ntt.Spectra) (b : ring.ntt.Spectra)
  (w : ring.ntt.Spectra) (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize)) (Array ring.field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some group =>
    let sums := Array.repeat 4#usize ring.field.Accumulator.ZERO
    let sums1 ← ring.ntt.accumulate sums a v group
    let sums2 ← ring.ntt.accumulate sums1 b w group
    let values1 ← ring.ntt.store values group sums2
    ok (cont (iter1, values1))

/-- [lattice_vrf::ring::ntt::sum_of_inner_products]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.sum_of_inner_products_loop
  (iter : core.ops.range.Range Std.Usize) (a : ring.ntt.Spectra)
  (v : ring.ntt.Spectra) (b : ring.ntt.Spectra) (w : ring.ntt.Spectra)
  (values : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1) => ring.ntt.sum_of_inner_products_loop.body a v b w
      iter1 values1)
    (iter, values)

/-- [lattice_vrf::ring::ntt::sum_of_inner_products]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.sum_of_inner_products
  (a : ring.ntt.Spectra) (v : ring.ntt.Spectra) (b : ring.ntt.Spectra)
  (w : ring.ntt.Spectra) :
  Result (Array Std.I64 256#usize)
  := do
  let values := Array.repeat 256#usize ring.field.Fq.ZERO
  let i ← ring.ntt.GROUPS
  let values1 ←
    ring.ntt.sum_of_inner_products_loop { start := 0#usize, «end» := i } a v b
      w values
  ring.ntt.coefficients values1

/-- [lattice_vrf::ring::ntt::forward_stage]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.forward_stage_loop.body
  («from» : Array ring.field.Fq 256#usize)
  (twiddles : Array ring.field.Constant 128#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize)) (Array ring.field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let u ← Array.index_usize «from» i
    let i1 ← i + ring.ntt.HALF
    let f ← Array.index_usize «from» i1
    let c ← Array.index_usize twiddles i
    let v ← ring.field.Fq.Insts.CoreOpsArithMulConstantFq.mul f c
    let f1 ← ring.field.Fq.Insts.CoreOpsArithAddFqFq.add u v
    let i2 ← 2#usize * i
    let to1 ← Array.update «to» i2 f1
    let f2 ← ring.field.Fq.Insts.CoreOpsArithSubFqFq.sub u v
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let a ← Array.update to1 i4 f2
    ok (cont (iter1, a))

/-- [lattice_vrf::ring::ntt::forward_stage]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.forward_stage_loop
  (iter : core.ops.range.Range Std.Usize)
  («from» : Array ring.field.Fq 256#usize)
  («to» : Array ring.field.Fq 256#usize)
  (twiddles : Array ring.field.Constant 128#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, to1) => ring.ntt.forward_stage_loop.body «from» twiddles iter1
      to1)
    (iter, «to»)

/-- [lattice_vrf::ring::ntt::forward_stage]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.ntt.forward_stage
  («from» : Array ring.field.Fq 256#usize)
  («to» : Array ring.field.Fq 256#usize)
  (twiddles : Array ring.field.Constant 128#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  ring.ntt.forward_stage_loop { start := 0#usize, «end» := ring.ntt.HALF }
    «from» «to» twiddles

/-- [lattice_vrf::ring::ntt::ROOT]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ring.ntt.ROOT : Std.I64 := 111395257068977#i64

/-- [lattice_vrf::ring::ntt::FORWARD]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.ntt.FORWARD
  : Result (Array (Array ring.field.Constant 128#usize) 8#usize) :=
  ring.ntt.twiddles ring.ntt.ROOT

/-- [lattice_vrf::ring::ntt::forward]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.forward_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize)
  (scratch : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize) × (Array ring.field.Fq 256#usize)) (Array ring.field.Fq
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some pair =>
    let a ← ring.ntt.FORWARD
    let i ← 2#usize * pair
    let a1 ← Array.index_usize a i
    let scratch1 ← ring.ntt.forward_stage values scratch a1
    let a2 ← ring.ntt.FORWARD
    let i1 ← 2#usize * pair
    let i2 ← i1 + 1#usize
    let a3 ← Array.index_usize a2 i2
    let values1 ← ring.ntt.forward_stage scratch1 values a3
    ok (cont (iter1, values1, scratch1))

/-- [lattice_vrf::ring::ntt::forward]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.forward_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize)
  (scratch : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1, scratch1) => ring.ntt.forward_loop.body iter1 values1
      scratch1)
    (iter, values, scratch)

/-- [lattice_vrf::ring::ntt::forward]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.forward
  (values : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  let scratch := Array.repeat 256#usize ring.field.Fq.ZERO
  let i ← ring.ntt.STAGES / 2#usize
  ring.ntt.forward_loop { start := 0#usize, «end» := i } values scratch

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::set]: loop body 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.Spectra.set_loop0_loop0.body
  (values : Array ring.field.Fq 256#usize) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tile : Array ring.field.Fq 4#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    4#usize)) (Array ring.field.Fq 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tile)
  | some lane =>
    let i ← group * ring.field.LANES
    let i1 ← i + lane
    let f ← Array.index_usize values i1
    let a ← Array.update tile lane f
    ok (cont (iter1, a))

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::set]: loop 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.Spectra.set_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) (group : Std.Usize)
  (tile : Array ring.field.Fq 4#usize) :
  Result (Array ring.field.Fq 4#usize)
  := do
  loop
    (fun (iter1, tile1) => ring.ntt.Spectra.set_loop0_loop0.body values group
      iter1 tile1)
    (iter, tile)

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::set]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.Spectra.set_loop0.body
  (index : Std.Usize) (values : Array ring.field.Fq 256#usize)
  (iter : core.ops.range.Range Std.Usize) (self : ring.ntt.Spectra) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ring.ntt.Spectra)
    ring.ntt.Spectra)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some group =>
    let tile := Array.repeat 4#usize ring.field.Fq.ZERO
    let tile1 ←
      ring.ntt.Spectra.set_loop0_loop0
        { start := 0#usize, «end» := ring.field.LANES } values group tile
    let i ← group * self.rank
    let i1 ← i + index
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.ntt.Tile) self.tiles i1
    let v := index_mut_back tile1
    ok (cont (iter1, { self with tiles := v }))

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::set]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.Spectra.set_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ring.ntt.Spectra)
  (index : Std.Usize) (values : Array ring.field.Fq 256#usize) :
  Result ring.ntt.Spectra
  := do
  loop
    (fun (iter1, self1) => ring.ntt.Spectra.set_loop0.body index values iter1
      self1)
    (iter, self)

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::set]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.Spectra.set
  (self : ring.ntt.Spectra) (index : Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result ring.ntt.Spectra
  := do
  let values1 ← ring.ntt.forward values
  let i ← ring.ntt.GROUPS
  ring.ntt.Spectra.set_loop0 { start := 0#usize, «end» := i } self index
    values1

/-- [lattice_vrf::ring::ntt::{impl core::clone::Clone for lattice_vrf::ring::ntt::Tile}::clone]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.Tile.Insts.CoreCloneClone.clone
  (self : ring.ntt.Tile) : Result ring.ntt.Tile := do
  ok self

/-- Trait implementation: [lattice_vrf::ring::ntt::{impl core::clone::Clone for lattice_vrf::ring::ntt::Tile}]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.ntt.Tile.Insts.CoreCloneClone : core.clone.Clone ring.ntt.Tile := {
  clone := ring.ntt.Tile.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::zero]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.Spectra.zero (rank : Std.Usize) : Result ring.ntt.Spectra := do
  let a := Array.repeat 4#usize ring.field.Fq.ZERO
  let i ← ring.ntt.GROUPS
  let i1 ← rank * i
  let v ← alloc.vec.from_elem ring.ntt.Tile.Insts.CoreCloneClone a i1
  ok { rank, tiles := v }

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_vector]: loop body 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.Spectra.of_vector_loop0_loop0.body
  (vector : Slice (Array Std.I32 256#usize)) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize)) (Array ring.field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some n =>
    let a ← Slice.index_usize vector index
    let i ← Array.index_usize a n
    let i1 ← lift (IScalar.cast .I64 i)
    let f ← ring.field.Fq.new i1
    let a1 ← Array.update values n f
    ok (cont (iter1, a1))

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_vector]: loop 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.Spectra.of_vector_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (vector : Slice (Array Std.I32 256#usize)) (index : Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1) => ring.ntt.Spectra.of_vector_loop0_loop0.body vector
      index iter1 values1)
    (iter, values)

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_vector]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.Spectra.of_vector_loop0.body
  (vector : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (spectra : ring.ntt.Spectra) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ring.ntt.Spectra)
    ring.ntt.Spectra)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spectra)
  | some index =>
    let values := Array.repeat 256#usize ring.field.Fq.ZERO
    let values1 ←
      ring.ntt.Spectra.of_vector_loop0_loop0
        { start := 0#usize, «end» := ring.DEGREE } vector index values
    let spectra1 ← ring.ntt.Spectra.set spectra index values1
    ok (cont (iter1, spectra1))

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_vector]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.Spectra.of_vector_loop0
  (iter : core.ops.range.Range Std.Usize)
  (vector : Slice (Array Std.I32 256#usize)) (spectra : ring.ntt.Spectra) :
  Result ring.ntt.Spectra
  := do
  loop
    (fun (iter1, spectra1) => ring.ntt.Spectra.of_vector_loop0.body vector
      iter1 spectra1)
    (iter, spectra)

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_vector]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.Spectra.of_vector
  (vector : Slice (Array Std.I32 256#usize)) : Result ring.ntt.Spectra := do
  let i := Slice.len vector
  let spectra ← ring.ntt.Spectra.zero i
  let i1 := Slice.len vector
  ring.ntt.Spectra.of_vector_loop0 { start := 0#usize, «end» := i1 } vector
    spectra

/-- [lattice_vrf::ring::ntt::INVERSE_DEGREE]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.ntt.INVERSE_DEGREE : Std.I64 := 280374796615681#i64

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_row::SCALE]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.ntt.Spectra.of_row.SCALE : Result ring.field.Constant :=
  ring.field.Constant.new ring.ntt.INVERSE_DEGREE

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_row]: loop body 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.Spectra.of_row_loop0_loop0.body
  (row : Slice (Array Std.I64 256#usize)) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize)) (Array ring.field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some n =>
    let a ← Slice.index_usize row index
    let i ← Array.index_usize a n
    let f ← ring.field.Fq.new i
    let c ← ring.ntt.Spectra.of_row.SCALE
    let f1 ← ring.field.Fq.Insts.CoreOpsArithMulConstantFq.mul f c
    let a1 ← Array.update values n f1
    ok (cont (iter1, a1))

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_row]: loop 1:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.Spectra.of_row_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (row : Slice (Array Std.I64 256#usize)) (index : Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1) => ring.ntt.Spectra.of_row_loop0_loop0.body row index
      iter1 values1)
    (iter, values)

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_row]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.Spectra.of_row_loop0.body
  (row : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (spectra : ring.ntt.Spectra) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ring.ntt.Spectra)
    ring.ntt.Spectra)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spectra)
  | some index =>
    let values := Array.repeat 256#usize ring.field.Fq.ZERO
    let values1 ←
      ring.ntt.Spectra.of_row_loop0_loop0
        { start := 0#usize, «end» := ring.DEGREE } row index values
    let spectra1 ← ring.ntt.Spectra.set spectra index values1
    ok (cont (iter1, spectra1))

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_row]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.Spectra.of_row_loop0
  (iter : core.ops.range.Range Std.Usize)
  (row : Slice (Array Std.I64 256#usize)) (spectra : ring.ntt.Spectra) :
  Result ring.ntt.Spectra
  := do
  loop
    (fun (iter1, spectra1) => ring.ntt.Spectra.of_row_loop0.body row iter1
      spectra1)
    (iter, spectra)

/-- [lattice_vrf::ring::ntt::{lattice_vrf::ring::ntt::Spectra}::of_row]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.Spectra.of_row
  (row : Slice (Array Std.I64 256#usize)) : Result ring.ntt.Spectra := do
  let i := Slice.len row
  let spectra ← ring.ntt.Spectra.zero i
  let i1 := Slice.len row
  ring.ntt.Spectra.of_row_loop0 { start := 0#usize, «end» := i1 } row spectra

/-- [lattice_vrf::ring::ntt::inner_product]: loop body 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.ring.ntt.inner_product_loop.body
  (row : ring.ntt.Spectra) (vector : ring.ntt.Spectra)
  (iter : core.ops.range.Range Std.Usize)
  (values : Array ring.field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ring.field.Fq
    256#usize)) (Array ring.field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some group =>
    let sums := Array.repeat 4#usize ring.field.Accumulator.ZERO
    let sums1 ← ring.ntt.accumulate sums row vector group
    let values1 ← ring.ntt.store values group sums1
    ok (cont (iter1, values1))

/-- [lattice_vrf::ring::ntt::inner_product]: loop 0:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.lattice_vrf.ring.ntt.inner_product_loop
  (iter : core.ops.range.Range Std.Usize) (row : ring.ntt.Spectra)
  (vector : ring.ntt.Spectra) (values : Array ring.field.Fq 256#usize) :
  Result (Array ring.field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1) => ring.ntt.inner_product_loop.body row vector iter1
      values1)
    (iter, values)

/-- [lattice_vrf::ring::ntt::inner_product]:
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
def _root_.lattice_vrf.ring.ntt.inner_product
  (row : ring.ntt.Spectra) (vector : ring.ntt.Spectra) :
  Result (Array Std.I64 256#usize)
  := do
  let values := Array.repeat 256#usize ring.field.Fq.ZERO
  let i ← ring.ntt.GROUPS
  let values1 ←
    ring.ntt.inner_product_loop { start := 0#usize, «end» := i } row vector
      values
  ring.ntt.coefficients values1

end lattice_vrf
