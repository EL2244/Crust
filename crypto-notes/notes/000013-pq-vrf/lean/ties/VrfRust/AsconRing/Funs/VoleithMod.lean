-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendMod
import VrfRust.AsconRing.Funs.Circuit
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesBits
import VrfRust.AsconRing.Funs.PrimitivesField
import VrfRust.AsconRing.Funs.PrimitivesSecret
import VrfRust.AsconRing.Funs.Proof
import VrfRust.AsconRing.Funs.VoleithChallenge
import VrfRust.AsconRing.Funs.VoleithMasks
import VrfRust.AsconRing.Funs.VoleithTree
import VrfRust.AsconRing.Funs.VoleithVole
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::voleith::mask_polynomial]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.mask_polynomial_loop.body
  (along : Array primitives.field.Gf128 10#usize) (masks : voleith.masks.Masks)
  (iter : core.ops.range.Range Std.Usize)
  (polynomial : Array primitives.field.Gf128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 8#usize)) (voleith.masks.Masks × (Array
    primitives.field.Gf128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, polynomial))
  | some i =>
    let i1 ← params.DEGREE - 1#usize
    let power ← i1 - i
    let i2 ← i + 1#usize
    let g ← Array.index_usize along i2
    let i3 ← power - 1#usize
    let g1 ← Array.index_usize masks.slopes i3
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1
    let (_, index_mut_back) ← Array.index_mut_usize polynomial i
    let i4 ← params.POLYNOMIAL_MASKS
    if power < i4
    then
      let polynomial1 := index_mut_back g2
      let (g3, index_mut_back1) ← Array.index_mut_usize polynomial1 i
      let g4 ← Array.index_usize masks.intercepts power
      let g5 ←
        primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g3
          g4
      let a := index_mut_back1 g5
      ok (cont (iter1, a))
    else let a := index_mut_back g2
         ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::mask_polynomial]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.mask_polynomial_loop
  (iter : core.ops.range.Range Std.Usize)
  (along : Array primitives.field.Gf128 10#usize) (masks : voleith.masks.Masks)
  (polynomial : Array primitives.field.Gf128 8#usize) :
  Result (voleith.masks.Masks × (Array primitives.field.Gf128 8#usize))
  := do
  loop
    (fun (iter1, polynomial1) => voleith.mask_polynomial_loop.body along masks
      iter1 polynomial1)
    (iter, polynomial)

/-- [ascon_ring_vrf::voleith::mask_polynomial]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.mask_polynomial
  (along : Array primitives.field.Gf128 10#usize) (masks : voleith.masks.Masks)
  :
  Result ((Array primitives.field.Gf128 8#usize) × primitives.field.Gf128)
  := do
  let polynomial := Array.repeat 8#usize primitives.field.Gf128.ZERO
  let i ← params.POLYNOMIAL_MASKS
  let (masks1, polynomial1) ←
    voleith.mask_polynomial_loop { start := 0#usize, «end» := i } along masks
      polynomial
  let g ← Array.index_usize along params.DEGREE
  let g1 ← Array.index_usize masks1.intercepts 0#usize
  let g2 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1
  ok (polynomial1, g2)

/-- [ascon_ring_vrf::voleith::times_linear]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.times_linear_loop.body
  (polynomial : Array primitives.field.Gf128 10#usize)
  (root : primitives.field.Gf128) (iter : core.ops.range.Range Std.Usize)
  (product : Array primitives.field.Gf128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 10#usize)) (Array primitives.field.Gf128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some k =>
    let i ← k - 1#usize
    let g ← Array.index_usize polynomial i
    let g1 ← Array.index_usize polynomial k
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 root
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g2
    let a ← Array.update product k g3
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::times_linear]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.times_linear_loop
  (iter : core.ops.range.Range Std.Usize)
  (polynomial : Array primitives.field.Gf128 10#usize)
  (root : primitives.field.Gf128)
  (product : Array primitives.field.Gf128 10#usize) :
  Result (Array primitives.field.Gf128 10#usize)
  := do
  loop
    (fun (iter1, product1) => voleith.times_linear_loop.body polynomial root
      iter1 product1)
    (iter, product)

/-- [ascon_ring_vrf::voleith::times_linear]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.times_linear
  (polynomial : Array primitives.field.Gf128 10#usize)
  (root : primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 10#usize)
  := do
  let product := Array.repeat 10#usize primitives.field.Gf128.ZERO
  let g ← Array.index_usize polynomial 0#usize
  let g1 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g root
  let a ← Array.update product 0#usize g1
  let i ← params.DEGREE + 1#usize
  voleith.times_linear_loop { start := 1#usize, «end» := i } polynomial root a

/-- [ascon_ring_vrf::voleith::lagrange]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.lagrange_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numerator : Array primitives.field.Gf128 10#usize)
  (denominator : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 10#usize) × primitives.field.Gf128) ((Array
    primitives.field.Gf128 10#usize) × primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numerator, denominator))
  | some j =>
    if j != i
    then
      let i1 ← lift (UScalar.cast .U128 j)
      let numerator1 ← voleith.times_linear numerator i1
      let i2 ← lift (UScalar.cast .U128 i)
      let i3 ← lift (UScalar.cast .U128 j)
      let g ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add i2 i3
      let denominator1 ←
        primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul denominator
          g
      ok (cont (iter1, numerator1, denominator1))
    else ok (cont (iter1, numerator, denominator))

/-- [ascon_ring_vrf::voleith::lagrange]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (numerator : Array primitives.field.Gf128 10#usize)
  (denominator : primitives.field.Gf128) :
  Result ((Array primitives.field.Gf128 10#usize) × primitives.field.Gf128)
  := do
  loop
    (fun (iter1, numerator1, denominator1) => voleith.lagrange_loop.body i
      iter1 numerator1 denominator1)
    (iter, numerator, denominator)

/-- [ascon_ring_vrf::voleith::lagrange]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.lagrange
  (i : Std.Usize) :
  Result ((Array primitives.field.Gf128 10#usize) × primitives.field.Gf128)
  := do
  let numerator := Array.repeat 10#usize primitives.field.Gf128.ZERO
  let a ← Array.update numerator 0#usize primitives.field.Gf128.ONE
  let i1 ← params.DEGREE + 1#usize
  voleith.lagrange_loop { start := 0#usize, «end» := i1 } i a
    primitives.field.Gf128.ONE

/-- [ascon_ring_vrf::voleith::interpolate]: loop body 1:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.interpolate_loop0_loop0.body
  (numerator : Array primitives.field.Gf128 10#usize)
  (scale : primitives.field.Gf128) (iter : core.ops.range.Range Std.Usize)
  (coefficients : Array primitives.field.Gf128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 10#usize)) (Array primitives.field.Gf128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coefficients)
  | some k =>
    let (g, index_mut_back) ← Array.index_mut_usize coefficients k
    let g1 ← Array.index_usize numerator k
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul scale g1
    let g3 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g2
    let a := index_mut_back g3
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::interpolate]: loop 1:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.interpolate_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (coefficients : Array primitives.field.Gf128 10#usize)
  (numerator : Array primitives.field.Gf128 10#usize)
  (scale : primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 10#usize)
  := do
  loop
    (fun (iter1, coefficients1) => voleith.interpolate_loop0_loop0.body
      numerator scale iter1 coefficients1)
    (iter, coefficients)

/-- [ascon_ring_vrf::voleith::interpolate]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.interpolate_loop0.body
  (values : Array primitives.field.Gf128 10#usize)
  (iter : core.ops.range.Range Std.Usize)
  (coefficients : Array primitives.field.Gf128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 10#usize)) (Array primitives.field.Gf128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coefficients)
  | some i =>
    let (numerator, denominator) ← voleith.lagrange i
    let g ← Array.index_usize values i
    let g1 ← primitives.field.Gf128.invert denominator
    let scale ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g g1
    let i1 ← params.DEGREE + 1#usize
    let coefficients1 ←
      voleith.interpolate_loop0_loop0 { start := 0#usize, «end» := i1 }
        coefficients numerator scale
    ok (cont (iter1, coefficients1))

/-- [ascon_ring_vrf::voleith::interpolate]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.interpolate_loop0
  (iter : core.ops.range.Range Std.Usize)
  (values : Array primitives.field.Gf128 10#usize)
  (coefficients : Array primitives.field.Gf128 10#usize) :
  Result (Array primitives.field.Gf128 10#usize)
  := do
  loop
    (fun (iter1, coefficients1) => voleith.interpolate_loop0.body values iter1
      coefficients1)
    (iter, coefficients)

/-- [ascon_ring_vrf::voleith::interpolate]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.interpolate
  (values : Array primitives.field.Gf128 10#usize) :
  Result (Array primitives.field.Gf128 10#usize)
  := do
  let coefficients := Array.repeat 10#usize primitives.field.Gf128.ZERO
  let i ← params.DEGREE + 1#usize
  voleith.interpolate_loop0 { start := 1#usize, «end» := i } values
    coefficients

/-- [ascon_ring_vrf::voleith::evaluate_along]: loop body 1:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.evaluate_along_loop0_loop0.body
  (slopes : Slice primitives.field.Gf128)
  (intercepts : Slice primitives.field.Gf128) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (point : primitives.secret.SecretBuffer primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (primitives.secret.SecretBuffer primitives.field.Gf128))
    (primitives.secret.SecretBuffer primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some column =>
    let g ← Slice.index_usize slopes column
    let i1 ← lift (UScalar.cast .U128 i)
    let g1 ← Slice.index_usize intercepts column
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul i1 g1
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        primitives.field.Gf128) point column
    let v := index_mut_back g3
    ok (cont (iter1, v))

/-- [ascon_ring_vrf::voleith::evaluate_along]: loop 1:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.evaluate_along_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (slopes : Slice primitives.field.Gf128)
  (intercepts : Slice primitives.field.Gf128)
  (point : primitives.secret.SecretBuffer primitives.field.Gf128)
  (i : Std.Usize) :
  Result (primitives.secret.SecretBuffer primitives.field.Gf128)
  := do
  loop
    (fun (iter1, point1) => voleith.evaluate_along_loop0_loop0.body slopes
      intercepts i iter1 point1)
    (iter, point)

/-- [ascon_ring_vrf::voleith::evaluate_along]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.evaluate_along_loop0.body
  (constraints : circuit.Constraints) (slopes : Slice primitives.field.Gf128)
  (intercepts : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (values : Array primitives.field.Gf128 10#usize)
  (point : primitives.secret.SecretBuffer primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 10#usize) × (primitives.secret.SecretBuffer
    primitives.field.Gf128)) (Array primitives.field.Gf128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← params.WITNESS_BITS
    let point1 ←
      voleith.evaluate_along_loop0_loop0 { start := 0#usize, «end» := i1 }
        slopes intercepts point i
    let s := alloc.vec.Vec.deref point1
    let g ← circuit.Constraints.evaluate constraints s
    let a ← Array.update values i g
    ok (cont (iter1, a, point1))

/-- [ascon_ring_vrf::voleith::evaluate_along]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.evaluate_along_loop0
  (iter : core.ops.range.Range Std.Usize) (constraints : circuit.Constraints)
  (slopes : Slice primitives.field.Gf128)
  (intercepts : Slice primitives.field.Gf128)
  (values : Array primitives.field.Gf128 10#usize)
  (point : primitives.secret.SecretBuffer primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 10#usize)
  := do
  loop
    (fun (iter1, values1, point1) => voleith.evaluate_along_loop0.body
      constraints slopes intercepts iter1 values1 point1)
    (iter, values, point)

/-- [ascon_ring_vrf::voleith::evaluate_along]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.evaluate_along
  (constraints : circuit.Constraints) (slopes : Slice primitives.field.Gf128)
  (intercepts : Slice primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 10#usize)
  := do
  let values := Array.repeat 10#usize primitives.field.Gf128.ZERO
  let i ← params.WITNESS_BITS
  let point ←
    primitives.secret.SecretBuffer.filled
      primitives.field.Gf128.Insts.CoreMarkerCopy
      primitives.field.Gf128.Insts.CoreDefaultDefault
      primitives.field.Gf128.ZERO i
  let i1 ← params.DEGREE + 1#usize
  voleith.evaluate_along_loop0 { start := 1#usize, «end» := i1 } constraints
    slopes intercepts values point

/-- [ascon_ring_vrf::voleith::LINES]
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.voleith.LINES : Result Std.Usize := do
  let i ← params.WITNESS_BITS
  let i1 ← params.MASKS
  i + i1

/-- [ascon_ring_vrf::voleith::COLUMNS]
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.voleith.COLUMNS : Result Std.Usize := do
  let i ← voleith.LINES
  i - params.LINE_CHECKS

/-- [ascon_ring_vrf::voleith::line_check]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.line_check_loop.body
  (matrix : Slice primitives.field.Gf128)
  (lines : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array primitives.field.Gf128 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 4#usize)) (Array primitives.field.Gf128 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← voleith.COLUMNS
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← voleith.COLUMNS
    let i5 ← i3 * i4
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.field.Gf128) matrix { start := i2, «end» := i5 }
    let i6 ← voleith.COLUMNS
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice primitives.field.Gf128)
        lines { «end» := i6 }
    let g ← backend.dot row s
    let i7 ← voleith.COLUMNS
    let i8 ← i7 + i
    let g1 ← Slice.index_usize lines i8
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1
    let a ← Array.update sums i g2
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::line_check]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.line_check_loop
  (iter : core.ops.range.Range Std.Usize)
  (matrix : Slice primitives.field.Gf128)
  (lines : Slice primitives.field.Gf128)
  (sums : Array primitives.field.Gf128 4#usize) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  loop
    (fun (iter1, sums1) => voleith.line_check_loop.body matrix lines iter1
      sums1)
    (iter, sums)

/-- [ascon_ring_vrf::voleith::line_check]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.line_check
  (matrix : Slice primitives.field.Gf128)
  (lines : Slice primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  let sums := Array.repeat 4#usize primitives.field.Gf128.ZERO
  voleith.line_check_loop { start := 0#usize, «end» := params.LINE_CHECKS }
    matrix lines sums

/-- [ascon_ring_vrf::voleith::all_lines]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.all_lines_loop.body
  (sums : voleith.vole.TapeSums) (iter : core.ops.range.Range Std.Usize)
  (lines : primitives.secret.SecretBuffer primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (primitives.secret.SecretBuffer primitives.field.Gf128))
    (primitives.secret.SecretBuffer primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lines)
  | some column =>
    let g ← voleith.vole.TapeSums.witness_tag sums column
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        primitives.field.Gf128) lines column
    let v := index_mut_back g
    ok (cont (iter1, v))

/-- [ascon_ring_vrf::voleith::all_lines]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.all_lines_loop
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (lines : primitives.secret.SecretBuffer primitives.field.Gf128) :
  Result (primitives.secret.SecretBuffer primitives.field.Gf128)
  := do
  loop
    (fun (iter1, lines1) => voleith.all_lines_loop.body sums iter1 lines1)
    (iter, lines)

/-- [ascon_ring_vrf::voleith::all_lines]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.all_lines
  (sums : voleith.vole.TapeSums)
  (masks : Array primitives.field.Gf128 12#usize) :
  Result (primitives.secret.SecretBuffer primitives.field.Gf128)
  := do
  let i ← voleith.LINES
  let lines ←
    primitives.secret.SecretBuffer.filled
      primitives.field.Gf128.Insts.CoreMarkerCopy
      primitives.field.Gf128.Insts.CoreDefaultDefault
      primitives.field.Gf128.ZERO i
  let i1 ← params.WITNESS_BITS
  let lines1 ←
    voleith.all_lines_loop { start := 0#usize, «end» := i1 } sums lines
  let i2 ← params.WITNESS_BITS
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      primitives.field.Gf128) lines1 { start := i2 }
  let s1 ← lift (Array.to_slice masks)
  let s2 ←
    core.slice.Slice.copy_from_slice
      primitives.field.Gf128.Insts.CoreMarkerCopy s s1
  let v := index_mut_back s2
  ok v

/-- [ascon_ring_vrf::voleith::slopes]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.slopes_loop.body
  (iter : core.ops.range.Range Std.Usize) (witness : circuit.Witness)
  (lines : primitives.secret.SecretBuffer primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Witness ×
    (primitives.secret.SecretBuffer primitives.field.Gf128))
    (primitives.secret.SecretBuffer primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lines)
  | some column =>
    let i ← primitives.bits.Bits.get witness column
    let g ← primitives.field.Gf128.from_bit i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        primitives.field.Gf128) lines column
    let v := index_mut_back g
    ok (cont (iter1, witness, v))

/-- [ascon_ring_vrf::voleith::slopes]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.slopes_loop
  (iter : core.ops.range.Range Std.Usize) (witness : circuit.Witness)
  (lines : primitives.secret.SecretBuffer primitives.field.Gf128) :
  Result (primitives.secret.SecretBuffer primitives.field.Gf128)
  := do
  loop
    (fun (iter1, witness1, lines1) => voleith.slopes_loop.body iter1 witness1
      lines1)
    (iter, witness, lines)

/-- [ascon_ring_vrf::voleith::slopes]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.slopes
  (witness : circuit.Witness) (masks : Array primitives.field.Gf128 12#usize) :
  Result (primitives.secret.SecretBuffer primitives.field.Gf128)
  := do
  let i ← voleith.LINES
  let lines ←
    primitives.secret.SecretBuffer.filled
      primitives.field.Gf128.Insts.CoreMarkerCopy
      primitives.field.Gf128.Insts.CoreDefaultDefault
      primitives.field.Gf128.ZERO i
  let i1 ← params.WITNESS_BITS
  let lines1 ←
    voleith.slopes_loop { start := 0#usize, «end» := i1 } witness lines
  let i2 ← params.WITNESS_BITS
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      primitives.field.Gf128) lines1 { start := i2 }
  let s1 ← lift (Array.to_slice masks)
  let s2 ←
    core.slice.Slice.copy_from_slice
      primitives.field.Gf128.Insts.CoreMarkerCopy s s1
  let v := index_mut_back s2
  ok v

/-- [ascon_ring_vrf::voleith::prove]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.prove
  (statement : proof.Statement) (value : Array Std.U64 5#usize)
  (witness : circuit.Witness) (coins : Array Std.U8 60#usize) :
  Result (core.result.Result proof.Proof error.Error)
  := do
  let s ← lift (Array.to_slice coins)
  let salt ← primitives.bits.read_block s 0#usize
  let s1 ← lift (Array.to_slice coins)
  let i ← primitives.bits.read_block s1 128#usize
  let s2 ← lift (Array.to_slice coins)
  let i1 ← primitives.bits.read_block s2 256#usize
  let h0 ← oracle.statement statement value salt
  let tree ←
    voleith.tree.SeedTree.new statement.suite h0 (Array.make 2#usize [ i, i1 ])
  let (sums, commitments) ← voleith.vole.TapeSums.new tree
  let i2 ← 3#usize * 16#usize
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) coins
      { start := i2 }
  let masks ← voleith.masks.Masks.new h0 sums witness s3
  let slopes ← voleith.slopes witness masks.slopes
  let intercepts ← voleith.all_lines sums masks.intercepts
  let a ← voleith.vole.TapeSums.corrections sums witness
  let s4 := alloc.vec.Vec.deref commitments
  let a1 ←
    proof.FirstMessage.to_bytes { corrections := a, garbled := masks.garbled }
  let h1 ← oracle.first_message h0 s4 a1
  let matrix ← oracle.line_matrix statement.suite h1
  let s5 := alloc.vec.Vec.deref matrix
  let s6 := alloc.vec.Vec.deref slopes
  let alpha ← voleith.line_check s5 s6
  let s7 := alloc.vec.Vec.deref matrix
  let s8 := alloc.vec.Vec.deref intercepts
  let beta ← voleith.line_check s7 s8
  let h2 ← oracle.second_message h1 alpha beta
  let constraints ← circuit.Constraints.new statement value h2
  let s9 := alloc.vec.Vec.deref slopes
  let s10 := alloc.vec.Vec.deref intercepts
  let a2 ← voleith.evaluate_along constraints s9 s10
  let along ← voleith.interpolate a2
  let (polynomial, a_0) ← voleith.mask_polynomial along masks
  let h3 ← oracle.third_message h2 polynomial a_0
  let o ← voleith.challenge.Challenge.grind h3
  match o with
  | none => ok (core.result.Result.Err error.Error.NoChallenge)
  | some p =>
    let (counter, challenge) := p
    let s11 := alloc.vec.Vec.deref commitments
    let o1 ← voleith.tree.SeedTree.open tree challenge s11
    ok (core.result.Result.Ok
      {
        value,
        salt,
        first_message := { corrections := a, garbled := masks.garbled },
        alpha,
        polynomial,
        opening := o1,
        counter
      })

/-- [ascon_ring_vrf::voleith::scale]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.scale_loop.body
  (z : primitives.field.Gf128) (tags : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (point : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some column =>
    let g ← Slice.index_usize tags column
    let g1 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul z g
    let point1 ← alloc.vec.Vec.push point g1
    ok (cont (iter1, point1))

/-- [ascon_ring_vrf::voleith::scale]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.scale_loop
  (iter : core.ops.range.Range Std.Usize) (z : primitives.field.Gf128)
  (tags : Slice primitives.field.Gf128)
  (point : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, point1) => voleith.scale_loop.body z tags iter1 point1)
    (iter, point)

/-- [ascon_ring_vrf::voleith::scale]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.scale
  (z : primitives.field.Gf128) (tags : Slice primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  let i ← params.WITNESS_BITS
  let point := alloc.vec.Vec.with_capacity primitives.field.Gf128 i
  let i1 ← params.WITNESS_BITS
  voleith.scale_loop { start := 0#usize, «end» := i1 } z tags point

/-- [ascon_ring_vrf::voleith::solve_for_constant]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.solve_for_constant_loop.body
  (polynomial : Array primitives.field.Gf128 8#usize)
  (mask_tags : Array primitives.field.Gf128 12#usize)
  (delta : primitives.field.Gf128) (iter : core.ops.range.Range Std.Usize)
  (a_0 : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a_0)
  | some i =>
    let g ← Array.index_usize polynomial i
    let g1 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add a_0 g
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 delta
    let i1 ← params.POLYNOMIAL_MASKS
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let g3 ← Array.index_usize mask_tags i3
    let a_01 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g2 g3
    ok (cont (iter1, a_01))

/-- [ascon_ring_vrf::voleith::solve_for_constant]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.solve_for_constant_loop
  (iter : core.ops.range.Range Std.Usize)
  (polynomial : Array primitives.field.Gf128 8#usize)
  (mask_tags : Array primitives.field.Gf128 12#usize)
  (delta : primitives.field.Gf128) (a_0 : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, a_01) => voleith.solve_for_constant_loop.body polynomial
      mask_tags delta iter1 a_01)
    (iter, a_0)

/-- [ascon_ring_vrf::voleith::solve_for_constant]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.solve_for_constant
  (sum : primitives.field.Gf128)
  (polynomial : Array primitives.field.Gf128 8#usize)
  (mask_tags : Array primitives.field.Gf128 12#usize)
  (delta : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let a_0 ←
    primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul sum delta
  let i ← params.POLYNOMIAL_MASKS
  voleith.solve_for_constant_loop { start := 0#usize, «end» := i } polynomial
    mask_tags delta a_0

/-- [ascon_ring_vrf::voleith::solve_for_beta]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.solve_for_beta_loop.body
  (alpha : Array primitives.field.Gf128 4#usize)
  (delta : primitives.field.Gf128) (iter : core.ops.range.Range Std.Usize)
  (sums : Array primitives.field.Gf128 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 4#usize)) (Array primitives.field.Gf128 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (g, index_mut_back) ← Array.index_mut_usize sums i
    let g1 ← Array.index_usize alpha i
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 delta
    let g3 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g2
    let a := index_mut_back g3
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::solve_for_beta]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.solve_for_beta_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array primitives.field.Gf128 4#usize)
  (alpha : Array primitives.field.Gf128 4#usize)
  (delta : primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  loop
    (fun (iter1, sums1) => voleith.solve_for_beta_loop.body alpha delta iter1
      sums1)
    (iter, sums)

/-- [ascon_ring_vrf::voleith::solve_for_beta]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.solve_for_beta
  (sums : Array primitives.field.Gf128 4#usize)
  (alpha : Array primitives.field.Gf128 4#usize)
  (delta : primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  voleith.solve_for_beta_loop { start := 0#usize, «end» := params.LINE_CHECKS }
    sums alpha delta

/-- [ascon_ring_vrf::voleith::fill_in_hidden]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.fill_in_hidden_loop.body
  (opening : voleith.tree.Opening) (iter : core.ops.range.Range Std.Usize)
  (commitments : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done commitments)
  | some group =>
    let index ← voleith.challenge.Challenge.hidden_leaf opening.challenge group
    let a ← Array.index_usize opening.hidden_commitments group
    let i ← group <<< params.INDEX_BITS
    let i1 ← i + index
    let s ← Slice.update commitments i1 a
    ok (cont (iter1, s))

/-- [ascon_ring_vrf::voleith::fill_in_hidden]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.fill_in_hidden_loop
  (iter : core.ops.range.Range Std.Usize)
  (commitments : Slice (Array Std.U64 4#usize))
  (opening : voleith.tree.Opening) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, commitments1) => voleith.fill_in_hidden_loop.body opening
      iter1 commitments1)
    (iter, commitments)

/-- [ascon_ring_vrf::voleith::fill_in_hidden]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.fill_in_hidden
  (commitments : Slice (Array Std.U64 4#usize))
  (opening : voleith.tree.Opening) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  voleith.fill_in_hidden_loop { start := 0#usize, «end» := params.GROUPS }
    commitments opening

/-- [ascon_ring_vrf::voleith::verify]:
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
def _root_.ascon_ring_vrf.voleith.verify
  (statement : proof.Statement) (proof1 : proof.Proof) : Result Bool := do
  let delta ← voleith.challenge.Challenge.delta proof1.opening.challenge
  let h0 ← oracle.statement statement proof1.value proof1.salt
  let tree ←
    voleith.tree.SeedTree.from_opening statement.suite h0 proof1.opening
  let (sums, commitments) ← voleith.vole.TapeSums.new tree
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut commitments)
  let s1 ← voleith.fill_in_hidden s proof1.opening
  let sums1 ←
    voleith.vole.TapeSums.correct sums proof1.first_message.corrections
      proof1.opening.challenge
  let mask_tags ←
    voleith.masks.tags h0 sums1 proof1.first_message.garbled
      proof1.opening.challenge
  let tags ← voleith.all_lines sums1 mask_tags
  let commitments1 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref commitments1
  let a ← proof.FirstMessage.to_bytes proof1.first_message
  let h1 ← oracle.first_message h0 s2 a
  let matrix ← oracle.line_matrix statement.suite h1
  let s3 := alloc.vec.Vec.deref matrix
  let s4 := alloc.vec.Vec.deref tags
  let a1 ← voleith.line_check s3 s4
  let beta ← voleith.solve_for_beta a1 proof1.alpha delta
  let h2 ← oracle.second_message h1 proof1.alpha beta
  let g ← primitives.field.Gf128.invert delta
  let s5 := alloc.vec.Vec.deref tags
  let point ← voleith.scale g s5
  let c ← circuit.Constraints.new statement proof1.value h2
  let s6 := alloc.vec.Vec.deref point
  let sum ← circuit.Constraints.evaluate c s6
  let a_0 ← voleith.solve_for_constant sum proof1.polynomial mask_tags delta
  let h3 ← oracle.third_message h2 proof1.polynomial a_0
  voleith.challenge.Challenge.follows proof1.opening.challenge h3
    proof1.counter

end ascon_ring_vrf
