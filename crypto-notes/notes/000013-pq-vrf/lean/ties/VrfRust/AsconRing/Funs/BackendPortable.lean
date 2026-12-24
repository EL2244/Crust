-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::backend::portable::mul]:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
def _root_.ascon_ring_vrf.backend.portable.mul
  (a : primitives.field.Gf128) (b : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let i ← vrf_primitives.field.mul a b
  ok i

/-- [ascon_ring_vrf::backend::portable::dot]: loop body 0:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.backend.portable.dot_loop.body
  (a : Slice primitives.field.Gf128) (b : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (sum : vrf_primitives.field.Unreduced) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.field.Unreduced) vrf_primitives.field.Unreduced)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let g ← Slice.index_usize a i
    let g1 ← Slice.index_usize b i
    let sum1 ← vrf_primitives.field.Unreduced.add_product sum g g1
    ok (cont (iter1, sum1))

/-- [ascon_ring_vrf::backend::portable::dot]: loop 0:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.backend.portable.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice primitives.field.Gf128)
  (b : Slice primitives.field.Gf128) (sum : vrf_primitives.field.Unreduced) :
  Result vrf_primitives.field.Unreduced
  := do
  loop
    (fun (iter1, sum1) => backend.portable.dot_loop.body a b iter1 sum1)
    (iter, sum)

/-- [ascon_ring_vrf::backend::portable::dot]:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
def _root_.ascon_ring_vrf.backend.portable.dot
  (a : Slice primitives.field.Gf128) (b : Slice primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let sum ← vrf_primitives.field.Unreduced.zero
  let i := Slice.len a
  let sum1 ← backend.portable.dot_loop { start := 0#usize, «end» := i } a b sum
  let i1 ← vrf_primitives.field.Unreduced.reduce sum1
  ok i1

/-- [ascon_ring_vrf::backend::portable::mul_each]: loop body 0:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.backend.portable.mul_each_loop.body
  {N : Std.Usize} (b : Array primitives.field.Gf128 N)
  (iter : core.ops.range.Range Std.Usize) (a : Array primitives.field.Gf128 N)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 N)) (Array primitives.field.Gf128 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let g ← Array.index_usize a i
    let g1 ← Array.index_usize b i
    let g2 ← backend.portable.mul g g1
    let a1 ← Array.update a i g2
    ok (cont (iter1, a1))

/-- [ascon_ring_vrf::backend::portable::mul_each]: loop 0:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.backend.portable.mul_each_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (a : Array primitives.field.Gf128 N) (b : Array primitives.field.Gf128 N) :
  Result (Array primitives.field.Gf128 N)
  := do
  loop
    (fun (iter1, a1) => backend.portable.mul_each_loop.body b iter1 a1)
    (iter, a)

/-- [ascon_ring_vrf::backend::portable::mul_each]:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.backend.portable.mul_each
  {N : Std.Usize} (a : Array primitives.field.Gf128 N)
  (b : Array primitives.field.Gf128 N) :
  Result (Array primitives.field.Gf128 N)
  := do
  backend.portable.mul_each_loop { start := 0#usize, «end» := N } a b

end ascon_ring_vrf
