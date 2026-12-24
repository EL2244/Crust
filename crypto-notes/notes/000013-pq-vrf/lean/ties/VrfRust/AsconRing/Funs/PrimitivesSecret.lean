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

/-- [ascon_ring_vrf::primitives::secret::{ascon_ring_vrf::primitives::secret::SecretBuffer<T>}::filled]:
    Source: 'designs/d-ring/rust/src/primitives/secret.rs' -/
def _root_.ascon_ring_vrf.primitives.secret.SecretBuffer.filled
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (value : T) (len : Std.Usize) :
  Result (primitives.secret.SecretBuffer T)
  := do
  let v ← alloc.vec.from_elem coremarkerCopyInst.cloneInst value len
  ok v

/-- [ascon_ring_vrf::primitives::secret::mask]:
    Source: 'designs/d-ring/rust/src/primitives/secret.rs' -/
def _root_.ascon_ring_vrf.primitives.secret.mask (bit : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_sub 0#u64 bit)
  core.hint.black_box i

/-- [ascon_ring_vrf::primitives::secret::equal_mask]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/secret.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.secret.equal_mask_loop.body
  {N : Std.Usize} (a : Array Std.U64 N) (b : Array Std.U64 N)
  (iter : core.ops.range.Range Std.Usize) (difference : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done difference)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let difference1 ← lift (difference ||| i3)
    ok (cont (iter1, difference1))

/-- [ascon_ring_vrf::primitives::secret::equal_mask]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/secret.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.secret.equal_mask_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 N)
  (b : Array Std.U64 N) (difference : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, difference1) => primitives.secret.equal_mask_loop.body a b
      iter1 difference1)
    (iter, difference)

/-- [ascon_ring_vrf::primitives::secret::equal_mask]:
    Source: 'designs/d-ring/rust/src/primitives/secret.rs' -/
def _root_.ascon_ring_vrf.primitives.secret.equal_mask
  {N : Std.Usize} (a : Array Std.U64 N) (b : Array Std.U64 N) :
  Result Std.U64
  := do
  let difference ←
    primitives.secret.equal_mask_loop { start := 0#usize, «end» := N } a b
      0#u64
  let i ← lift (core.num.U64.wrapping_sub 0#u64 difference)
  let i1 ← lift (difference ||| i)
  let i2 ← i1 >>> 63#i32
  let i3 ← primitives.secret.mask i2
  ok (~~~ i3)

end ascon_ring_vrf
