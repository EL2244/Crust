-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Ct
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::prove::gauss::coin]:
    Source: 'designs/d-lattice/rust/src/prove/gauss.rs' -/
def _root_.lattice_vrf.prove.gauss.coin
  (coins : hash.Stream) : Result (Std.U128 × hash.Stream) := do
  let bytes := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let (coins1, s1) ← hash.Stream.fill coins s
  let bytes1 := to_slice_mut_back s1
  let i ← lift (core.num.U128.from_le_bytes bytes1)
  ok (i, coins1)

/-- [lattice_vrf::prove::gauss::sample]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/gauss.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.gauss.sample_loop.body
  (tails : Slice Std.U128) (u : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (size : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some i =>
    let i1 ← u >>> 1#i32
    let i2 ← Slice.index_usize tails i
    let i3 ← lift (core.num.U128.wrapping_sub i1 i2)
    let i4 ← i3 >>> 127#i32
    let i5 ← lift (UScalar.hcast .I64 i4)
    let size1 ← size + i5
    ok (cont (iter1, size1))

/-- [lattice_vrf::prove::gauss::sample]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/gauss.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.gauss.sample_loop
  (iter : core.ops.range.Range Std.Usize) (tails : Slice Std.U128)
  (u : Std.U128) (size : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, size1) => prove.gauss.sample_loop.body tails u iter1 size1)
    (iter, size)

/-- [lattice_vrf::prove::gauss::sample]:
    Source: 'designs/d-lattice/rust/src/prove/gauss.rs' -/
def _root_.lattice_vrf.prove.gauss.sample
  (tails : Slice Std.U128) (coins : hash.Stream) :
  Result (Std.I32 × hash.Stream)
  := do
  let (u, coins1) ← prove.gauss.coin coins
  let i := Slice.len tails
  let size ←
    prove.gauss.sample_loop { start := 0#usize, «end» := i } tails u 0#i64
  let i1 ← lift (UScalar.cast .U64 u)
  let c ← ct.Choice.odd i1
  let i2 ← -. size
  let i3 ← ct.Choice.select c i2 size
  let i4 ← lift (IScalar.cast .I32 i3)
  ok (i4, coins1)

end lattice_vrf
