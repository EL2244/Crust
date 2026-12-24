-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.Bits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::rng::numbers]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/rng.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.rng.numbers_loop.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some i =>
    let s := alloc.vec.Vec.deref bytes
    let i1 ← 16#usize * i
    let i2 ← bits.load_number s i1
    let numbers1 ← alloc.vec.Vec.push numbers i2
    ok (cont (iter1, numbers1))

/-- [rotatable_vrf::rng::numbers]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/rng.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.rng.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (numbers : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, numbers1) => rng.numbers_loop.body bytes iter1 numbers1)
    (iter, numbers)

/-- [rotatable_vrf::rng::numbers]:
    Source: 'designs/d-sys-transparency/rust/src/rng.rs' -/
def _root_.rotatable_vrf.rng.numbers
  {G : Type} (CryptoRngInst : rng.CryptoRng G) (rng1 : G) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U128) error.Error) × G)
  := do
  let i ← 16#usize * count
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (r, rng2, s1) ← CryptoRngInst.fill rng1 s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let numbers := alloc.vec.Vec.with_capacity Std.U128 count
    let bytes1 := deref_mut_back s1
    let numbers1 ←
      rng.numbers_loop { start := 0#usize, «end» := count } bytes1 numbers
    ok (core.result.Result.Ok numbers1, rng2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U128) (core.convert.FromSame error.Error) residual
    ok (r1, rng2)

end rotatable_vrf
