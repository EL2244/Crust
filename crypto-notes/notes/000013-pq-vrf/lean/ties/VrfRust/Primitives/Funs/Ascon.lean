-- Written by lean/ties/translate.py from the crate vrf-primitives. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Primitives.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace vrf_primitives

/-- [vrf_primitives::ascon::ROUNDS]
    Source: 'code/primitives/src/ascon.rs' -/
@[global_simps, irreducible] def _root_.vrf_primitives.ascon.ROUNDS : Std.Usize := 12#usize

/-- [vrf_primitives::ascon::ROTATIONS]
    Source: 'code/primitives/src/ascon.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.ascon.ROTATIONS : Array (Array Std.U32 2#usize) 5#usize :=
  Array.make 5#usize [
    Array.make 2#usize [ 19#u32, 28#u32 ],
    Array.make 2#usize [ 61#u32, 39#u32 ], Array.make 2#usize [ 1#u32, 6#u32 ],
    Array.make 2#usize [ 10#u32, 17#u32 ], Array.make 2#usize [ 7#u32, 41#u32 ]
    ]

/-- [vrf_primitives::ascon::round_constant]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.round_constant (round : Std.Usize) : Result Std.U64 := do
  massert (round < ascon.ROUNDS)
  let i ← lift (UScalar.cast .U64 round)
  let i1 ← 15#u64 * i
  240#u64 - i1

/-- [vrf_primitives::ascon::{impl vrf_primitives::ascon::Lane for u64}::add_rotations]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.U64.Insts.Vrf_primitivesAsconLane.add_rotations
  (self : Std.U64) (a : Std.U32) (b : Std.U32) : Result Std.U64 := do
  let i ← lift (core.num.U64.rotate_right self a)
  let i1 ← lift (self ^^^ i)
  let i2 ← lift (core.num.U64.rotate_right self b)
  ok (i1 ^^^ i2)

/-- [vrf_primitives::ascon::{impl vrf_primitives::ascon::Lane for u64}::not]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.U64.Insts.Vrf_primitivesAsconLane.not
  (self : Std.U64) : Result Std.U64 := do
  ok (~~~ self)

/-- [vrf_primitives::ascon::{impl vrf_primitives::ascon::Lane for u64}::and]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.U64.Insts.Vrf_primitivesAsconLane.and
  (self : Std.U64) (other : Std.U64) : Result Std.U64 := do
  ok (self &&& other)

/-- [vrf_primitives::ascon::{impl vrf_primitives::ascon::Lane for u64}::xor]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.U64.Insts.Vrf_primitivesAsconLane.xor
  (self : Std.U64) (other : Std.U64) : Result Std.U64 := do
  ok (self ^^^ other)

/-- [vrf_primitives::ascon::{impl vrf_primitives::ascon::Lane for u64}::from_bits]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.U64.Insts.Vrf_primitivesAsconLane.from_bits
  (bits : Std.U64) : Result Std.U64 := do
  ok bits

/-- Trait implementation: [vrf_primitives::ascon::{impl vrf_primitives::ascon::Lane for u64}]
    Source: 'code/primitives/src/ascon.rs' -/
@[reducible]
def _root_.vrf_primitives.U64.Insts.Vrf_primitivesAsconLane : ascon.Lane Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  from_bits := U64.Insts.Vrf_primitivesAsconLane.from_bits
  xor := U64.Insts.Vrf_primitivesAsconLane.xor
  and := U64.Insts.Vrf_primitivesAsconLane.and
  not := U64.Insts.Vrf_primitivesAsconLane.not
  add_rotations := U64.Insts.Vrf_primitivesAsconLane.add_rotations
}

/-- [vrf_primitives::ascon::{impl core::clone::Clone for vrf_primitives::ascon::State<L>}::clone]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.Insts.CoreCloneClone.clone
  {L : Type} (corecloneCloneInst : core.clone.Clone L) (self : ascon.State L) :
  Result (ascon.State L)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [vrf_primitives::ascon::{impl core::clone::Clone for vrf_primitives::ascon::State<L>}]
    Source: 'code/primitives/src/ascon.rs' -/
@[reducible]
def _root_.vrf_primitives.ascon.State.Insts.CoreCloneClone {L : Type} (corecloneCloneInst :
  core.clone.Clone L) : core.clone.Clone (ascon.State L) := {
  clone := ascon.State.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [vrf_primitives::ascon::{impl core::marker::Copy for vrf_primitives::ascon::State<L>}]
    Source: 'code/primitives/src/ascon.rs' -/
@[reducible]
def _root_.vrf_primitives.ascon.State.Insts.CoreMarkerCopy {L : Type} (coremarkerCopyInst :
  core.marker.Copy L) : core.marker.Copy (ascon.State L) := {
  cloneInst := ascon.State.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [vrf_primitives::ascon::chi]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.chi
  {L : Type} (LaneInst : ascon.Lane L) (a : L) (b : L) (c : L) : Result L := do
  let t ← LaneInst.not b
  let t1 ← LaneInst.and t c
  LaneInst.xor a t1

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::linear_squared]: loop body 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.ascon.State.linear_squared_loop.body
  {L : Type} (LaneInst : ascon.Lane L) (n : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : ascon.State L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (ascon.State L))
    (ascon.State L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let t ← Array.index_usize self i
    let a ← Array.index_usize ascon.ROTATIONS i
    let i1 ← Array.index_usize a 0#usize
    let i2 ← i1 <<< n
    let i3 ← i2 % 64#u32
    let a1 ← Array.index_usize ascon.ROTATIONS i
    let i4 ← Array.index_usize a1 1#usize
    let i5 ← i4 <<< n
    let i6 ← i5 % 64#u32
    let t1 ← LaneInst.add_rotations t i3 i6
    let a2 ← Array.update self i t1
    ok (cont (iter1, a2))

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::linear_squared]: loop 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop]
def _root_.vrf_primitives.ascon.State.linear_squared_loop
  {L : Type} (LaneInst : ascon.Lane L) (iter : core.ops.range.Range Std.Usize)
  (self : ascon.State L) (n : Std.U32) :
  Result (ascon.State L)
  := do
  loop
    (fun (iter1, self1) => ascon.State.linear_squared_loop.body LaneInst n
      iter1 self1)
    (iter, self)

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::linear_squared]:
    Source: 'code/primitives/src/ascon.rs' -/
@[reducible]
def _root_.vrf_primitives.ascon.State.linear_squared
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L) (n : Std.U32) :
  Result (ascon.State L)
  := do
  ascon.State.linear_squared_loop LaneInst
    { start := 0#usize, «end» := 5#usize } self n

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::linear]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.linear
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L) :
  Result (ascon.State L)
  := do
  ascon.State.linear_squared LaneInst self 0#u32

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::sbox]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.sbox
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L) :
  Result (ascon.State L)
  := do
  let t ← Array.index_usize self 0#usize
  let t1 ← Array.index_usize self 4#usize
  let a ← LaneInst.xor t t1
  let b ← Array.index_usize self 1#usize
  let t2 ← Array.index_usize self 2#usize
  let t3 ← Array.index_usize self 1#usize
  let c ← LaneInst.xor t2 t3
  let d ← Array.index_usize self 3#usize
  let t4 ← Array.index_usize self 4#usize
  let t5 ← Array.index_usize self 3#usize
  let e ← LaneInst.xor t4 t5
  let a1 ← ascon.chi LaneInst a b c
  let b1 ← ascon.chi LaneInst b c d
  let c1 ← ascon.chi LaneInst c d e
  let d1 ← ascon.chi LaneInst d e a
  let e1 ← ascon.chi LaneInst e a b
  let t6 ← LaneInst.xor a1 e1
  let t7 ← LaneInst.xor b1 a1
  let t8 ← LaneInst.not c1
  let t9 ← LaneInst.xor d1 c1
  ok (Array.make 5#usize [ t6, t7, t8, t9, e1 ])

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::add_constant]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.add_constant
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L)
  (round : Std.Usize) :
  Result (ascon.State L)
  := do
  let t ← Array.index_usize self 2#usize
  let i ← ascon.round_constant round
  let t1 ← LaneInst.from_bits i
  let t2 ← LaneInst.xor t t1
  let a ← Array.update self 2#usize t2
  ok a

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::forwards]: loop body 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.ascon.State.forwards_loop.body
  {L : Type} (LaneInst : ascon.Lane L) (iter : core.ops.range.Range Std.Usize)
  (self : ascon.State L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (ascon.State L))
    (ascon.State L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some round =>
    let self1 ← ascon.State.add_constant LaneInst self round
    let self2 ← ascon.State.sbox LaneInst self1
    let self3 ← ascon.State.linear LaneInst self2
    ok (cont (iter1, self3))

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::forwards]: loop 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop]
def _root_.vrf_primitives.ascon.State.forwards_loop
  {L : Type} (LaneInst : ascon.Lane L) (iter : core.ops.range.Range Std.Usize)
  (self : ascon.State L) :
  Result (ascon.State L)
  := do
  loop
    (fun (iter1, self1) => ascon.State.forwards_loop.body LaneInst iter1 self1)
    (iter, self)

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::forwards]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.forwards
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L)
  (start : Std.Usize) («end» : Std.Usize) :
  Result (ascon.State L)
  := do
  massert («end» <= ascon.ROUNDS)
  ascon.State.forwards_loop LaneInst { start, «end» } self

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::inverse_linear]: loop body 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.ascon.State.inverse_linear_loop.body
  {L : Type} (LaneInst : ascon.Lane L) (iter : core.ops.range.Range Std.U32)
  (self : ascon.State L) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (ascon.State L))
    (ascon.State L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done self)
  | some n =>
    let self1 ← ascon.State.linear_squared LaneInst self n
    ok (cont (iter1, self1))

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::inverse_linear]: loop 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop]
def _root_.vrf_primitives.ascon.State.inverse_linear_loop
  {L : Type} (LaneInst : ascon.Lane L) (iter : core.ops.range.Range Std.U32)
  (self : ascon.State L) :
  Result (ascon.State L)
  := do
  loop
    (fun (iter1, self1) => ascon.State.inverse_linear_loop.body LaneInst iter1
      self1)
    (iter, self)

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::inverse_linear]:
    Source: 'code/primitives/src/ascon.rs' -/
@[reducible]
def _root_.vrf_primitives.ascon.State.inverse_linear
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L) :
  Result (ascon.State L)
  := do
  ascon.State.inverse_linear_loop LaneInst { start := 0#u32, «end» := 6#u32 }
    self

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::inverse_sbox]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.inverse_sbox
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L) :
  Result (ascon.State L)
  := do
  let t ← Array.index_usize self 0#usize
  let t1 ← Array.index_usize self 4#usize
  let a ← LaneInst.xor t t1
  let t2 ← Array.index_usize self 2#usize
  let c ← LaneInst.not t2
  let e ← Array.index_usize self 4#usize
  let t3 ← Array.index_usize self 1#usize
  let b ← LaneInst.xor t3 a
  let t4 ← Array.index_usize self 3#usize
  let d ← LaneInst.xor t4 c
  let t5 ← ascon.chi LaneInst c d e
  let a1 ← ascon.chi LaneInst a b t5
  let t6 ← ascon.chi LaneInst d e a
  let b1 ← ascon.chi LaneInst b c t6
  let t7 ← ascon.chi LaneInst e a b
  let c1 ← ascon.chi LaneInst c d t7
  let t8 ← ascon.chi LaneInst a b c
  let d1 ← ascon.chi LaneInst d e t8
  let t9 ← ascon.chi LaneInst b c d
  let e1 ← ascon.chi LaneInst e a t9
  let e2 ← LaneInst.xor e1 d1
  let t10 ← LaneInst.xor a1 e2
  let t11 ← LaneInst.xor c1 b1
  ok (Array.make 5#usize [ t10, b1, t11, d1, e2 ])

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::backwards]: loop body 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.ascon.State.backwards_loop.body
  {L : Type} (LaneInst : ascon.Lane L) (start : Std.Usize)
  (self : ascon.State L) (round : Std.Usize) :
  Result (ControlFlow ((ascon.State L) × Std.Usize) (ascon.State L))
  := do
  if round > start
  then
    let round1 ← round - 1#usize
    let self1 ← ascon.State.inverse_linear LaneInst self
    let self2 ← ascon.State.inverse_sbox LaneInst self1
    let self3 ← ascon.State.add_constant LaneInst self2 round1
    ok (cont (self3, round1))
  else ok (done self)

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::backwards]: loop 0:
    Source: 'code/primitives/src/ascon.rs' -/
@[rust_loop]
def _root_.vrf_primitives.ascon.State.backwards_loop
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L)
  (start : Std.Usize) (round : Std.Usize) :
  Result (ascon.State L)
  := do
  loop
    (fun (self1, round1) => ascon.State.backwards_loop.body LaneInst start
      self1 round1)
    (self, round)

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::backwards]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.backwards
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L)
  (start : Std.Usize) («end» : Std.Usize) :
  Result (ascon.State L)
  := do
  massert («end» <= ascon.ROUNDS)
  ascon.State.backwards_loop LaneInst self start «end»

/-- [vrf_primitives::ascon::{vrf_primitives::ascon::State<L>}::xor]:
    Source: 'code/primitives/src/ascon.rs' -/
def _root_.vrf_primitives.ascon.State.xor
  {L : Type} (LaneInst : ascon.Lane L) (self : ascon.State L)
  (other : ascon.State L) :
  Result (ascon.State L)
  := do
  let t ← Array.index_usize self 0#usize
  let t1 ← Array.index_usize other 0#usize
  let t2 ← LaneInst.xor t t1
  let t3 ← Array.index_usize self 1#usize
  let t4 ← Array.index_usize other 1#usize
  let t5 ← LaneInst.xor t3 t4
  let t6 ← Array.index_usize self 2#usize
  let t7 ← Array.index_usize other 2#usize
  let t8 ← LaneInst.xor t6 t7
  let t9 ← Array.index_usize self 3#usize
  let t10 ← Array.index_usize other 3#usize
  let t11 ← LaneInst.xor t9 t10
  let t12 ← Array.index_usize self 4#usize
  let t13 ← Array.index_usize other 4#usize
  let t14 ← LaneInst.xor t12 t13
  ok (Array.make 5#usize [ t2, t5, t8, t11, t14 ])

end vrf_primitives
