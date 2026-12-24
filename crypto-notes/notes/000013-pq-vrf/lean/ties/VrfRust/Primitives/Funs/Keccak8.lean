-- Written by lean/ties/translate.py from the crate vrf-primitives. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Primitives.Types
import VrfRust.Primitives.Funs.Keccak
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace vrf_primitives

/-- [vrf_primitives::keccak8::STREAMS]
    Source: 'code/primitives/src/keccak8.rs' -/
@[global_simps, irreducible] def _root_.vrf_primitives.keccak8.STREAMS : Std.Usize := 8#usize

/-- [vrf_primitives::keccak8::RATE]
    Source: 'code/primitives/src/keccak8.rs' -/
@[global_simps, irreducible] def _root_.vrf_primitives.keccak8.RATE : Std.Usize := 21#usize

/-- [vrf_primitives::keccak8::{impl core::clone::Clone for vrf_primitives::keccak8::States}::clone]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.States.Insts.CoreCloneClone.clone
  (self : keccak8.States) : Result keccak8.States := do
  ok self

/-- Trait implementation: [vrf_primitives::keccak8::{impl core::clone::Clone for vrf_primitives::keccak8::States}]
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.States.Insts.CoreCloneClone : core.clone.Clone keccak8.States := {
  clone := keccak8.States.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [vrf_primitives::keccak8::{impl core::marker::Copy for vrf_primitives::keccak8::States}]
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.States.Insts.CoreMarkerCopy : core.marker.Copy keccak8.States := {
  cloneInst := keccak8.States.Insts.CoreCloneClone
}

/-- [vrf_primitives::keccak8::parities]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.parities_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (a : keccak8.States)
  (c : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keccak8.States ×
    (Array Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some x =>
    let a1 ← Array.index_usize a x
    let i1 ← Array.index_usize a1 i
    let i2 ← x + 5#usize
    let a2 ← Array.index_usize a i2
    let i3 ← Array.index_usize a2 i
    let i4 ← lift (i1 ^^^ i3)
    let i5 ← x + 10#usize
    let a3 ← Array.index_usize a i5
    let i6 ← Array.index_usize a3 i
    let i7 ← lift (i4 ^^^ i6)
    let i8 ← x + 15#usize
    let a4 ← Array.index_usize a i8
    let i9 ← Array.index_usize a4 i
    let i10 ← lift (i7 ^^^ i9)
    let i11 ← x + 20#usize
    let a5 ← Array.index_usize a i11
    let i12 ← Array.index_usize a5 i
    let i13 ← lift (i10 ^^^ i12)
    let a6 ← Array.update c x i13
    ok (cont (iter1, a, a6))

/-- [vrf_primitives::keccak8::parities]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.parities_loop
  (iter : core.ops.range.Range Std.Usize) (a : keccak8.States) (i : Std.Usize)
  (c : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, a1, c1) => keccak8.parities_loop.body i iter1 a1 c1)
    (iter, a, c)

/-- [vrf_primitives::keccak8::parities]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.parities
  (a : keccak8.States) (i : Std.Usize) : Result (Array Std.U64 5#usize) := do
  let c := Array.repeat 5#usize 0#u64
  keccak8.parities_loop { start := 0#usize, «end» := 5#usize } a i c

/-- [vrf_primitives::keccak8::row]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.row_loop0.body
  (Y : Std.Usize) (c : Array Std.U64 5#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : keccak8.States)
  (b : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keccak8.States ×
    (Array Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some x =>
    let i1 ← 3#usize * Y
    let i2 ← x + i1
    let «from» ← i2 % 5#usize
    let i3 ← «from» + 4#usize
    let i4 ← i3 % 5#usize
    let i5 ← Array.index_usize c i4
    let i6 ← «from» + 1#usize
    let i7 ← i6 % 5#usize
    let i8 ← Array.index_usize c i7
    let i9 ← lift (core.num.U64.rotate_left i8 1#u32)
    let d ← lift (i5 ^^^ i9)
    let i10 ← 5#usize * x
    let i11 ← «from» + i10
    let a1 ← Array.index_usize a i11
    let i12 ← Array.index_usize a1 i
    let i13 ← lift (i12 ^^^ d)
    let i14 ← 5#usize * x
    let i15 ← «from» + i14
    let i16 ← Array.index_usize keccak.RHO i15
    let i17 ← lift (core.num.U64.rotate_left i13 i16)
    let a2 ← Array.update b x i17
    ok (cont (iter1, a, a2))

/-- [vrf_primitives::keccak8::row]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.row_loop0
  (Y : Std.Usize) (iter : core.ops.range.Range Std.Usize) (a : keccak8.States)
  (c : Array Std.U64 5#usize) (i : Std.Usize) (b : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, a1, b1) => keccak8.row_loop0.body Y c i iter1 a1 b1)
    (iter, a, b)

/-- [vrf_primitives::keccak8::row]: loop body 1:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.row_loop1.body
  (Y : Std.Usize) (i : Std.Usize) (b : Array Std.U64 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : keccak8.States) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keccak8.States)
    keccak8.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i1 ← Array.index_usize b x
    let i2 ← x + 1#usize
    let i3 ← i2 % 5#usize
    let i4 ← Array.index_usize b i3
    let i5 ← lift (~~~ i4)
    let i6 ← x + 2#usize
    let i7 ← i6 % 5#usize
    let i8 ← Array.index_usize b i7
    let i9 ← lift (i5 &&& i8)
    let i10 ← 5#usize * Y
    let i11 ← x + i10
    let (a, index_mut_back) ← Array.index_mut_usize out i11
    let i12 ← lift (i1 ^^^ i9)
    let a1 ← Array.update a i i12
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [vrf_primitives::keccak8::row]: loop 1:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.row_loop1
  (Y : Std.Usize) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : keccak8.States) (b : Array Std.U64 5#usize) :
  Result keccak8.States
  := do
  loop
    (fun (iter1, out1) => keccak8.row_loop1.body Y i b iter1 out1)
    (iter, out)

/-- [vrf_primitives::keccak8::row]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.row
  (Y : Std.Usize) (a : keccak8.States) (c : Array Std.U64 5#usize)
  (i : Std.Usize) (out : keccak8.States) :
  Result keccak8.States
  := do
  let b := Array.repeat 5#usize 0#u64
  let b1 ← keccak8.row_loop0 Y { start := 0#usize, «end» := 5#usize } a c i b
  keccak8.row_loop1 Y { start := 0#usize, «end» := 5#usize } i out b1

/-- [vrf_primitives::keccak8::round]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.round_loop.body
  (a : keccak8.States) (rc : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : keccak8.States) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keccak8.States)
    keccak8.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let c ← keccak8.parities a i
    let out1 ← keccak8.row 0#usize a c i out
    let out2 ← keccak8.row 1#usize a c i out1
    let out3 ← keccak8.row 2#usize a c i out2
    let out4 ← keccak8.row 3#usize a c i out3
    let out5 ← keccak8.row 4#usize a c i out4
    let a1 ← Array.index_usize out5 0#usize
    let i1 ← Array.index_usize a1 i
    let i2 ← lift (i1 ^^^ rc)
    let (a2, index_mut_back) ← Array.index_mut_usize out5 0#usize
    let a3 ← Array.update a2 i i2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [vrf_primitives::keccak8::round]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.round_loop
  (iter : core.ops.range.Range Std.Usize) (a : keccak8.States) (rc : Std.U64)
  (out : keccak8.States) :
  Result keccak8.States
  := do
  loop
    (fun (iter1, out1) => keccak8.round_loop.body a rc iter1 out1)
    (iter, out)

/-- [vrf_primitives::keccak8::round]:
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.round
  (a : keccak8.States) (rc : Std.U64) (out : keccak8.States) :
  Result keccak8.States
  := do
  keccak8.round_loop { start := 0#usize, «end» := keccak8.STREAMS } a rc out

/-- [vrf_primitives::keccak8::permute]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.permute_loop.body
  (iter : core.ops.range.Range Std.Usize) (states : keccak8.States)
  (e : keccak8.States) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keccak8.States ×
    keccak8.States) keccak8.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done states)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize keccak.RC i1
    let e1 ← keccak8.round states i2 e
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize keccak.RC i4
    let states1 ← keccak8.round e1 i5 states
    ok (cont (iter1, states1, e1))

/-- [vrf_primitives::keccak8::permute]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.permute_loop
  (iter : core.ops.range.Range Std.Usize) (states : keccak8.States)
  (e : keccak8.States) :
  Result keccak8.States
  := do
  loop
    (fun (iter1, states1, e1) => keccak8.permute_loop.body iter1 states1 e1)
    (iter, states, e)

/-- [vrf_primitives::keccak8::permute]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.permute (states : keccak8.States) : Result keccak8.States := do
  let a := Array.repeat 8#usize 0#u64
  let a1 := Array.repeat 25#usize a
  keccak8.permute_loop { start := 0#usize, «end» := 12#usize } states a1

/-- [vrf_primitives::keccak8::{impl vrf_primitives::keccak8::Permute for vrf_primitives::keccak8::Portable}::permute]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute.permute
  (states : keccak8.States) : Result keccak8.States := do
  keccak8.permute states

/-- Trait implementation: [vrf_primitives::keccak8::{impl vrf_primitives::keccak8::Permute for vrf_primitives::keccak8::Portable}]
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute : keccak8.Permute
  keccak8.Portable := {
  permute := keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute.permute
}

/-- [vrf_primitives::keccak8::{impl core::clone::Clone for vrf_primitives::keccak8::Xof8}::clone]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Xof8.Insts.CoreCloneClone.clone
  (self : keccak8.Xof8) : Result keccak8.Xof8 := do
  let s ← keccak8.States.Insts.CoreCloneClone.clone self.states
  let i ← lift (core.clone.impls.CloneUsize.clone self.pos)
  ok { states := s, pos := i }

/-- Trait implementation: [vrf_primitives::keccak8::{impl core::clone::Clone for vrf_primitives::keccak8::Xof8}]
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.Xof8.Insts.CoreCloneClone : core.clone.Clone keccak8.Xof8 := {
  clone := keccak8.Xof8.Insts.CoreCloneClone.clone
}

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::shake128]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Xof8.shake128 : Result keccak8.Xof8 := do
  let a := Array.repeat 8#usize 0#u64
  let a1 := Array.repeat 25#usize a
  ok { states := a1, pos := 0#usize }

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::xor]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.Xof8.xor_loop.body
  («at» : Std.Usize) (words : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (self : keccak8.Xof8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keccak8.Xof8)
    keccak8.Xof8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize words i
    let a := self.states
    let a1 ← Array.index_usize a «at»
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i2 ^^^ i1)
    let (a2, index_mut_back) ← Array.index_mut_usize a «at»
    let a3 ← Array.update a2 i i3
    let a4 := index_mut_back a3
    ok (cont (iter1, { self with states := a4 }))

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::xor]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.Xof8.xor_loop
  (iter : core.ops.range.Range Std.Usize) (self : keccak8.Xof8)
  («at» : Std.Usize) (words : Array Std.U64 8#usize) :
  Result keccak8.Xof8
  := do
  loop
    (fun (iter1, self1) => keccak8.Xof8.xor_loop.body «at» words iter1 self1)
    (iter, self)

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::xor]:
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.Xof8.xor
  (self : keccak8.Xof8) («at» : Std.Usize) (words : Array Std.U64 8#usize) :
  Result keccak8.Xof8
  := do
  keccak8.Xof8.xor_loop { start := 0#usize, «end» := keccak8.STREAMS } self
    «at» words

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::absorb]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Xof8.absorb
  {P : Type} (PermuteInst : keccak8.Permute P) (self : keccak8.Xof8)
  (words : Array Std.U64 8#usize) :
  Result keccak8.Xof8
  := do
  let self1 ← keccak8.Xof8.xor self self.pos words
  let i ← self1.pos + 1#usize
  if i = keccak8.RATE
  then
    let s ← PermuteInst.permute self1.states
    ok { states := s, pos := 0#usize }
  else ok { self1 with pos := i }

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::absorb_stripe]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.Xof8.absorb_stripe_loop.body
  (stripe : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let s ← lift (Array.to_slice stripe)
    let i1 ← 8#usize * i
    let i2 ← keccak.load s i1
    let a ← Array.update words i i2
    ok (cont (iter1, a))

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::absorb_stripe]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.Xof8.absorb_stripe_loop
  (iter : core.ops.range.Range Std.Usize) (stripe : Array Std.U8 64#usize)
  (words : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, words1) => keccak8.Xof8.absorb_stripe_loop.body stripe iter1
      words1)
    (iter, words)

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::absorb_stripe]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Xof8.absorb_stripe
  {P : Type} (PermuteInst : keccak8.Permute P) (self : keccak8.Xof8)
  (stripe : Array Std.U8 64#usize) :
  Result keccak8.Xof8
  := do
  let words := Array.repeat 8#usize 0#u64
  let words1 ←
    keccak8.Xof8.absorb_stripe_loop
      { start := 0#usize, «end» := keccak8.STREAMS } stripe words
  keccak8.Xof8.absorb PermuteInst self words1

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::finish_with]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.Xof8.finish_with_loop.body
  (words : Array Std.U64 8#usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let i1 ← Array.index_usize words i
    let i2 ← 8#usize * len
    let i3 ← 1#u64 <<< i2
    let i4 ← i3 - 1#u64
    let i5 ← lift (i1 &&& i4)
    let i6 ← 8#usize * len
    let i7 ← 31#u64 <<< i6
    let i8 ← lift (i5 ^^^ i7)
    let a ← Array.update last i i8
    ok (cont (iter1, a))

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::finish_with]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.Xof8.finish_with_loop
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 8#usize)
  (len : Std.Usize) (last : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, last1) => keccak8.Xof8.finish_with_loop.body words len iter1
      last1)
    (iter, last)

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::finish_with]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Xof8.finish_with
  (self : keccak8.Xof8) (words : Array Std.U64 8#usize) (len : Std.Usize) :
  Result keccak8.Stream8
  := do
  massert (len < 8#usize)
  let last := Array.repeat 8#usize 0#u64
  let last1 ←
    keccak8.Xof8.finish_with_loop
      { start := 0#usize, «end» := keccak8.STREAMS } words len last
  let self1 ← keccak8.Xof8.xor self self.pos last1
  let i ← keccak8.RATE - 1#usize
  let i1 ← 1#u64 <<< 63#i32
  let a := Array.repeat 8#usize i1
  let self2 ← keccak8.Xof8.xor self1 i a
  ok { states := self2.states, pos := keccak8.RATE }

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Xof8}::finish]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Xof8.finish (self : keccak8.Xof8) : Result keccak8.Stream8 := do
  let a := Array.repeat 8#usize 0#u64
  keccak8.Xof8.finish_with self a 0#usize

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Stream8}::squeeze]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Stream8.squeeze
  {P : Type} (PermuteInst : keccak8.Permute P) (self : keccak8.Stream8) :
  Result ((Array Std.U64 8#usize) × keccak8.Stream8)
  := do
  let (s, i) ←
    if self.pos = keccak8.RATE
    then do
         let s1 ← PermuteInst.permute self.states
         ok (s1, 0#usize)
    else ok (self.states, self.pos)
  let words ← Array.index_usize s i
  let i1 ← i + 1#usize
  ok (words, { states := s, pos := i1 })

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Stream8}::squeeze_stripe]: loop body 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak8.Stream8.squeeze_stripe_loop.body
  (words : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (stripe : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done stripe)
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut stripe)
    let i1 ← 8#usize * i
    let i2 ← Array.index_usize words i
    let s1 ← keccak.store s i1 i2
    let stripe1 := to_slice_mut_back s1
    ok (cont (iter1, stripe1))

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Stream8}::squeeze_stripe]: loop 0:
    Source: 'code/primitives/src/keccak8.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak8.Stream8.squeeze_stripe_loop
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 8#usize)
  (stripe : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, stripe1) => keccak8.Stream8.squeeze_stripe_loop.body words
      iter1 stripe1)
    (iter, stripe)

/-- [vrf_primitives::keccak8::{vrf_primitives::keccak8::Stream8}::squeeze_stripe]:
    Source: 'code/primitives/src/keccak8.rs' -/
def _root_.vrf_primitives.keccak8.Stream8.squeeze_stripe
  {P : Type} (PermuteInst : keccak8.Permute P) (self : keccak8.Stream8) :
  Result ((Array Std.U8 64#usize) × keccak8.Stream8)
  := do
  let (words, self1) ← keccak8.Stream8.squeeze PermuteInst self
  let stripe := Array.repeat 64#usize 0#u8
  let stripe1 ←
    keccak8.Stream8.squeeze_stripe_loop
      { start := 0#usize, «end» := keccak8.STREAMS } words stripe
  ok (stripe1, self1)

end vrf_primitives
