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

/-- [vrf_primitives::aes::PARALLEL_BLOCKS]
    Source: 'code/primitives/src/aes.rs' -/
@[global_simps, irreducible] def _root_.vrf_primitives.aes.PARALLEL_BLOCKS : Std.Usize := 8#usize

/-- [vrf_primitives::aes::ROUND_CONSTANTS]
    Source: 'code/primitives/src/aes.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.aes.ROUND_CONSTANTS : Array Std.U32 10#usize :=
  Array.make 10#usize [
    1#u32, 2#u32, 4#u32, 8#u32, 16#u32, 32#u32, 64#u32, 128#u32, 27#u32, 54#u32
    ]

/-- [vrf_primitives::aes::{impl core::clone::Clone for vrf_primitives::aes::Aes<B, KEYS>}::clone]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.Aes.Insts.CoreCloneClone.clone
  {B : Type} {KEYS : Std.Usize} (corecloneCloneInst : core.clone.Clone B)
  (self : aes.Aes B KEYS) :
  Result (aes.Aes B KEYS)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [vrf_primitives::aes::{impl core::clone::Clone for vrf_primitives::aes::Aes<B, KEYS>}]
    Source: 'code/primitives/src/aes.rs' -/
@[reducible]
def _root_.vrf_primitives.aes.Aes.Insts.CoreCloneClone {B : Type} (KEYS : Std.Usize)
  (corecloneCloneInst : core.clone.Clone B) : core.clone.Clone (aes.Aes B KEYS)
  := {
  clone := aes.Aes.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [vrf_primitives::aes::{impl core::marker::Copy for vrf_primitives::aes::Aes<B, KEYS>}]
    Source: 'code/primitives/src/aes.rs' -/
@[reducible]
def _root_.vrf_primitives.aes.Aes.Insts.CoreMarkerCopy {B : Type} (KEYS : Std.Usize)
  (coremarkerCopyInst : core.marker.Copy B) : core.marker.Copy (aes.Aes B KEYS)
  := {
  cloneInst := aes.Aes.Insts.CoreCloneClone KEYS coremarkerCopyInst.cloneInst
}

/-- [vrf_primitives::aes::sub_word]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.sub_word
  {B : Type} (BlockInst : aes.Block B) (word : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U128 word)
  let i1 ← i <<< 32#i32
  let i2 ← lift (UScalar.cast .U128 word)
  let half ← lift (i1 ||| i2)
  let i3 ← half <<< 64#i32
  let i4 ← lift (i3 ||| half)
  let t ← BlockInst.from_bits i4
  let (s, to_slice_mut_back) ←
    lift (Array.to_slice_mut (Array.make 1#usize [ t ]))
  let t1 ← BlockInst.from_bits 0#u128
  let s1 ← BlockInst.last_round s t1
  let state := to_slice_mut_back s1
  let t2 ← Array.index_usize state 0#usize
  let i5 ← BlockInst.to_bits t2
  ok (UScalar.cast .U32 i5)

/-- [vrf_primitives::aes::expand]: loop body 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.expand_loop0.body
  {B : Type} {KEY_BLOCKS : Std.Usize} {KEYS : Std.Usize}
  (key : Array B KEY_BLOCKS) (iter : core.ops.range.Range Std.Usize)
  (keys : Array B KEYS) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array B KEYS))
    (Array B KEYS))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let t ← Array.index_usize key i
    let a ← Array.update keys i t
    ok (cont (iter1, a))

/-- [vrf_primitives::aes::expand]: loop 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.expand_loop0
  {B : Type} {KEY_BLOCKS : Std.Usize} {KEYS : Std.Usize}
  (iter : core.ops.range.Range Std.Usize) (key : Array B KEY_BLOCKS)
  (keys : Array B KEYS) :
  Result (Array B KEYS)
  := do
  loop
    (fun (iter1, keys1) => aes.expand_loop0.body key iter1 keys1)
    (iter, keys)

/-- [vrf_primitives::aes::expand]: loop body 1:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.expand_loop1.body
  {B : Type} (KEY_BLOCKS : Std.Usize) {KEYS : Std.Usize} (BlockInst : aes.Block
  B) (iter : core.ops.range.Range Std.Usize) (keys : Array B KEYS) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array B KEYS))
    (Array B KEYS))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let i1 ← i - 1#usize
    let t ← Array.index_usize keys i1
    let i2 ← BlockInst.to_bits t
    let i3 ← i2 >>> 96#i32
    let i4 ← lift (UScalar.cast .U32 i3)
    let word ← aes.sub_word BlockInst i4
    let i5 ← i % KEY_BLOCKS
    let word1 ←
      if i5 = 0#usize
      then
        do
        let i6 ← lift (core.num.U32.rotate_right word 8#u32)
        let i7 ← i / KEY_BLOCKS
        let i8 ← i7 - 1#usize
        let i9 ← Array.index_usize aes.ROUND_CONSTANTS i8
        ok (i6 ^^^ i9)
      else ok word
    let i6 ← i - KEY_BLOCKS
    let t1 ← Array.index_usize keys i6
    let i7 ← BlockInst.to_bits t1
    let i8 ← lift (UScalar.cast .U128 word1)
    let sums ← lift (i7 ^^^ i8)
    let i9 ← sums <<< 32#i32
    let sums1 ← lift (sums ^^^ i9)
    let i10 ← sums1 <<< 64#i32
    let sums2 ← lift (sums1 ^^^ i10)
    let t2 ← BlockInst.from_bits sums2
    let a ← Array.update keys i t2
    ok (cont (iter1, a))

/-- [vrf_primitives::aes::expand]: loop 1:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.expand_loop1
  {B : Type} (KEY_BLOCKS : Std.Usize) {KEYS : Std.Usize} (BlockInst : aes.Block
  B) (iter : core.ops.range.Range Std.Usize) (keys : Array B KEYS) :
  Result (Array B KEYS)
  := do
  loop
    (fun (iter1, keys1) => aes.expand_loop1.body KEY_BLOCKS BlockInst iter1
      keys1)
    (iter, keys)

/-- [vrf_primitives::aes::expand]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.expand
  {B : Type} {KEY_BLOCKS : Std.Usize} (KEYS : Std.Usize) (BlockInst : aes.Block
  B) (key : Array B KEY_BLOCKS) :
  Result (aes.Aes B KEYS)
  := do
  let t ← BlockInst.from_bits 0#u128
  let keys := Array.repeat KEYS t
  let keys1 ←
    aes.expand_loop0 { start := 0#usize, «end» := KEY_BLOCKS } key keys
  let keys2 ←
    aes.expand_loop1 KEY_BLOCKS BlockInst
      { start := KEY_BLOCKS, «end» := KEYS } keys1
  ok keys2

/-- [vrf_primitives::aes::aes128]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.aes128
  {B : Type} (BlockInst : aes.Block B) (key : B) :
  Result (aes.Aes B 11#usize)
  := do
  aes.expand 11#usize BlockInst (Array.make 1#usize [ key ])

/-- [vrf_primitives::aes::aes256]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.aes256
  {B : Type} (BlockInst : aes.Block B) (low : B) (high : B) :
  Result (aes.Aes B 15#usize)
  := do
  aes.expand 15#usize BlockInst (Array.make 2#usize [ low, high ])

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_parallel]: loop body 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.Aes.encrypt_parallel_loop0.body
  {B : Type} {KEYS : Std.Usize} {N : Std.Usize} (BlockInst : aes.Block B)
  (iter : core.ops.range.Range Std.Usize) (self : aes.Aes B KEYS)
  (blocks : Array B N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (aes.Aes B KEYS) ×
    (Array B N)) ((aes.Aes B KEYS) × (Array B N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, blocks))
  | some i =>
    let t ← Array.index_usize blocks i
    let t1 ← Array.index_usize self 0#usize
    let t2 ← BlockInst.xor t t1
    let a ← Array.update blocks i t2
    ok (cont (iter1, self, a))

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_parallel]: loop 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.Aes.encrypt_parallel_loop0
  {B : Type} {KEYS : Std.Usize} {N : Std.Usize} (BlockInst : aes.Block B)
  (iter : core.ops.range.Range Std.Usize) (self : aes.Aes B KEYS)
  (blocks : Array B N) :
  Result ((aes.Aes B KEYS) × (Array B N))
  := do
  loop
    (fun (iter1, self1, blocks1) => aes.Aes.encrypt_parallel_loop0.body
      BlockInst iter1 self1 blocks1)
    (iter, self, blocks)

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_parallel]: loop body 1:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.Aes.encrypt_parallel_loop1.body
  {B : Type} {KEYS : Std.Usize} {N : Std.Usize} (BlockInst : aes.Block B)
  (iter : core.ops.range.Range Std.Usize) (self : aes.Aes B KEYS)
  (blocks : Array B N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (aes.Aes B KEYS) ×
    (Array B N)) ((aes.Aes B KEYS) × (Array B N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, blocks))
  | some round =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
    let t ← Array.index_usize self round
    let s1 ← BlockInst.round s t
    let blocks1 := to_slice_mut_back s1
    ok (cont (iter1, self, blocks1))

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_parallel]: loop 1:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.Aes.encrypt_parallel_loop1
  {B : Type} {KEYS : Std.Usize} {N : Std.Usize} (BlockInst : aes.Block B)
  (iter : core.ops.range.Range Std.Usize) (self : aes.Aes B KEYS)
  (blocks : Array B N) :
  Result ((aes.Aes B KEYS) × (Array B N))
  := do
  loop
    (fun (iter1, self1, blocks1) => aes.Aes.encrypt_parallel_loop1.body
      BlockInst iter1 self1 blocks1)
    (iter, self, blocks)

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_parallel]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.Aes.encrypt_parallel
  {B : Type} {KEYS : Std.Usize} {N : Std.Usize} (BlockInst : aes.Block B)
  (self : aes.Aes B KEYS) (blocks : Array B N) :
  Result (Array B N)
  := do
  massert (N <= aes.PARALLEL_BLOCKS)
  let (self1, blocks1) ←
    aes.Aes.encrypt_parallel_loop0 BlockInst { start := 0#usize, «end» := N }
      self blocks
  let i ← KEYS - 1#usize
  let (self2, blocks2) ←
    aes.Aes.encrypt_parallel_loop1 BlockInst { start := 1#usize, «end» := i }
      self1 blocks1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks2)
  let i1 ← KEYS - 1#usize
  let t ← Array.index_usize self2 i1
  let s1 ← BlockInst.last_round s t
  ok (to_slice_mut_back s1)

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.Aes.encrypt
  {B : Type} {KEYS : Std.Usize} (BlockInst : aes.Block B)
  (self : aes.Aes B KEYS) (block : B) :
  Result B
  := do
  let a ←
    aes.Aes.encrypt_parallel BlockInst self (Array.make 1#usize [ block ])
  Array.index_usize a 0#usize

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_counters]: loop body 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.Aes.encrypt_counters_loop.body
  {B : Type} (BlockInst : aes.Block B) (nonce : B)
  (iter : core.ops.range.Range Std.Usize) (blocks : Array B 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array B 8#usize))
    (Array B 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← lift (UScalar.cast .U128 i)
    let t ← BlockInst.from_bits i1
    let t1 ← BlockInst.xor nonce t
    let a ← Array.update blocks i t1
    ok (cont (iter1, a))

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_counters]: loop 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.Aes.encrypt_counters_loop
  {B : Type} (BlockInst : aes.Block B) (iter : core.ops.range.Range Std.Usize)
  (nonce : B) (blocks : Array B 8#usize) :
  Result (Array B 8#usize)
  := do
  loop
    (fun (iter1, blocks1) => aes.Aes.encrypt_counters_loop.body BlockInst nonce
      iter1 blocks1)
    (iter, blocks)

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::encrypt_counters]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.Aes.encrypt_counters
  {B : Type} {KEYS : Std.Usize} (BlockInst : aes.Block B)
  (self : aes.Aes B KEYS) (nonce : B) :
  Result (Array B 8#usize)
  := do
  let blocks := Array.repeat 8#usize nonce
  let blocks1 ←
    aes.Aes.encrypt_counters_loop BlockInst
      { start := 0#usize, «end» := aes.PARALLEL_BLOCKS } nonce blocks
  aes.Aes.encrypt_parallel BlockInst self blocks1

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::fill]: loop body 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.Aes.fill_loop.body
  {B : Type} {KEYS : Std.Usize} (BlockInst : aes.Block B)
  (self : aes.Aes B KEYS) (nonce : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : Slice B)
  (blocks : Array B 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice B) × (Array B
    8#usize)) (Slice B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i % aes.PARALLEL_BLOCKS
    let blocks1 ←
      if i1 = 0#usize
      then
        do
        let i2 ← lift (UScalar.cast .U128 i)
        let i3 ← lift (nonce ^^^ i2)
        let t ← BlockInst.from_bits i3
        aes.Aes.encrypt_counters BlockInst self t
      else ok blocks
    let i2 ← i % aes.PARALLEL_BLOCKS
    let t ← Array.index_usize blocks1 i2
    let s ← Slice.update out i t
    ok (cont (iter1, s, blocks1))

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::fill]: loop 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.Aes.fill_loop
  {B : Type} {KEYS : Std.Usize} (BlockInst : aes.Block B)
  (iter : core.ops.range.Range Std.Usize) (self : aes.Aes B KEYS)
  (nonce : Std.U128) (out : Slice B) (blocks : Array B 8#usize) :
  Result (Slice B)
  := do
  loop
    (fun (iter1, out1, blocks1) => aes.Aes.fill_loop.body BlockInst self nonce
      iter1 out1 blocks1)
    (iter, out, blocks)

/-- [vrf_primitives::aes::{vrf_primitives::aes::Aes<B, KEYS>}::fill]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.Aes.fill
  {B : Type} {KEYS : Std.Usize} (BlockInst : aes.Block B)
  (self : aes.Aes B KEYS) (nonce : Std.U128) (out : Slice B) :
  Result (Slice B)
  := do
  let t ← BlockInst.from_bits 0#u128
  let blocks := Array.repeat 8#usize t
  let i := Slice.len out
  aes.Aes.fill_loop BlockInst { start := 0#usize, «end» := i } self nonce out
    blocks

/-- [vrf_primitives::aes::FIRST_ROW]
    Source: 'code/primitives/src/aes.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.aes.FIRST_ROW : Std.U128 := 20203181445841325826244859658495#u128

/-- [vrf_primitives::aes::shift_rows]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.shift_rows (state : Std.U128) : Result Std.U128 := do
  let i ← lift (state &&& aes.FIRST_ROW)
  let i1 ← lift (core.num.U128.rotate_right state 32#u32)
  let i2 ← aes.FIRST_ROW <<< 8#i32
  let i3 ← lift (i1 &&& i2)
  let i4 ← lift (i ||| i3)
  let i5 ← lift (core.num.U128.rotate_right state 64#u32)
  let i6 ← aes.FIRST_ROW <<< 16#i32
  let i7 ← lift (i5 &&& i6)
  let i8 ← lift (i4 ||| i7)
  let i9 ← lift (core.num.U128.rotate_right state 96#u32)
  let i10 ← aes.FIRST_ROW <<< 24#i32
  let i11 ← lift (i9 &&& i10)
  ok (i8 ||| i11)

/-- [vrf_primitives::aes::sbox]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.sbox
  (words : Array Std.U128 8#usize) : Result (Array Std.U128 8#usize) := do
  let b0 ← Array.index_usize words 0#usize
  let b1 ← Array.index_usize words 1#usize
  let b2 ← Array.index_usize words 2#usize
  let b3 ← Array.index_usize words 3#usize
  let b4 ← Array.index_usize words 4#usize
  let b5 ← Array.index_usize words 5#usize
  let b6 ← Array.index_usize words 6#usize
  let b7 ← Array.index_usize words 7#usize
  let u0 ← lift (b4 ^^^ b5)
  let u1 ← lift (b5 ^^^ b6)
  let u2 ← lift (b1 ^^^ b3)
  let u3 ← lift (u1 ^^^ u2)
  let u4 ← lift (u0 ^^^ u3)
  let u5 ← lift (b7 ^^^ u4)
  let u6 ← lift (b6 ^^^ u5)
  let u7 ← lift (b0 ^^^ u6)
  let u8 ← lift (u1 ^^^ u7)
  let u9 ← lift (b2 ^^^ u5)
  let u10 ← lift (u2 ^^^ u9)
  let u11 ← lift (u8 ^^^ u10)
  let u12 ← lift (b3 ^^^ u11)
  let u13 ← lift (u3 ^^^ u12)
  let u14 ← lift (u6 ^^^ u11)
  let u15 ← lift (b7 ^^^ u13)
  let u16 ← lift (u1 ^^^ u14)
  let u17 ← lift (u5 ^^^ u12)
  let u18 ← lift (b1 ^^^ u4)
  let u19 ← lift (u0 ^^^ u14)
  let u20 ← lift (b0 ^^^ u15)
  let m0 ← lift (u5 &&& u7)
  let m1 ← lift (u12 &&& u6)
  let m2 ← lift (u17 &&& b0)
  let m3 ← lift (u0 &&& u10)
  let m4 ← lift (u4 &&& u8)
  let m5 ← lift (u3 &&& u11)
  let m6 ← lift (u13 &&& u14)
  let m7 ← lift (u15 &&& u16)
  let m8 ← lift (b7 &&& u1)
  let d0 ← lift (m6 ^^^ u18)
  let d1 ← lift (m8 ^^^ u20)
  let d2 ← lift (m0 ^^^ d0)
  let d3 ← lift (m1 ^^^ m7)
  let d4 ← lift (d2 ^^^ d3)
  let d5 ← lift (m2 ^^^ u2)
  let d6 ← lift (d1 ^^^ d5)
  let d7 ← lift (d3 ^^^ d6)
  let d8 ← lift (d4 ^^^ d7)
  let d9 ← lift (m3 ^^^ d1)
  let d10 ← lift (m4 ^^^ d0)
  let d11 ← lift (d9 ^^^ d10)
  let d12 ← lift (m5 ^^^ m7)
  let d13 ← lift (u19 ^^^ d12)
  let d14 ← lift (d10 ^^^ d13)
  let d15 ← lift (d11 ^^^ d14)
  let n0 ← lift (d4 &&& d15)
  let n1 ← lift (d8 &&& d14)
  let n2 ← lift (d7 &&& d11)
  let e0 ← lift (d4 ^^^ d14)
  let e1 ← lift (n0 ^^^ n2)
  let e2 ← lift (e0 ^^^ e1)
  let e3 ← lift (d8 ^^^ d11)
  let e4 ← lift (n0 ^^^ n1)
  let e5 ← lift (e3 ^^^ e4)
  let e6 ← lift (e2 ^^^ e5)
  let p0 ← lift (d4 &&& e6)
  let p1 ← lift (d8 &&& e2)
  let p2 ← lift (d7 &&& e5)
  let p3 ← lift (d15 &&& e6)
  let p4 ← lift (d14 &&& e2)
  let p5 ← lift (d11 &&& e5)
  let v0 ← lift (p0 ^^^ p1)
  let v1 ← lift (p0 ^^^ p2)
  let v2 ← lift (v0 ^^^ v1)
  let v3 ← lift (p3 ^^^ p4)
  let v4 ← lift (v2 ^^^ v3)
  let v5 ← lift (p3 ^^^ p5)
  let v6 ← lift (v0 ^^^ v5)
  let v7 ← lift (v3 ^^^ v5)
  let v8 ← lift (v4 ^^^ v6)
  let q0 ← lift (u5 &&& v7)
  let q1 ← lift (u12 &&& v3)
  let q2 ← lift (u17 &&& v5)
  let q3 ← lift (u0 &&& v0)
  let q4 ← lift (u4 &&& v1)
  let q5 ← lift (u3 &&& v2)
  let q6 ← lift (u13 &&& v4)
  let q7 ← lift (u15 &&& v6)
  let q8 ← lift (b7 &&& v8)
  let q9 ← lift (u7 &&& v7)
  let q10 ← lift (u6 &&& v3)
  let q11 ← lift (b0 &&& v5)
  let q12 ← lift (u10 &&& v0)
  let q13 ← lift (u8 &&& v1)
  let q14 ← lift (u11 &&& v2)
  let q15 ← lift (u14 &&& v4)
  let q16 ← lift (u16 &&& v6)
  let q17 ← lift (u1 &&& v8)
  let w0 ← lift (q8 ^^^ q7)
  let w1 ← lift (q3 ^^^ w0)
  let w2 ← lift (q4 ^^^ w1)
  let w3 ← lift (q6 ^^^ q7)
  let w4 ← lift (w2 ^^^ w3)
  let w5 ← lift (q14 ^^^ q15)
  let w6 ← lift (q16 ^^^ w5)
  let w7 ← lift (q13 ^^^ w4)
  let w8 ← lift (w6 ^^^ w7)
  let w9 ← lift (q5 ^^^ w1)
  let w10 ← lift (w8 ^^^ w9)
  let w11 ← lift (q2 ^^^ w0)
  let w12 ← lift (q0 ^^^ w2)
  let w13 ← lift (w10 ^^^ w11)
  let r4 ← lift (w12 ^^^ w13)
  let w14 ← lift (q11 ^^^ r4)
  let w15 ← lift (q12 ^^^ w6)
  let w16 ← lift (q10 ^^^ q16)
  let w17 ← lift (w14 ^^^ w16)
  let r2 ← lift (q1 ^^^ w11)
  let r3 ← lift (q17 ^^^ w17)
  let w18 ← lift (q9 ^^^ w14)
  let w19 ← lift (w15 ^^^ w18)
  let w20 ← lift (q15 ^^^ w15)
  let r7 ← lift (w17 ^^^ w20)
  let r0 ← lift (~~~ w8)
  let r1 ← lift (~~~ w4)
  let r5 ← lift (~~~ w10)
  let r6 ← lift (~~~ w19)
  ok (Array.make 8#usize [ r0, r1, r2, r3, r4, r5, r6, r7 ])

/-- [vrf_primitives::aes::transpose::FOURS]
    Source: 'code/primitives/src/aes.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.aes.transpose.FOURS : Std.U128 :=
  20016609818878733144904388672456953615#u128

/-- [vrf_primitives::aes::transpose::TWOS]
    Source: 'code/primitives/src/aes.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.aes.transpose.TWOS : Std.U128 :=
  68056473384187692692674921486353642291#u128

/-- [vrf_primitives::aes::transpose::ONES]
    Source: 'code/primitives/src/aes.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.aes.transpose.ONES : Std.U128 :=
  113427455640312821154458202477256070485#u128

/-- [vrf_primitives::aes::swap]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.swap
  (words : Array Std.U128 8#usize) (i : Std.Usize) (width : Std.Usize)
  (mask : Std.U128) :
  Result (Array Std.U128 8#usize)
  := do
  let i1 ← Array.index_usize words i
  let i2 ← i1 >>> width
  let i3 ← i + width
  let i4 ← Array.index_usize words i3
  let i5 ← lift (i2 ^^^ i4)
  let difference ← lift (i5 &&& mask)
  let i6 ← difference <<< width
  let i7 ← Array.index_usize words i
  let i8 ← lift (i7 ^^^ i6)
  let words1 ← Array.update words i i8
  let i9 ← i + width
  let i10 ← Array.index_usize words1 i9
  let i11 ← lift (i10 ^^^ difference)
  Array.update words1 i9 i11

/-- [vrf_primitives::aes::transpose]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.transpose
  (words : Array Std.U128 8#usize) : Result (Array Std.U128 8#usize) := do
  let words1 ← aes.swap words 0#usize 1#usize aes.transpose.ONES
  let words2 ← aes.swap words1 2#usize 1#usize aes.transpose.ONES
  let words3 ← aes.swap words2 4#usize 1#usize aes.transpose.ONES
  let words4 ← aes.swap words3 6#usize 1#usize aes.transpose.ONES
  let words5 ← aes.swap words4 0#usize 2#usize aes.transpose.TWOS
  let words6 ← aes.swap words5 1#usize 2#usize aes.transpose.TWOS
  let words7 ← aes.swap words6 4#usize 2#usize aes.transpose.TWOS
  let words8 ← aes.swap words7 5#usize 2#usize aes.transpose.TWOS
  let words9 ← aes.swap words8 0#usize 4#usize aes.transpose.FOURS
  let words10 ← aes.swap words9 1#usize 4#usize aes.transpose.FOURS
  let words11 ← aes.swap words10 2#usize 4#usize aes.transpose.FOURS
  aes.swap words11 3#usize 4#usize aes.transpose.FOURS

/-- [vrf_primitives::aes::sub_bytes]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.sub_bytes
  (words : Array Std.U128 8#usize) : Result (Array Std.U128 8#usize) := do
  let words1 ← aes.transpose words
  let words2 ← aes.sbox words1
  aes.transpose words2

/-- [vrf_primitives::aes::sub_blocks]: loop body 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.sub_blocks_loop0.body
  (blocks : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (all : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← Slice.index_usize blocks i
    let a ← Array.update all i i1
    ok (cont (iter1, a))

/-- [vrf_primitives::aes::sub_blocks]: loop 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.sub_blocks_loop0
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128)
  (all : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, all1) => aes.sub_blocks_loop0.body blocks iter1 all1)
    (iter, all)

/-- [vrf_primitives::aes::sub_blocks]: loop body 1:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.aes.sub_blocks_loop1.body
  (all : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← Array.index_usize all i
    let s ← Slice.update blocks i i1
    ok (cont (iter1, s))

/-- [vrf_primitives::aes::sub_blocks]: loop 1:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.aes.sub_blocks_loop1
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128)
  (all : Array Std.U128 8#usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, blocks1) => aes.sub_blocks_loop1.body all iter1 blocks1)
    (iter, blocks)

/-- [vrf_primitives::aes::sub_blocks]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.sub_blocks (blocks : Slice Std.U128) : Result (Slice Std.U128) := do
  let i := Slice.len blocks
  massert (i <= aes.PARALLEL_BLOCKS)
  let all := Array.repeat 8#usize 0#u128
  let i1 := Slice.len blocks
  let all1 ← aes.sub_blocks_loop0 { start := 0#usize, «end» := i1 } blocks all
  let all2 ← aes.sub_bytes all1
  let i2 := Slice.len blocks
  aes.sub_blocks_loop1 { start := 0#usize, «end» := i2 } blocks all2

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::last_round]: loop body 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.last_round_loop.body
  (key : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← Slice.index_usize blocks i
    let i2 ← aes.shift_rows i1
    let i3 ← lift (i2 ^^^ key)
    let s ← Slice.update blocks i i3
    ok (cont (iter1, s))

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::last_round]: loop 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.last_round_loop
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128)
  (key : Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, blocks1) =>
      U128.Insts.Vrf_primitivesAesBlock.last_round_loop.body key iter1 blocks1)
    (iter, blocks)

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::last_round]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.last_round
  (blocks : Slice Std.U128) (key : Std.U128) : Result (Slice Std.U128) := do
  let blocks1 ← aes.sub_blocks blocks
  let i := Slice.len blocks1
  U128.Insts.Vrf_primitivesAesBlock.last_round_loop
    { start := 0#usize, «end» := i } blocks1 key

/-- [vrf_primitives::aes::double_bytes]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.double_bytes (x : Std.U128) : Result Std.U128 := do
  let i ← x >>> 7#i32
  let carry ← lift (i &&& 1334440654591915542993625911497130241#u128)
  let i1 ← lift (x &&& 169473963133173273960190490760135540607#u128)
  let i2 ← i1 <<< 1#i32
  let i3 ← lift (i2 ^^^ carry)
  let i4 ← carry <<< 1#i32
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← carry <<< 3#i32
  let i7 ← lift (i5 ^^^ i6)
  let i8 ← carry <<< 4#i32
  ok (i7 ^^^ i8)

/-- [vrf_primitives::aes::next_row]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.next_row (x : Std.U128) : Result Std.U128 := do
  let i ← lift (~~~ aes.FIRST_ROW)
  let i1 ← lift (x &&& i)
  let i2 ← i1 >>> 8#i32
  let i3 ← lift (x &&& aes.FIRST_ROW)
  let i4 ← i3 <<< 24#i32
  ok (i2 ||| i4)

/-- [vrf_primitives::aes::mix_columns]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.aes.mix_columns (state : Std.U128) : Result Std.U128 := do
  let i ← aes.next_row state
  let pairs ← lift (state ^^^ i)
  let i1 ← aes.double_bytes pairs
  let i2 ← aes.next_row state
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← aes.next_row pairs
  let i5 ← aes.next_row i4
  ok (i3 ^^^ i5)

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::round]: loop body 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.round_loop.body
  (key : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← Slice.index_usize blocks i
    let i2 ← aes.shift_rows i1
    let i3 ← aes.mix_columns i2
    let i4 ← lift (i3 ^^^ key)
    let s ← Slice.update blocks i i4
    ok (cont (iter1, s))

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::round]: loop 0:
    Source: 'code/primitives/src/aes.rs' -/
@[rust_loop]
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.round_loop
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128)
  (key : Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, blocks1) => U128.Insts.Vrf_primitivesAesBlock.round_loop.body
      key iter1 blocks1)
    (iter, blocks)

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::round]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.round
  (blocks : Slice Std.U128) (key : Std.U128) : Result (Slice Std.U128) := do
  let blocks1 ← aes.sub_blocks blocks
  let i := Slice.len blocks1
  U128.Insts.Vrf_primitivesAesBlock.round_loop { start := 0#usize, «end» := i }
    blocks1 key

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::xor]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.xor
  (self : Std.U128) (other : Std.U128) : Result Std.U128 := do
  ok (self ^^^ other)

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::to_bits]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.to_bits
  (self : Std.U128) : Result Std.U128 := do
  ok self

/-- [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}::from_bits]:
    Source: 'code/primitives/src/aes.rs' -/
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.from_bits
  (bits : Std.U128) : Result Std.U128 := do
  ok bits

/-- Trait implementation: [vrf_primitives::aes::{impl vrf_primitives::aes::Block for u128}]
    Source: 'code/primitives/src/aes.rs' -/
@[reducible]
def _root_.vrf_primitives.U128.Insts.Vrf_primitivesAesBlock : aes.Block Std.U128 := {
  coremarkerCopyInst := core.marker.CopyU128
  from_bits := U128.Insts.Vrf_primitivesAesBlock.from_bits
  to_bits := U128.Insts.Vrf_primitivesAesBlock.to_bits
  xor := U128.Insts.Vrf_primitivesAesBlock.xor
  round := U128.Insts.Vrf_primitivesAesBlock.round
  last_round := U128.Insts.Vrf_primitivesAesBlock.last_round
}

end vrf_primitives
