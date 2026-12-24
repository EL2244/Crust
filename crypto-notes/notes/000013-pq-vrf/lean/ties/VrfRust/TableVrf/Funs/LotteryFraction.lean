-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::lottery::fraction::{impl core::clone::Clone for table_vrf::lottery::fraction::Fraction}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Fraction.Insts.CoreCloneClone.clone
  (self : lottery.fraction.Fraction) : Result lottery.fraction.Fraction := do
  ok self

/-- Trait implementation: [table_vrf::lottery::fraction::{impl core::clone::Clone for table_vrf::lottery::fraction::Fraction}]
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[reducible]
def _root_.table_vrf.lottery.fraction.Fraction.Insts.CoreCloneClone : core.clone.Clone
  lottery.fraction.Fraction := {
  clone := lottery.fraction.Fraction.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::fraction::{impl core::marker::Copy for table_vrf::lottery::fraction::Fraction}]
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[reducible]
def _root_.table_vrf.lottery.fraction.Fraction.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.fraction.Fraction := {
  cloneInst := lottery.fraction.Fraction.Insts.CoreCloneClone
}

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::ZERO]
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.fraction.Fraction.ZERO : lottery.fraction.Fraction :=
  let a := Array.repeat 4#usize 0#u64
  a

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::from_ratio]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.fraction.Fraction.from_ratio_loop.body
  (denominator : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (remainder : Std.U128) (limbs : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × (Array
    Std.U64 4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let remainder1 ← remainder <<< 64#i32
    let i1 ← remainder1 / denominator
    let i2 ← 3#usize - i
    let i3 ← lift (UScalar.cast .U64 i1)
    let a ← Array.update limbs i2 i3
    let remainder2 ← remainder1 % denominator
    ok (cont (iter1, remainder2, a))

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::from_ratio]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.fraction.Fraction.from_ratio_loop
  (iter : core.ops.range.Range Std.Usize) (remainder : Std.U128)
  (denominator : Std.U128) (limbs : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, remainder1, limbs1) =>
      lottery.fraction.Fraction.from_ratio_loop.body denominator iter1
      remainder1 limbs1)
    (iter, remainder, limbs)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::from_ratio]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Fraction.from_ratio
  (numerator : Std.U32) (denominator : Std.U32) :
  Result lottery.fraction.Fraction
  := do
  let remainder ← lift (core.convert.num.FromU128U32.from numerator)
  let denominator1 ← lift (core.convert.num.FromU128U32.from denominator)
  let limbs := Array.repeat 4#usize 0#u64
  let limbs1 ←
    lottery.fraction.Fraction.from_ratio_loop
      { start := 0#usize, «end» := 4#usize } remainder denominator1 limbs
  ok limbs1

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::from_node]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.fraction.Fraction.from_node_loop.body
  (iter : core.ops.range.Range Std.Usize) (node1 : node.Node Std.U32)
  (limbs : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (node.Node Std.U32) ×
    (Array Std.U64 4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← 6#usize - i1
    let i3 ← Array.index_usize node1 i2
    let i4 ← lift (core.convert.num.FromU64U32.from i3)
    let i5 ← i4 <<< 32#i32
    let i6 ← 2#usize * i
    let i7 ← 7#usize - i6
    let i8 ← Array.index_usize node1 i7
    let i9 ← lift (core.convert.num.FromU64U32.from i8)
    let i10 ← lift (i5 ||| i9)
    let a ← Array.update limbs i i10
    ok (cont (iter1, node1, a))

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::from_node]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.fraction.Fraction.from_node_loop
  (iter : core.ops.range.Range Std.Usize) (node1 : node.Node Std.U32)
  (limbs : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, node2, limbs1) =>
      lottery.fraction.Fraction.from_node_loop.body iter1 node2 limbs1)
    (iter, node1, limbs)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::from_node]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Fraction.from_node
  (node1 : node.Node Std.U32) : Result lottery.fraction.Fraction := do
  let limbs := Array.repeat 4#usize 0#u64
  let limbs1 ←
    lottery.fraction.Fraction.from_node_loop
      { start := 0#usize, «end» := 4#usize } node1 limbs
  ok limbs1

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::top]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Fraction.top
  (self : lottery.fraction.Fraction) : Result Std.U64 := do
  Array.index_usize self 3#usize

/-- [table_vrf::lottery::fraction::multiply_add]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.multiply_add
  (a : Std.U64) (b : Std.U64) (c : Std.U64) (d : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (core.convert.num.FromU128U64.from a)
  let i1 ← lift (core.convert.num.FromU128U64.from b)
  let i2 ← i * i1
  let i3 ← lift (core.convert.num.FromU128U64.from c)
  let i4 ← i2 + i3
  let i5 ← lift (core.convert.num.FromU128U64.from d)
  let wide ← i4 + i5
  let i6 ← lift (UScalar.cast .U64 wide)
  let i7 ← wide >>> 64#i32
  let i8 ← lift (UScalar.cast .U64 i7)
  ok (i6, i8)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::floor_times]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.fraction.Fraction.floor_times_loop.body
  (factor : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : lottery.fraction.Fraction) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    lottery.fraction.Fraction × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carry)
  | some i =>
    let i1 ← Array.index_usize self i
    let (_, carry1) ← lottery.fraction.multiply_add i1 factor 0#u64 carry
    ok (cont (iter1, self, carry1))

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::floor_times]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.fraction.Fraction.floor_times_loop
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Fraction)
  (factor : Std.U64) (carry : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, self1, carry1) =>
      lottery.fraction.Fraction.floor_times_loop.body factor iter1 self1
      carry1)
    (iter, self, carry)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::floor_times]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[reducible]
def _root_.table_vrf.lottery.fraction.Fraction.floor_times
  (self : lottery.fraction.Fraction) (factor : Std.U64) : Result Std.U64 := do
  lottery.fraction.Fraction.floor_times_loop
    { start := 0#usize, «end» := 4#usize } self factor 0#u64

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Mask}::new]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Mask.new
  (condition : Bool) : Result lottery.fraction.Mask := do
  let i ← lift (UScalar.cast_fromBool .U64 condition)
  let i1 ← core.num.U64.wrapping_neg i
  let i2 ← core.hint.black_box i1
  ok i2

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::is_below]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.fraction.Fraction.is_below_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Fraction)
  (other : lottery.fraction.Fraction) (borrow : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    lottery.fraction.Fraction × lottery.fraction.Fraction × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done borrow)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize other i
    let (difference, first) ← lift (core.num.U64.overflowing_sub i1 i2)
    let i3 ← lift (UScalar.cast_fromBool .U64 borrow)
    let (_, second) ← lift (core.num.U64.overflowing_sub difference i3)
    ok (cont (iter1, self, other, first || second))

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::is_below]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.fraction.Fraction.is_below_loop
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Fraction)
  (other : lottery.fraction.Fraction) (borrow : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, self1, other1, borrow1) =>
      lottery.fraction.Fraction.is_below_loop.body iter1 self1 other1 borrow1)
    (iter, self, other, borrow)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::is_below]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Fraction.is_below
  (self : lottery.fraction.Fraction) (other : lottery.fraction.Fraction) :
  Result lottery.fraction.Mask
  := do
  let borrow ←
    lottery.fraction.Fraction.is_below_loop
      { start := 0#usize, «end» := 4#usize } self other false
  lottery.fraction.Mask.new borrow

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::times]: loop body 1:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.fraction.Fraction.times_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : lottery.fraction.Fraction) (other : lottery.fraction.Fraction)
  (wide : Array Std.U64 8#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    lottery.fraction.Fraction × lottery.fraction.Fraction × (Array Std.U64
    8#usize) × Std.U64) (lottery.fraction.Fraction × lottery.fraction.Fraction
    × (Array Std.U64 8#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, other, wide, carry))
  | some j =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize other j
    let i3 ← i + j
    let i4 ← Array.index_usize wide i3
    let (low, high) ← lottery.fraction.multiply_add i1 i2 i4 carry
    let i5 ← i + j
    let a ← Array.update wide i5 low
    ok (cont (iter1, self, other, a, high))

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::times]: loop 1:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.fraction.Fraction.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Fraction)
  (other : lottery.fraction.Fraction) (wide : Array Std.U64 8#usize)
  (i : Std.Usize) (carry : Std.U64) :
  Result (lottery.fraction.Fraction × lottery.fraction.Fraction × (Array
    Std.U64 8#usize) × Std.U64)
  := do
  loop
    (fun (iter1, self1, other1, wide1, carry1) =>
      lottery.fraction.Fraction.times_loop0_loop0.body i iter1 self1 other1
      wide1 carry1)
    (iter, self, other, wide, carry)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::times]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.fraction.Fraction.times_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Fraction)
  (other : lottery.fraction.Fraction) (wide : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    lottery.fraction.Fraction × lottery.fraction.Fraction × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let (self1, other1, wide1, carry) ←
      lottery.fraction.Fraction.times_loop0_loop0
        { start := 0#usize, «end» := 4#usize } self other wide i 0#u64
    let i1 ← i + 4#usize
    let a ← Array.update wide1 i1 carry
    ok (cont (iter1, self1, other1, a))

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::times]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.fraction.Fraction.times_loop0
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Fraction)
  (other : lottery.fraction.Fraction) (wide : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, self1, other1, wide1) =>
      lottery.fraction.Fraction.times_loop0.body iter1 self1 other1 wide1)
    (iter, self, other, wide)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Fraction}::times]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Fraction.times
  (self : lottery.fraction.Fraction) (other : lottery.fraction.Fraction) :
  Result lottery.fraction.Fraction
  := do
  let wide := Array.repeat 8#usize 0#u64
  let wide1 ←
    lottery.fraction.Fraction.times_loop0
      { start := 0#usize, «end» := 4#usize } self other wide
  let i ← Array.index_usize wide1 4#usize
  let i1 ← Array.index_usize wide1 5#usize
  let i2 ← Array.index_usize wide1 6#usize
  let i3 ← Array.index_usize wide1 7#usize
  ok (Array.make 4#usize [ i, i1, i2, i3 ])

/-- [table_vrf::lottery::fraction::{impl core::clone::Clone for table_vrf::lottery::fraction::Mask}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Mask.Insts.CoreCloneClone.clone
  (self : lottery.fraction.Mask) : Result lottery.fraction.Mask := do
  ok self

/-- Trait implementation: [table_vrf::lottery::fraction::{impl core::clone::Clone for table_vrf::lottery::fraction::Mask}]
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[reducible]
def _root_.table_vrf.lottery.fraction.Mask.Insts.CoreCloneClone : core.clone.Clone
  lottery.fraction.Mask := {
  clone := lottery.fraction.Mask.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::fraction::{impl core::marker::Copy for table_vrf::lottery::fraction::Mask}]
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[reducible]
def _root_.table_vrf.lottery.fraction.Mask.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.fraction.Mask := {
  cloneInst := lottery.fraction.Mask.Insts.CoreCloneClone
}

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Mask}::select]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.fraction.Mask.select_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Mask)
  (if_set : lottery.fraction.Fraction) (if_clear : lottery.fraction.Fraction)
  (limbs : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lottery.fraction.Mask
    × lottery.fraction.Fraction × lottery.fraction.Fraction × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let i1 ← Array.index_usize if_set i
    let i2 ← lift (self &&& i1)
    let i3 ← lift (~~~ self)
    let i4 ← Array.index_usize if_clear i
    let i5 ← lift (i3 &&& i4)
    let i6 ← lift (i2 ||| i5)
    let a ← Array.update limbs i i6
    ok (cont (iter1, self, if_set, if_clear, a))

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Mask}::select]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.fraction.Mask.select_loop
  (iter : core.ops.range.Range Std.Usize) (self : lottery.fraction.Mask)
  (if_set : lottery.fraction.Fraction) (if_clear : lottery.fraction.Fraction)
  (limbs : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, self1, if_set1, if_clear1, limbs1) =>
      lottery.fraction.Mask.select_loop.body iter1 self1 if_set1 if_clear1
      limbs1)
    (iter, self, if_set, if_clear, limbs)

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Mask}::select]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Mask.select
  (self : lottery.fraction.Mask) (if_set : lottery.fraction.Fraction)
  (if_clear : lottery.fraction.Fraction) :
  Result lottery.fraction.Fraction
  := do
  let limbs := Array.repeat 4#usize 0#u64
  let limbs1 ←
    lottery.fraction.Mask.select_loop { start := 0#usize, «end» := 4#usize }
      self if_set if_clear limbs
  ok limbs1

/-- [table_vrf::lottery::fraction::{table_vrf::lottery::fraction::Mask}::bit]:
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
def _root_.table_vrf.lottery.fraction.Mask.bit
  (self : lottery.fraction.Mask) : Result Std.U32 := do
  let i ← lift (self &&& 1#u64)
  ok (UScalar.cast .U32 i)

end table_vrf
