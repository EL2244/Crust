-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Hash
import VrfRust.LatticeVrf.Funs.Pack
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.U256
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::function::scale_to_digits]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.scale_to_digits (w : u256.U256) : Result u256.U256 := do
  let u ← u256.U256.Insts.CoreConvertFromU64.from params.COFACTOR
  let u1 ← u256.U256.Insts.CoreOpsArithMulU256U256.mul w u
  let i ← params.VALUE_BITS - params.DIGIT_BITS
  u256.U256.Insts.CoreOpsBitShrU32U256.shr u1 i

/-- [lattice_vrf::function::SCALAR_BYTES]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.function.SCALAR_BYTES : Std.Usize := 25#usize

/-- [lattice_vrf::function::LIMBS]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.function.LIMBS : Std.Usize := 8#usize

/-- [lattice_vrf::function::LIMB_BITS]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.function.LIMB_BITS : Std.U32 := 25#u32

/-- [lattice_vrf::function::join_limbs]: loop body 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.join_limbs_loop.body
  (sums : Array Std.I64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (total : u256.U256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × u256.U256) u256.U256)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some limb =>
    let u ← u256.U256.Insts.CoreOpsBitShlU32U256.shl total function.LIMB_BITS
    let i ← function.LIMBS - 1#usize
    let i1 ← i - limb
    let i2 ← Array.index_usize sums i1
    let u1 ← u256.U256.Insts.CoreConvertFromI64.from i2
    let total1 ← u256.U256.Insts.CoreOpsArithAddU256U256.add u u1
    ok (cont (iter1, total1))

/-- [lattice_vrf::function::join_limbs]: loop 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.join_limbs_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 8#usize)
  (total : u256.U256) :
  Result u256.U256
  := do
  loop
    (fun (iter1, total1) => function.join_limbs_loop.body sums iter1 total1)
    (iter, total)

/-- [lattice_vrf::function::join_limbs]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.join_limbs (sums : Array Std.I64 8#usize) : Result u256.U256 := do
  let total ←
    function.join_limbs_loop { start := 0#usize, «end» := function.LIMBS } sums
      u256.U256.ZERO
  u256.U256.truncate total params.VALUE_BITS

/-- [lattice_vrf::function::inner_product]: loop body 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.inner_product_loop.body
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some n =>
    let i ← Array.index_usize a n
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Array.index_usize b n
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← i1 * i3
    let sum1 ← sum + i4
    ok (cont (iter1, sum1))

/-- [lattice_vrf::function::inner_product]: loop 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.inner_product_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (b : Array Std.I32 256#usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => function.inner_product_loop.body a b iter1 sum1)
    (iter, sum)

/-- [lattice_vrf::function::inner_product]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[reducible]
def _root_.lattice_vrf.function.inner_product
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize) :
  Result Std.I64
  := do
  function.inner_product_loop { start := 0#usize, «end» := ring.DEGREE } a b
    0#i64

/-- [lattice_vrf::function::coefficient_map]: loop body 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.coefficient_map_loop0.body
  (z : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (map : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done map)
  | some n =>
    let i1 ← i - n
    let i2 ← Array.index_usize z i1
    let a ← Array.update map n i2
    ok (cont (iter1, a))

/-- [lattice_vrf::function::coefficient_map]: loop 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.coefficient_map_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.I32 256#usize)
  (i : Std.Usize) (map : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, map1) => function.coefficient_map_loop0.body z i iter1 map1)
    (iter, map)

/-- [lattice_vrf::function::coefficient_map]: loop body 1:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.coefficient_map_loop1.body
  (z : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (map : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done map)
  | some n =>
    let i1 ← ring.DEGREE + i
    let i2 ← i1 - n
    let i3 ← Array.index_usize z i2
    let i4 ← -. i3
    let a ← Array.update map n i4
    ok (cont (iter1, a))

/-- [lattice_vrf::function::coefficient_map]: loop 1:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.coefficient_map_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.I32 256#usize)
  (i : Std.Usize) (map : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, map1) => function.coefficient_map_loop1.body z i iter1 map1)
    (iter, map)

/-- [lattice_vrf::function::coefficient_map]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.coefficient_map
  (z : Array Std.I32 256#usize) (i : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  let map := Array.repeat 256#usize 0#i32
  let i1 ← i + 1#usize
  let map1 ←
    function.coefficient_map_loop0 { start := 0#usize, «end» := i1 } z i map
  let i2 ← i + 1#usize
  function.coefficient_map_loop1 { start := i2, «end» := ring.DEGREE } z i map1

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop body 2:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.HashedInput.dot_loop0_loop0_loop0.body
  (self : function.HashedInput) (l : Std.Usize) (i : Std.Usize)
  (column : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 8#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    8#usize) 4#usize)) (function.HashedInput × (Array (Array Std.I64 8#usize)
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some limb =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.I32 256#usize) 8#usize)) self.b l
    let a1 ← Array.index_usize a limb
    let i1 ← function.inner_product a1 column
    let a2 ← Array.index_usize sums i
    let i2 ← Array.index_usize a2 limb
    let i3 ← i2 + i1
    let (a3, index_mut_back) ← Array.index_mut_usize sums i
    let a4 ← Array.update a3 limb i3
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop 2:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.HashedInput.dot_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : function.HashedInput)
  (sums : Array (Array Std.I64 8#usize) 4#usize) (l : Std.Usize)
  (i : Std.Usize) (column : Array Std.I32 256#usize) :
  Result (function.HashedInput × (Array (Array Std.I64 8#usize) 4#usize))
  := do
  loop
    (fun (iter1, sums1) => function.HashedInput.dot_loop0_loop0_loop0.body self
      l i column iter1 sums1)
    (iter, sums)

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop body 1:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.HashedInput.dot_loop0_loop0.body
  (z : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : function.HashedInput)
  (sums : Array (Array Std.I64 8#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × function.HashedInput
    × (Array (Array Std.I64 8#usize) 4#usize)) (function.HashedInput × (Array
    (Array Std.I64 8#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some i =>
    let a ← Slice.index_usize z l
    let column ← function.coefficient_map a i
    let (self1, sums1) ←
      function.HashedInput.dot_loop0_loop0_loop0
        { start := 0#usize, «end» := function.LIMBS } self sums l i column
    ok (cont (iter1, self1, sums1))

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop 1:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.HashedInput.dot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : function.HashedInput)
  (z : Slice (Array Std.I32 256#usize))
  (sums : Array (Array Std.I64 8#usize) 4#usize) (l : Std.Usize) :
  Result (function.HashedInput × (Array (Array Std.I64 8#usize) 4#usize))
  := do
  loop
    (fun (iter1, self1, sums1) => function.HashedInput.dot_loop0_loop0.body z l
      iter1 self1 sums1)
    (iter, self, sums)

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop body 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.HashedInput.dot_loop0.body
  (z : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (self : function.HashedInput) (sums : Array (Array Std.I64 8#usize) 4#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × function.HashedInput
    × (Array (Array Std.I64 8#usize) 4#usize)) (Array (Array Std.I64 8#usize)
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let (self1, sums1) ←
      function.HashedInput.dot_loop0_loop0
        { start := 0#usize, «end» := params.SCALARS } self z sums l
    ok (cont (iter1, self1, sums1))

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.HashedInput.dot_loop0
  (iter : core.ops.range.Range Std.Usize) (self : function.HashedInput)
  (z : Slice (Array Std.I32 256#usize))
  (sums : Array (Array Std.I64 8#usize) 4#usize) :
  Result (Array (Array Std.I64 8#usize) 4#usize)
  := do
  loop
    (fun (iter1, self1, sums1) => function.HashedInput.dot_loop0.body z iter1
      self1 sums1)
    (iter, self, sums)

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop body 3:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.HashedInput.dot_loop1.body
  (sums : Array (Array Std.I64 8#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (value : Array u256.U256 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array u256.U256
    4#usize)) (Array u256.U256 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let a ← Array.index_usize sums i
    let u ← function.join_limbs a
    let a1 ← Array.update value i u
    ok (cont (iter1, a1))

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]: loop 3:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.HashedInput.dot_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 8#usize) 4#usize)
  (value : Array u256.U256 4#usize) :
  Result (Array u256.U256 4#usize)
  := do
  loop
    (fun (iter1, value1) => function.HashedInput.dot_loop1.body sums iter1
      value1)
    (iter, value)

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::dot]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.HashedInput.dot
  (self : function.HashedInput) (z : Slice (Array Std.I32 256#usize)) :
  Result (Array u256.U256 4#usize)
  := do
  let a := Array.repeat 8#usize 0#i64
  let sums := Array.repeat 4#usize a
  let i ← Array.index_usize params.RANKS 6#usize
  let sums1 ←
    function.HashedInput.dot_loop0 { start := 0#usize, «end» := i } self z sums
  let value := Array.repeat 4#usize u256.U256.ZERO
  function.HashedInput.dot_loop1 { start := 0#usize, «end» := params.SCALARS }
    sums1 value

/-- [lattice_vrf::function::_]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.function._ : Result Unit := do
  let i ← lift (UScalar.cast .U32 function.SCALAR_BYTES)
  let i1 ← 8#u32 * i
  massert (i1 = params.VALUE_BITS)
  let i2 ← lift (UScalar.cast .U32 function.LIMBS)
  let i3 ← i2 * function.LIMB_BITS
  massert (i3 = params.VALUE_BITS)

/-- [lattice_vrf::function::_#1]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.function.__1 : Result Unit := do
  let i ← Array.index_usize params.RANKS 6#usize
  let i1 ← i * ring.DEGREE
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← lift (IScalar.cast .I64 params.MAX_QUOTIENT)
  let i4 ← i2 * i3
  let i5 ← 63#u32 - function.LIMB_BITS
  let i6 ← 1#i64 <<< i5
  massert (i4 < i6)

/-- [lattice_vrf::function::{impl core::clone::Clone for lattice_vrf::function::Output}::clone]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.Output.Insts.CoreCloneClone.clone
  (self : function.Output) : Result function.Output := do
  ok self

/-- Trait implementation: [lattice_vrf::function::{impl core::clone::Clone for lattice_vrf::function::Output}]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[reducible]
def _root_.lattice_vrf.function.Output.Insts.CoreCloneClone : core.clone.Clone function.Output
  := {
  clone := function.Output.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [lattice_vrf::function::{impl core::marker::Copy for lattice_vrf::function::Output}]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[reducible]
def _root_.lattice_vrf.function.Output.Insts.CoreMarkerCopy : core.marker.Copy function.Output
  := {
  cloneInst := function.Output.Insts.CoreCloneClone
}

/-- Trait implementation: [lattice_vrf::function::{impl core::marker::StructuralPartialEq for lattice_vrf::function::Output}]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[reducible]
def _root_.lattice_vrf.function.Output.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq function.Output := {
}

/-- [lattice_vrf::function::{impl core::cmp::PartialEq<lattice_vrf::function::Output> for lattice_vrf::function::Output}::eq]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.Output.Insts.CoreCmpPartialEqOutput.eq
  (self : function.Output) (other : function.Output) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self other

/-- Trait implementation: [lattice_vrf::function::{impl core::cmp::PartialEq<lattice_vrf::function::Output> for lattice_vrf::function::Output}]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[reducible]
impl_def function.Output.Insts.CoreCmpPartialEqOutput : core.cmp.PartialEq
  function.Output function.Output := {
  eq := function.Output.Insts.CoreCmpPartialEqOutput.eq
  ne := core.cmp.PartialEq.ne.trait_default
    function.Output.Insts.CoreCmpPartialEqOutput
}

/-- [lattice_vrf::function::{impl core::cmp::Eq for lattice_vrf::function::Output}::assert_fields_are_eq]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.Output.Insts.CoreCmpEq.assert_fields_are_eq
  (self : function.Output) : Result Unit := do
  ok ()

/-- Trait implementation: [lattice_vrf::function::{impl core::cmp::Eq for lattice_vrf::function::Output}]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[reducible]
def _root_.lattice_vrf.function.Output.Insts.CoreCmpEq : core.cmp.Eq function.Output := {
  partialEqInst := function.Output.Insts.CoreCmpPartialEqOutput
  assert_fields_are_eq := function.Output.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [lattice_vrf::function::{lattice_vrf::function::Output}::as_bytes]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.Output.as_bytes
  (self : function.Output) : Result (Array Std.U8 32#usize) := do
  ok self

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::output]: loop body 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.HashedInput.output_loop.body
  (value : Array u256.U256 4#usize) (iter : core.ops.range.Range Std.Usize)
  (digits : Array Std.I64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    4#usize)) (Array Std.I64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some i =>
    let u ← Array.index_usize value i
    let u1 ← function.scale_to_digits u
    let i1 ← u256.U256.bits u1 0#u32 params.DIGIT_BITS
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a ← Array.update digits i i2
    ok (cont (iter1, a))

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::output]: loop 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.HashedInput.output_loop
  (iter : core.ops.range.Range Std.Usize) (value : Array u256.U256 4#usize)
  (digits : Array Std.I64 4#usize) :
  Result (Array Std.I64 4#usize)
  := do
  loop
    (fun (iter1, digits1) => function.HashedInput.output_loop.body value iter1
      digits1)
    (iter, digits)

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::output]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.HashedInput.output
  (self : function.HashedInput) (value : Array u256.U256 4#usize) :
  Result function.Output
  := do
  let digits := Array.repeat 4#usize 0#i64
  let digits1 ←
    function.HashedInput.output_loop
      { start := 0#usize, «end» := params.SCALARS } value digits
  let s ← lift (Array.to_slice digits1)
  let i ← lift (UScalar.cast .Usize params.DIGIT_BITS)
  let packed ← pack.pack (alloc.vec.Vec.new Std.U8) s i
  let output := Array.repeat 32#usize 0#u8
  let s1 := alloc.vec.Vec.deref packed
  let s2 ← hash.InputHash.stream self.hash hash.OUTPUT s1
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut output)
  let (_, s4) ← hash.Stream.fill s2 s3
  let output1 := to_slice_mut_back s4
  ok output1

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::new]: loop body 1:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.HashedInput.new_loop0_loop0.body
  (k : Std.Usize) (coefficient : u256.U256)
  (iter : core.ops.range.Range Std.Usize)
  (b : alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.I32 256#usize) 8#usize))) (alloc.vec.Vec (Array (Array Std.I32
    256#usize) 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some limb =>
    let i ← lift (UScalar.cast .U32 limb)
    let i1 ← i * function.LIMB_BITS
    let bits ← u256.U256.bits coefficient i1 function.LIMB_BITS
    let i2 ← k / ring.DEGREE
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.I32 256#usize) 8#usize)) b i2
    let i3 ← k % ring.DEGREE
    let (a1, index_mut_back1) ← Array.index_mut_usize a limb
    let i4 ← lift (UScalar.hcast .I32 bits)
    let a2 ← Array.update a1 i3 i4
    let a3 := index_mut_back1 a2
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::new]: loop 1:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.HashedInput.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (b : alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize)) (k : Std.Usize)
  (coefficient : u256.U256) :
  Result (alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize))
  := do
  loop
    (fun (iter1, b1) => function.HashedInput.new_loop0_loop0.body k coefficient
      iter1 b1)
    (iter, b)

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::new]: loop body 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.function.HashedInput.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (b : alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize))) (alloc.vec.Vec
    (Array (Array Std.I32 256#usize) 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k =>
    let bytes := Array.repeat 32#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := function.SCALAR_BYTES }
    let (stream1, s1) ← hash.Stream.fill stream s
    let bytes1 := index_mut_back s1
    let coefficient ← u256.U256.from_le_bytes bytes1
    let b1 ←
      function.HashedInput.new_loop0_loop0
        { start := 0#usize, «end» := function.LIMBS } b k coefficient
    ok (cont (iter1, stream1, b1))

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::new]: loop 0:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[rust_loop]
def _root_.lattice_vrf.function.HashedInput.new_loop0
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (b : alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize))
  := do
  loop
    (fun (iter1, stream1, b1) => function.HashedInput.new_loop0.body iter1
      stream1 b1)
    (iter, stream, b)

/-- [lattice_vrf::function::{lattice_vrf::function::HashedInput}::new]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.HashedInput.new
  (key : keys.PublicKey) (input : Slice Std.U8) :
  Result function.HashedInput
  := do
  let hash1 ← hash.KeyHash.with_input key.hash input
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let stream ← hash.InputHash.stream hash1 hash.INPUT s
  let a := Array.repeat 256#usize 0#i32
  let a1 := Array.repeat 8#usize a
  let i ← Array.index_usize params.RANKS 6#usize
  let b ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize (core.clone.CloneArray
      256#usize core.clone.CloneI32)) a1 i
  let i1 ← Array.index_usize params.RANKS 6#usize
  let i2 ← i1 * ring.DEGREE
  let b1 ←
    function.HashedInput.new_loop0 { start := 0#usize, «end» := i2 } stream b
  ok { hash := hash1, b := b1 }

end lattice_vrf
