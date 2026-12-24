-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.AsconMod
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf320
import VrfRust.Rotatable.Funs.ListCircuit
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::ascon::circuit::add]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.add_loop.body
  (start : Std.Usize) (terms : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (Slice Std.U32)) (list.circuit.Builder × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (builder, state))
  | some i =>
    let i1 ← start + i
    let i2 ← Slice.index_usize state i1
    let i3 ← Slice.index_usize terms i
    let (i4, builder1) ← list.circuit.Builder.xor builder i2 i3
    let i5 ← start + i
    let s ← Slice.update state i5 i4
    ok (cont (iter1, builder1, s))

/-- [rotatable_vrf::ascon::circuit::add]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.add_loop
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (start : Std.Usize) (terms : Slice Std.U32) :
  Result (list.circuit.Builder × (Slice Std.U32))
  := do
  loop
    (fun (iter1, builder1, state1) => ascon.circuit.add_loop.body start terms
      iter1 builder1 state1)
    (iter, builder, state)

/-- [rotatable_vrf::ascon::circuit::add]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
def _root_.rotatable_vrf.ascon.circuit.add
  (builder : list.circuit.Builder) (state : Slice Std.U32) (start : Std.Usize)
  (terms : Slice Std.U32) :
  Result (list.circuit.Builder × (Slice Std.U32))
  := do
  let i := Slice.len terms
  ascon.circuit.add_loop { start := 0#usize, «end» := i } builder state start
    terms

/-- [rotatable_vrf::ascon::circuit::add_constant]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.add_constant_loop.body
  (constant : field.gf320.Gf320) (iter : core.ops.range.Range Std.Usize)
  (builder : list.circuit.Builder) (state : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (Slice Std.U32)) (list.circuit.Builder × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (builder, state))
  | some i =>
    let b ← field.gf320.Gf320.bit constant i
    let b1 ← bits.Bit.is_set b
    if b1
    then
      let i1 ← Slice.index_usize state i
      let (i2, builder1) ← list.circuit.Builder.not builder i1
      let s ← Slice.update state i i2
      ok (cont (iter1, builder1, s))
    else ok (cont (iter1, builder, state))

/-- [rotatable_vrf::ascon::circuit::add_constant]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.add_constant_loop
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (constant : field.gf320.Gf320) :
  Result (list.circuit.Builder × (Slice Std.U32))
  := do
  loop
    (fun (iter1, builder1, state1) => ascon.circuit.add_constant_loop.body
      constant iter1 builder1 state1)
    (iter, builder, state)

/-- [rotatable_vrf::ascon::circuit::add_constant]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[reducible]
def _root_.rotatable_vrf.ascon.circuit.add_constant
  (builder : list.circuit.Builder) (state : Slice Std.U32)
  (constant : field.gf320.Gf320) :
  Result (list.circuit.Builder × (Slice Std.U32))
  := do
  ascon.circuit.add_constant_loop
    { start := 0#usize, «end» := field.gf320.Gf320.BITS } builder state
    constant

/-- [rotatable_vrf::ascon::circuit::sum_of_four]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.sum_of_four_loop.body
  (state : Slice Std.U32) (columns : Slice field.gf320.Gf320) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (sum : Option Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (Option Std.U32)) ((Option Std.U32) × list.circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, builder))
  | some i =>
    let g ← Slice.index_usize columns i
    let b ← field.gf320.Gf320.bit g row
    let b1 ← bits.Bit.is_set b
    if b1
    then
      let i1 ← Slice.index_usize state i
      let (i2, builder1) ← list.circuit.Builder.add_to builder sum i1
      ok (cont (iter1, builder1, some i2))
    else ok (cont (iter1, builder, sum))

/-- [rotatable_vrf::ascon::circuit::sum_of_four]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.sum_of_four_loop
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (columns : Slice field.gf320.Gf320) (row : Std.Usize)
  (sum : Option Std.U32) :
  Result ((Option Std.U32) × list.circuit.Builder)
  := do
  loop
    (fun (iter1, builder1, sum1) => ascon.circuit.sum_of_four_loop.body state
      columns row iter1 builder1 sum1)
    (iter, builder, sum)

/-- [rotatable_vrf::ascon::circuit::sum_of_four]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
def _root_.rotatable_vrf.ascon.circuit.sum_of_four
  (builder : list.circuit.Builder) (state : Slice Std.U32)
  (columns : Slice field.gf320.Gf320) (row : Std.Usize) (start : Std.Usize) :
  Result ((Option Std.U32) × list.circuit.Builder)
  := do
  let i ← start + 4#usize
  ascon.circuit.sum_of_four_loop { start, «end» := i } builder state columns
    row none

/-- [rotatable_vrf::ascon::circuit::scale]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.scale_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec field.gf320.Gf320) (column : field.gf320.Gf320) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.gf320.Gf320) × field.gf320.Gf320) (alloc.vec.Vec field.gf320.Gf320))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some _ =>
    let columns1 ← alloc.vec.Vec.push columns column
    let column1 ←
      field.gf320.Gf320.mul column
        (Array.make 5#usize [ 2#u64, 0#u64, 0#u64, 0#u64, 0#u64 ])
    ok (cont (iter1, columns1, column1))

/-- [rotatable_vrf::ascon::circuit::scale]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.scale_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec field.gf320.Gf320) (column : field.gf320.Gf320) :
  Result (alloc.vec.Vec field.gf320.Gf320)
  := do
  loop
    (fun (iter1, columns1, column1) => ascon.circuit.scale_loop0.body iter1
      columns1 column1)
    (iter, columns, column)

/-- [rotatable_vrf::ascon::circuit::scale]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.scale_loop1_loop0.body
  (state : Slice Std.U32) (columns : alloc.vec.Vec field.gf320.Gf320)
  (row : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (builder : list.circuit.Builder) (total : Option Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (Option Std.U32)) (list.circuit.Builder × (Option Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (builder, total))
  | some group =>
    let s := alloc.vec.Vec.deref columns
    let i ← 4#usize * group
    let (subtotal, builder1) ← ascon.circuit.sum_of_four builder state s row i
    match subtotal with
    | none => ok (cont (iter1, builder1, total))
    | some wire =>
      let (i1, builder2) ← list.circuit.Builder.add_to builder1 total wire
      ok (cont (iter1, builder2, some i1))

/-- [rotatable_vrf::ascon::circuit::scale]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.scale_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (columns : alloc.vec.Vec field.gf320.Gf320)
  (row : Std.Usize) (total : Option Std.U32) :
  Result (list.circuit.Builder × (Option Std.U32))
  := do
  loop
    (fun (iter1, builder1, total1) => ascon.circuit.scale_loop1_loop0.body
      state columns row iter1 builder1 total1)
    (iter, builder, total)

/-- [rotatable_vrf::ascon::circuit::scale]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.scale_loop1.body
  (state : Slice Std.U32) (columns : alloc.vec.Vec field.gf320.Gf320)
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    list.circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, builder))
  | some row =>
    let i ← field.gf320.Gf320.BITS / 4#usize
    let (builder1, total) ←
      ascon.circuit.scale_loop1_loop0 { start := 0#usize, «end» := i } builder
        state columns row none
    let i1 ← core.option.Option.unwrap total
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, builder1, out1))

/-- [rotatable_vrf::ascon::circuit::scale]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.scale_loop1
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (columns : alloc.vec.Vec field.gf320.Gf320)
  (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × list.circuit.Builder)
  := do
  loop
    (fun (iter1, builder1, out1) => ascon.circuit.scale_loop1.body state
      columns iter1 builder1 out1)
    (iter, builder, out)

/-- [rotatable_vrf::ascon::circuit::scale]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
def _root_.rotatable_vrf.ascon.circuit.scale
  (builder : list.circuit.Builder) (state : Slice Std.U32)
  (factor : field.gf320.Gf320) :
  Result ((alloc.vec.Vec Std.U32) × list.circuit.Builder)
  := do
  let columns :=
    alloc.vec.Vec.with_capacity field.gf320.Gf320 field.gf320.Gf320.BITS
  let columns1 ←
    ascon.circuit.scale_loop0
      { start := 0#usize, «end» := field.gf320.Gf320.BITS } columns factor
  let out := alloc.vec.Vec.with_capacity Std.U32 field.gf320.Gf320.BITS
  ascon.circuit.scale_loop1
    { start := 0#usize, «end» := field.gf320.Gf320.BITS } builder state
    columns1 out

/-- [rotatable_vrf::ascon::circuit::linear]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.linear_loop.body
  (state : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (builder : list.circuit.Builder) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    list.circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, builder))
  | some i =>
    let lane ← i / 64#usize
    let column ← i % 64#usize
    let i1 ← 64#usize * lane
    let a ← Array.index_usize vrf_primitives.ascon.ROTATIONS lane
    let i2 ← Array.index_usize a 0#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← column + i3
    let i5 ← i4 % 64#usize
    let i6 ← i1 + i5
    let a1 ← Slice.index_usize state i6
    let i7 ← 64#usize * lane
    let a2 ← Array.index_usize vrf_primitives.ascon.ROTATIONS lane
    let i8 ← Array.index_usize a2 1#usize
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← column + i9
    let i11 ← i10 % 64#usize
    let i12 ← i7 + i11
    let b ← Slice.index_usize state i12
    let i13 ← Slice.index_usize state i
    let (two_terms, builder1) ← list.circuit.Builder.xor builder i13 a1
    let (i14, builder2) ← list.circuit.Builder.xor builder1 two_terms b
    let out1 ← alloc.vec.Vec.push out i14
    ok (cont (iter1, builder2, out1))

/-- [rotatable_vrf::ascon::circuit::linear]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.linear_loop
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × list.circuit.Builder)
  := do
  loop
    (fun (iter1, builder1, out1) => ascon.circuit.linear_loop.body state iter1
      builder1 out1)
    (iter, builder, out)

/-- [rotatable_vrf::ascon::circuit::linear]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
def _root_.rotatable_vrf.ascon.circuit.linear
  (builder : list.circuit.Builder) (state : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × list.circuit.Builder)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 field.gf320.Gf320.BITS
  ascon.circuit.linear_loop
    { start := 0#usize, «end» := field.gf320.Gf320.BITS } builder state out

/-- [rotatable_vrf::ascon::circuit::mix]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.mix_loop.body
  (target : Std.Usize) (source : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (Slice Std.U32)) (list.circuit.Builder × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (builder, state))
  | some i =>
    let i1 ← 64#usize * target
    let i2 ← i1 + i
    let i3 ← Slice.index_usize state i2
    let i4 ← 64#usize * source
    let i5 ← i4 + i
    let i6 ← Slice.index_usize state i5
    let (i7, builder1) ← list.circuit.Builder.xor builder i3 i6
    let i8 ← 64#usize * target
    let i9 ← i8 + i
    let s ← Slice.update state i9 i7
    ok (cont (iter1, builder1, s))

/-- [rotatable_vrf::ascon::circuit::mix]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.mix_loop
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (target : Std.Usize) (source : Std.Usize) :
  Result (list.circuit.Builder × (Slice Std.U32))
  := do
  loop
    (fun (iter1, builder1, state1) => ascon.circuit.mix_loop.body target source
      iter1 builder1 state1)
    (iter, builder, state)

/-- [rotatable_vrf::ascon::circuit::mix]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[reducible]
def _root_.rotatable_vrf.ascon.circuit.mix
  (builder : list.circuit.Builder) (state : Slice Std.U32) (target : Std.Usize)
  (source : Std.Usize) :
  Result (list.circuit.Builder × (Slice Std.U32))
  := do
  ascon.circuit.mix_loop { start := 0#usize, «end» := 64#usize } builder state
    target source

/-- [rotatable_vrf::ascon::circuit::sbox]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.sbox_loop.body
  (state : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (builder : list.circuit.Builder) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (alloc.vec.Vec Std.U32)) (list.circuit.Builder × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (builder, out))
  | some i =>
    let i1 ← i + 64#usize
    let i2 ← i1 % 320#usize
    let b ← Slice.index_usize state i2
    let i3 ← i + 128#usize
    let i4 ← i3 % 320#usize
    let c ← Slice.index_usize state i4
    let (b_and_c, builder1) ← list.circuit.Builder.and builder b c
    let (only_c, builder2) ← list.circuit.Builder.xor builder1 b_and_c c
    let i5 ← Slice.index_usize state i
    let (i6, builder3) ← list.circuit.Builder.xor builder2 only_c i5
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, builder3, out1))

/-- [rotatable_vrf::ascon::circuit::sbox]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.sbox_loop
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (list.circuit.Builder × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, builder1, out1) => ascon.circuit.sbox_loop.body state iter1
      builder1 out1)
    (iter, builder, out)

/-- [rotatable_vrf::ascon::circuit::sbox]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
def _root_.rotatable_vrf.ascon.circuit.sbox
  (builder : list.circuit.Builder) (state : Slice Std.U32) (round : Std.Usize)
  :
  Result ((alloc.vec.Vec Std.U32) × list.circuit.Builder × (Slice Std.U32))
  := do
  let (builder1, state1) ← ascon.circuit.mix builder state 0#usize 4#usize
  let (builder2, state2) ← ascon.circuit.mix builder1 state1 4#usize 3#usize
  let (builder3, state3) ← ascon.circuit.mix builder2 state2 2#usize 1#usize
  let i ← vrf_primitives.ascon.round_constant round
  let (builder4, state4) ←
    ascon.circuit.add_constant builder3 state3
      (Array.make 5#usize [ 0#u64, 0#u64, i, 0#u64, 0#u64 ])
  let out := alloc.vec.Vec.with_capacity Std.U32 field.gf320.Gf320.BITS
  let (builder5, out1) ←
    ascon.circuit.sbox_loop
      { start := 0#usize, «end» := field.gf320.Gf320.BITS } builder4 state4 out
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let (builder6, s1) ← ascon.circuit.mix builder5 s 1#usize 0#usize
  let out2 := deref_mut_back s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out2)
  let (builder7, s3) ← ascon.circuit.mix builder6 s2 0#usize 4#usize
  let out3 := deref_mut_back1 s3
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out3)
  let (builder8, s5) ← ascon.circuit.mix builder7 s4 3#usize 2#usize
  let out4 := deref_mut_back2 s5
  let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut out4)
  let (builder9, s7) ←
    ascon.circuit.add_constant builder8 s6
      (Array.make 5#usize [ 0#u64, 0#u64, core.num.U64.MAX, 0#u64, 0#u64 ])
  let out5 := deref_mut_back3 s7
  ok (out5, builder9, state4)

/-- [rotatable_vrf::ascon::circuit::encrypt]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.circuit.encrypt_loop.body
  (key : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (builder : list.circuit.Builder) (state : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder
    × (alloc.vec.Vec Std.U32)) (list.circuit.Builder × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (builder, state))
  | some round =>
    let (s, _) ← lift (alloc.vec.Vec.deref_mut state)
    let (state1, builder1, _) ← ascon.circuit.sbox builder s round
    let i ← vrf_primitives.ascon.ROUNDS - 1#usize
    let (builder2, state2) ←
      if round = i
      then
        do
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut state1)
        let i1 ← 64#usize * 3#usize
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) key
            { «end» := 128#usize }
        let (builder3, s3) ← ascon.circuit.add builder1 s1 i1 s2
        let state3 := deref_mut_back s3
        ok (builder3, state3)
      else ok (builder1, state1)
    let s1 := alloc.vec.Vec.deref state2
    let (state3, builder3) ← ascon.circuit.linear builder2 s1
    ok (cont (iter1, builder3, state3))

/-- [rotatable_vrf::ascon::circuit::encrypt]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.circuit.encrypt_loop
  (iter : core.ops.range.Range Std.Usize) (builder : list.circuit.Builder)
  (state : alloc.vec.Vec Std.U32) (key : Slice Std.U32) :
  Result (list.circuit.Builder × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, builder1, state1) => ascon.circuit.encrypt_loop.body key iter1
      builder1 state1)
    (iter, builder, state)

/-- [rotatable_vrf::ascon::circuit::encrypt]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/circuit.rs' -/
def _root_.rotatable_vrf.ascon.circuit.encrypt
  (builder : list.circuit.Builder) (state : alloc.vec.Vec Std.U32)
  (size : ascon.KeySize) (key : Slice Std.U32) :
  Result (list.circuit.Builder × (alloc.vec.Vec Std.U32))
  := do
  let lanes ← ascon.KeySize.input_lanes size
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut state)
  let i ← Array.index_usize lanes 0#usize
  let i1 ← 64#usize * i
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) key { «end» := 64#usize }
  let (builder1, s2) ← ascon.circuit.add builder s i1 s1
  let state1 := deref_mut_back s2
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut state1)
  let i2 ← Array.index_usize lanes 1#usize
  let i3 ← 64#usize * i2
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) key { start := 64#usize, «end» := 128#usize }
  let (builder2, s5) ← ascon.circuit.add builder1 s3 i3 s4
  let state2 := deref_mut_back1 s5
  let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut state2)
  let i4 ← Array.index_usize lanes 2#usize
  let i5 ← 64#usize * i4
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) key
      { start := 128#usize }
  let (builder3, s8) ← ascon.circuit.add builder2 s6 i5 s7
  let state3 := deref_mut_back2 s8
  ascon.circuit.encrypt_loop
    { start := 0#usize, «end» := vrf_primitives.ascon.ROUNDS } builder3 state3
    key

end rotatable_vrf
