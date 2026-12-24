-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.AsconMod
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.FieldGf320
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::ascon::constraints::MIDPOINT_BITS]
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.ascon.constraints.MIDPOINT_BITS : Std.Usize := 320#usize

/-- [rotatable_vrf::ascon::constraints::lifted_key_bits]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.lifted_key_bits
  (size : ascon.KeySize) : Result Std.Usize := do
  let i ← ascon.KeySize.bits size
  i + 64#usize

/-- [rotatable_vrf::ascon::constraints::{rotatable_vrf::ascon::Key}::put_lifted]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.Key.put_lifted
  (self : ascon.Key) (string : Slice Std.U64) (start : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let k1 ← Array.index_usize self.words 0#usize
  let k2 ← Array.index_usize self.words 1#usize
  let k3 ← Array.index_usize self.words 2#usize
  let i ← lift (k1 &&& k2)
  let s ← lift (Array.to_slice (Array.make 4#usize [ k1, k2, i, k3 ]))
  let i1 ← ascon.constraints.lifted_key_bits self.size
  bits.put_all string start s i1

/-- [rotatable_vrf::ascon::constraints::{rotatable_vrf::ascon::Key}::put_midpoint]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.Key.put_midpoint
  (self : ascon.Key) (string : Slice Std.U64) (start : Std.Usize)
  (input : field.gf320.Gf320) :
  Result (Slice Std.U64)
  := do
  let i ← vrf_primitives.ascon.ROUNDS / 2#usize
  let midpoint ← ascon.Key.rounds self input i
  let s ← lift (Array.to_slice midpoint)
  bits.put_all string start s ascon.constraints.MIDPOINT_BITS

/-- [rotatable_vrf::ascon::constraints::push_key_bits]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.push_key_bits
  {R : Type} (voleringRingInst : vole.ring.Ring R) (lifted : Slice R)
  (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) lifted { «end» := 128#usize }
  let out1 ←
    alloc.vec.Vec.extend_from_slice
      voleringRingInst.coremarkerCopyInst.cloneInst out s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice R) lifted
      { start := 192#usize }
  alloc.vec.Vec.extend_from_slice voleringRingInst.coremarkerCopyInst.cloneInst
    out1 s1

/-- [rotatable_vrf::ascon::constraints::check_lifting]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.check_lifting_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R) (lifted : Slice R)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize lifted i
    let i1 ← 64#usize + i
    let t1 ← Slice.index_usize lifted i1
    let t2 ← voleringRingInst.times t t1
    let i2 ← 128#usize + i
    let t3 ← Slice.index_usize lifted i2
    let t4 ← voleringRingInst.plus t2 t3
    let out1 ← alloc.vec.Vec.push out t4
    ok (cont (iter1, out1))

/-- [rotatable_vrf::ascon::constraints::check_lifting]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.check_lifting_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (lifted : Slice R)
  (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, out1) => ascon.constraints.check_lifting_loop.body
      voleringRingInst lifted iter1 out1)
    (iter, out)

/-- [rotatable_vrf::ascon::constraints::check_lifting]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[reducible]
def _root_.rotatable_vrf.ascon.constraints.check_lifting
  {R : Type} (voleringRingInst : vole.ring.Ring R) (lifted : Slice R)
  (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  ascon.constraints.check_lifting_loop voleringRingInst
    { start := 0#usize, «end» := 64#usize } lifted out

/-- [rotatable_vrf::ascon::constraints::spread]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.spread_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R) (state : Slice R)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let lane ← i / 64#usize
    let column ← i % 64#usize
    let a ← Array.index_usize vrf_primitives.ascon.ROTATIONS lane
    let i1 ← Array.index_usize a 0#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let a1 ← i2 <<< n
    let a2 ← Array.index_usize vrf_primitives.ascon.ROTATIONS lane
    let i3 ← Array.index_usize a2 1#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let b ← i4 <<< n
    let t ← Slice.index_usize state i
    let i5 ← 64#usize * lane
    let i6 ← column + a1
    let i7 ← i6 % 64#usize
    let i8 ← i5 + i7
    let t1 ← Slice.index_usize state i8
    let sum ← voleringRingInst.plus t t1
    let i9 ← 64#usize * lane
    let i10 ← column + b
    let i11 ← i10 % 64#usize
    let i12 ← i9 + i11
    let t2 ← Slice.index_usize state i12
    let t3 ← voleringRingInst.plus sum t2
    let out1 ← alloc.vec.Vec.push out t3
    ok (cont (iter1, out1))

/-- [rotatable_vrf::ascon::constraints::spread]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.spread_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : Slice R) (n : Std.Usize)
  (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, out1) => ascon.constraints.spread_loop.body voleringRingInst
      state n iter1 out1)
    (iter, out)

/-- [rotatable_vrf::ascon::constraints::spread]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.spread
  {R : Type} (voleringRingInst : vole.ring.Ring R) (state : Slice R)
  (n : Std.Usize) :
  Result (alloc.vec.Vec R)
  := do
  let out := alloc.vec.Vec.with_capacity R field.gf320.Gf320.BITS
  ascon.constraints.spread_loop voleringRingInst
    { start := 0#usize, «end» := field.gf320.Gf320.BITS } state n out

/-- [rotatable_vrf::ascon::constraints::add_constant]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.add_constant_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (constant : Array Std.U64 1#usize) (iter : core.ops.range.Range Std.Usize)
  (state : Slice R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice R)) (Slice R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let s ← lift (Array.to_slice constant)
    let b ← bits.Bit.of s i
    let bit ← field.gf128.Gf128.from_bit b
    let i1 ← 128#usize + i
    let t ← Slice.index_usize state i1
    let t1 ← voleringRingInst.constant bit
    let t2 ← voleringRingInst.plus t t1
    let i2 ← 128#usize + i
    let s1 ← Slice.update state i2 t2
    ok (cont (iter1, s1))

/-- [rotatable_vrf::ascon::constraints::add_constant]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.add_constant_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : Slice R)
  (constant : Array Std.U64 1#usize) :
  Result (Slice R)
  := do
  loop
    (fun (iter1, state1) => ascon.constraints.add_constant_loop.body
      voleringRingInst constant iter1 state1)
    (iter, state)

/-- [rotatable_vrf::ascon::constraints::add_constant]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.add_constant
  {R : Type} (voleringRingInst : vole.ring.Ring R) (state : Slice R)
  (round : Std.Usize) :
  Result (Slice R)
  := do
  let i ← vrf_primitives.ascon.round_constant round
  ascon.constraints.add_constant_loop voleringRingInst
    { start := 0#usize, «end» := 64#usize } state (Array.make 1#usize [ i ])

/-- [rotatable_vrf::ascon::constraints::inverse_sbox]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.inverse_sbox
  {R : Type} (voleringRingInst : vole.ring.Ring R) (x : Array R 5#usize) :
  Result (Array R 5#usize)
  := do
  let a ← Array.index_usize x 0#usize
  let b ← Array.index_usize x 1#usize
  let c ← Array.index_usize x 2#usize
  let d ← Array.index_usize x 3#usize
  let e ← Array.index_usize x 4#usize
  let g ← field.gf128.Gf128.one
  let one ← voleringRingInst.constant g
  let ab ← voleringRingInst.times a b
  let ac ← voleringRingInst.times a c
  let bc ← voleringRingInst.times b c
  let cd ← voleringRingInst.times c d
  let ce ← voleringRingInst.times c e
  let de ← voleringRingInst.times d e
  let ace ← voleringRingInst.times ac e
  let bce ← voleringRingInst.times bc e
  let acd ← voleringRingInst.times ac d
  let t ← voleringRingInst.plus a b
  let front ← voleringRingInst.plus t c
  let t1 ← voleringRingInst.plus ac bc
  let t2 ← voleringRingInst.plus t1 ce
  let t3 ← voleringRingInst.plus t2 ace
  let shared ← voleringRingInst.plus t3 bce
  let t4 ← voleringRingInst.plus one b
  let t5 ← voleringRingInst.plus t4 c
  let t6 ← voleringRingInst.plus t5 d
  let t7 ← voleringRingInst.plus t6 ab
  let first ← voleringRingInst.plus t7 cd
  let t8 ← voleringRingInst.plus one front
  let t9 ← voleringRingInst.plus t8 e
  let t10 ← voleringRingInst.plus t9 cd
  let t11 ← voleringRingInst.plus t10 de
  let third ← voleringRingInst.plus t11 shared
  let t12 ← voleringRingInst.plus c d
  let t13 ← voleringRingInst.times ab t12
  let t14 ← voleringRingInst.plus d de
  let t15 ← voleringRingInst.times b t14
  let products ← voleringRingInst.plus t13 t15
  let t16 ← voleringRingInst.plus first acd
  let t17 ← voleringRingInst.times front de
  let t18 ← voleringRingInst.plus t16 t17
  let t19 ← voleringRingInst.plus a b
  let t20 ← voleringRingInst.plus t19 e
  let t21 ← voleringRingInst.plus t20 ac
  let t22 ← voleringRingInst.plus t21 cd
  let t23 ← voleringRingInst.plus t22 ace
  let t24 ← voleringRingInst.plus third products
  let t25 ← voleringRingInst.plus b d
  let t26 ← voleringRingInst.plus t25 e
  let t27 ← voleringRingInst.times b e
  let t28 ← voleringRingInst.plus t26 t27
  let t29 ← voleringRingInst.plus t28 shared
  let t30 ← voleringRingInst.plus d ab
  let t31 ← voleringRingInst.plus t30 cd
  let t32 ← voleringRingInst.plus t31 acd
  let t33 ← voleringRingInst.times c de
  let t34 ← voleringRingInst.plus t32 t33
  let t35 ← voleringRingInst.plus t34 shared
  ok (Array.make 5#usize [ t18, t23, t24, t29, t35 ])

/-- [rotatable_vrf::ascon::constraints::sbox]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.sbox
  {R : Type} (voleringRingInst : vole.ring.Ring R) (x : Array R 5#usize) :
  Result (Array R 5#usize)
  := do
  let a ← Array.index_usize x 0#usize
  let b ← Array.index_usize x 1#usize
  let c ← Array.index_usize x 2#usize
  let d ← Array.index_usize x 3#usize
  let e ← Array.index_usize x 4#usize
  let ab ← voleringRingInst.times a b
  let bc ← voleringRingInst.times b c
  let be ← voleringRingInst.times b e
  let middle ← voleringRingInst.plus b c
  let t ← voleringRingInst.plus a middle
  let front ← voleringRingInst.plus t d
  let t1 ← voleringRingInst.plus front ab
  let t2 ← voleringRingInst.plus t1 bc
  let t3 ← voleringRingInst.plus t2 be
  let t4 ← voleringRingInst.plus front e
  let t5 ← voleringRingInst.plus t4 bc
  let t6 ← voleringRingInst.times middle d
  let t7 ← voleringRingInst.plus t5 t6
  let g ← field.gf128.Gf128.one
  let t8 ← voleringRingInst.constant g
  let t9 ← voleringRingInst.plus t8 middle
  let t10 ← voleringRingInst.plus t9 e
  let t11 ← voleringRingInst.times d e
  let t12 ← voleringRingInst.plus t10 t11
  let t13 ← voleringRingInst.plus front e
  let t14 ← voleringRingInst.plus d e
  let t15 ← voleringRingInst.times a t14
  let t16 ← voleringRingInst.plus t13 t15
  let t17 ← voleringRingInst.plus b d
  let t18 ← voleringRingInst.plus t17 e
  let t19 ← voleringRingInst.plus t18 ab
  let t20 ← voleringRingInst.plus t19 be
  ok (Array.make 5#usize [ t3, t7, t12, t16, t20 ])

/-- [rotatable_vrf::ascon::constraints::sbox_layer]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.sbox_layer_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R) (inverse : Bool)
  (iter : core.ops.range.Range Std.Usize) (state : Slice R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice R)) (Slice R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let t ← Slice.index_usize state i
    let i1 ← 64#usize + i
    let t1 ← Slice.index_usize state i1
    let i2 ← 128#usize + i
    let t2 ← Slice.index_usize state i2
    let i3 ← 192#usize + i
    let t3 ← Slice.index_usize state i3
    let i4 ← 256#usize + i
    let t4 ← Slice.index_usize state i4
    let image ←
      if inverse
      then
        ascon.constraints.inverse_sbox voleringRingInst
          (Array.make 5#usize [ t, t1, t2, t3, t4 ])
      else
        ascon.constraints.sbox voleringRingInst
          (Array.make 5#usize [ t, t1, t2, t3, t4 ])
    let t5 ← Array.index_usize image 0#usize
    let state1 ← Slice.update state i t5
    let t6 ← Array.index_usize image 1#usize
    let i5 ← 64#usize + i
    let state2 ← Slice.update state1 i5 t6
    let t7 ← Array.index_usize image 2#usize
    let i6 ← 128#usize + i
    let state3 ← Slice.update state2 i6 t7
    let t8 ← Array.index_usize image 3#usize
    let i7 ← 192#usize + i
    let state4 ← Slice.update state3 i7 t8
    let t9 ← Array.index_usize image 4#usize
    let i8 ← 256#usize + i
    let s ← Slice.update state4 i8 t9
    ok (cont (iter1, s))

/-- [rotatable_vrf::ascon::constraints::sbox_layer]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.sbox_layer_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (inverse : Bool) (state : Slice R) :
  Result (Slice R)
  := do
  loop
    (fun (iter1, state1) => ascon.constraints.sbox_layer_loop.body
      voleringRingInst inverse iter1 state1)
    (iter, state)

/-- [rotatable_vrf::ascon::constraints::sbox_layer]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[reducible]
def _root_.rotatable_vrf.ascon.constraints.sbox_layer
  {R : Type} (voleringRingInst : vole.ring.Ring R) (inverse : Bool)
  (state : Slice R) :
  Result (Slice R)
  := do
  ascon.constraints.sbox_layer_loop voleringRingInst
    { start := 0#usize, «end» := 64#usize } inverse state

/-- [rotatable_vrf::ascon::constraints::backwards]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.backwards_loop0_loop0.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some n =>
    let s := alloc.vec.Vec.deref state
    let state1 ← ascon.constraints.spread voleringRingInst s n
    ok (cont (iter1, state1))

/-- [rotatable_vrf::ascon::constraints::backwards]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.backwards_loop0_loop0
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, state1) => ascon.constraints.backwards_loop0_loop0.body
      voleringRingInst iter1 state1)
    (iter, state)

/-- [rotatable_vrf::ascon::constraints::backwards]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.backwards_loop0.body
  {R : Type} (voleringRingInst : vole.ring.Ring R) («end» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let state1 ←
      ascon.constraints.backwards_loop0_loop0 voleringRingInst
        { start := 0#usize, «end» := 6#usize } state
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut state1)
    let s1 ← ascon.constraints.sbox_layer voleringRingInst true s
    let state2 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut state2)
    let i1 ← «end» - 1#usize
    let i2 ← i1 - i
    let s3 ← ascon.constraints.add_constant voleringRingInst s2 i2
    let state3 := deref_mut_back1 s3
    ok (cont (iter1, state3))

/-- [rotatable_vrf::ascon::constraints::backwards]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.backwards_loop0
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec R)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, state1) => ascon.constraints.backwards_loop0.body
      voleringRingInst «end» iter1 state1)
    (iter, state)

/-- [rotatable_vrf::ascon::constraints::backwards]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.backwards
  {R : Type} (voleringRingInst : vole.ring.Ring R) (state : alloc.vec.Vec R)
  (start : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec R)
  := do
  let i ← «end» - start
  ascon.constraints.backwards_loop0 voleringRingInst
    { start := 0#usize, «end» := i } state «end»

/-- [rotatable_vrf::ascon::constraints::forwards]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.forwards_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some round =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut state)
    let s1 ← ascon.constraints.add_constant voleringRingInst s round
    let state1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut state1)
    let s3 ← ascon.constraints.sbox_layer voleringRingInst false s2
    let state2 := deref_mut_back1 s3
    let s4 := alloc.vec.Vec.deref state2
    let state3 ← ascon.constraints.spread voleringRingInst s4 0#usize
    ok (cont (iter1, state3))

/-- [rotatable_vrf::ascon::constraints::forwards]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.forwards_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, state1) => ascon.constraints.forwards_loop.body
      voleringRingInst iter1 state1)
    (iter, state)

/-- [rotatable_vrf::ascon::constraints::forwards]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[reducible]
def _root_.rotatable_vrf.ascon.constraints.forwards
  {R : Type} (voleringRingInst : vole.ring.Ring R) (state : alloc.vec.Vec R)
  (start : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec R)
  := do
  ascon.constraints.forwards_loop voleringRingInst { start, «end» } state

/-- [rotatable_vrf::ascon::constraints::add_word]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.add_word_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (coefficients : field.gf320.Gf320) (word : Slice R)
  (iter : core.ops.range.Range Std.Usize) (state : Slice R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice R)) (Slice R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let b ← field.gf320.Gf320.bit coefficients i
    let b1 ← bits.Bit.is_set b
    if b1
    then
      let i1 ← i % 64#usize
      let i2 := Slice.len word
      if i1 < i2
      then
        let t ← Slice.index_usize state i
        let i3 ← i % 64#usize
        let t1 ← Slice.index_usize word i3
        let t2 ← voleringRingInst.plus t t1
        let s ← Slice.update state i t2
        ok (cont (iter1, s))
      else ok (cont (iter1, state))
    else ok (cont (iter1, state))

/-- [rotatable_vrf::ascon::constraints::add_word]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.add_word_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (state : Slice R)
  (coefficients : field.gf320.Gf320) (word : Slice R) :
  Result (Slice R)
  := do
  loop
    (fun (iter1, state1) => ascon.constraints.add_word_loop.body
      voleringRingInst coefficients word iter1 state1)
    (iter, state)

/-- [rotatable_vrf::ascon::constraints::add_word]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[reducible]
def _root_.rotatable_vrf.ascon.constraints.add_word
  {R : Type} (voleringRingInst : vole.ring.Ring R) (state : Slice R)
  (coefficients : field.gf320.Gf320) (word : Slice R) :
  Result (Slice R)
  := do
  ascon.constraints.add_word_loop voleringRingInst
    { start := 0#usize, «end» := field.gf320.Gf320.BITS } state coefficients
    word

/-- [rotatable_vrf::ascon::constraints::public_sbox]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.public_sbox
  (inverse : Bool) (state : Array Std.U64 5#usize) :
  Result field.gf320.Gf320
  := do
  if inverse
  then
    let state1 ←
      vrf_primitives.ascon.State.inverse_sbox vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
        state
    ok state1
  else
    let state1 ←
      vrf_primitives.ascon.State.sbox vrf_primitives.U64.Insts.Vrf_primitivesAsconLane state
    ok state1

/-- [rotatable_vrf::ascon::constraints::flipped_sbox]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.flipped_sbox
  (inverse : Bool) (state : Array Std.U64 5#usize) (lane : Std.Usize) :
  Result field.gf320.Gf320
  := do
  let i ← Array.index_usize state lane
  let i1 ← lift (~~~ i)
  let state1 ← Array.update state lane i1
  ascon.constraints.public_sbox inverse state1

/-- [rotatable_vrf::ascon::constraints::keyed_sbox]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.keyed_sbox_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (at_zero : field.gf320.Gf320) (iter : core.ops.range.Range Std.Usize)
  (state : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let b ← field.gf320.Gf320.bit at_zero i
    let g ← field.gf128.Gf128.from_bit b
    let t ← voleringRingInst.constant g
    let state1 ← alloc.vec.Vec.push state t
    ok (cont (iter1, state1))

/-- [rotatable_vrf::ascon::constraints::keyed_sbox]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.keyed_sbox_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (at_zero : field.gf320.Gf320)
  (state : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, state1) => ascon.constraints.keyed_sbox_loop.body
      voleringRingInst at_zero iter1 state1)
    (iter, state)

/-- [rotatable_vrf::ascon::constraints::keyed_sbox]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.keyed_sbox
  {R : Type} (voleringRingInst : vole.ring.Ring R) (inverse : Bool)
  («public» : Array Std.U64 5#usize) (lanes : Array Std.Usize 3#usize)
  (lifted : Slice R) :
  Result (alloc.vec.Vec R)
  := do
  let at_zero ← ascon.constraints.public_sbox inverse «public»
  let i ← Array.index_usize lanes 0#usize
  let g ← ascon.constraints.flipped_sbox inverse «public» i
  let along_k1 ← field.gf320.Gf320.add at_zero g
  let i1 ← Array.index_usize lanes 1#usize
  let g1 ← ascon.constraints.flipped_sbox inverse «public» i1
  let along_k2 ← field.gf320.Gf320.add at_zero g1
  let i2 ← Array.index_usize lanes 2#usize
  let g2 ← ascon.constraints.flipped_sbox inverse «public» i2
  let along_k3 ← field.gf320.Gf320.add at_zero g2
  let i3 ← Array.index_usize lanes 1#usize
  let i4 ← Array.index_usize «public» i3
  let i5 ← Array.index_usize lanes 1#usize
  let i6 ← lift (~~~ i4)
  let public1 ← Array.update «public» i5 i6
  let g3 ← ascon.constraints.public_sbox inverse public1
  let i7 ← Array.index_usize lanes 0#usize
  let g4 ← ascon.constraints.flipped_sbox inverse public1 i7
  let corner ← field.gf320.Gf320.add g3 g4
  let state := alloc.vec.Vec.with_capacity R field.gf320.Gf320.BITS
  let state1 ←
    ascon.constraints.keyed_sbox_loop voleringRingInst
      { start := 0#usize, «end» := field.gf320.Gf320.BITS } at_zero state
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut state1)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) lifted { «end» := 64#usize }
  let s2 ← ascon.constraints.add_word voleringRingInst s along_k1 s1
  let state2 := deref_mut_back s2
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut state2)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice R)
      lifted { start := 64#usize, «end» := 128#usize }
  let s5 ← ascon.constraints.add_word voleringRingInst s3 along_k2 s4
  let state3 := deref_mut_back1 s5
  let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut state3)
  let g5 ← field.gf320.Gf320.add along_k1 corner
  let s7 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice R)
      lifted { start := 128#usize, «end» := 192#usize }
  let s8 ← ascon.constraints.add_word voleringRingInst s6 g5 s7
  let state4 := deref_mut_back2 s8
  let (s9, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut state4)
  let s10 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice R) lifted
      { start := 192#usize }
  let s11 ← ascon.constraints.add_word voleringRingInst s9 along_k3 s10
  ok (deref_mut_back3 s11)

/-- [rotatable_vrf::ascon::constraints::push_sums]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.constraints.push_sums_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R) (left : Slice R)
  (right : Slice R) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize left i
    let t1 ← Slice.index_usize right i
    let t2 ← voleringRingInst.plus t t1
    let out1 ← alloc.vec.Vec.push out t2
    ok (cont (iter1, out1))

/-- [rotatable_vrf::ascon::constraints::push_sums]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.constraints.push_sums_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (left : Slice R) (right : Slice R)
  (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, out1) => ascon.constraints.push_sums_loop.body
      voleringRingInst left right iter1 out1)
    (iter, out)

/-- [rotatable_vrf::ascon::constraints::push_sums]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
@[reducible]
def _root_.rotatable_vrf.ascon.constraints.push_sums
  {R : Type} (voleringRingInst : vole.ring.Ring R) (left : Slice R)
  (right : Slice R) (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  ascon.constraints.push_sums_loop voleringRingInst
    { start := 0#usize, «end» := field.gf320.Gf320.BITS } left right out

/-- [rotatable_vrf::ascon::constraints::check_call]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/constraints.rs' -/
def _root_.rotatable_vrf.ascon.constraints.check_call
  {R : Type} (voleringRingInst : vole.ring.Ring R) (size : ascon.KeySize)
  (lifted : Slice R) (input : field.gf320.Gf320) (output : field.gf320.Gf320)
  (midpoint : Slice R) (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  let before_first ←
    vrf_primitives.ascon.State.add_constant vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      input 0#usize
  let a ← ascon.KeySize.input_lanes size
  let first ←
    ascon.constraints.keyed_sbox voleringRingInst false before_first a lifted
  let s := alloc.vec.Vec.deref first
  let after_first ← ascon.constraints.spread voleringRingInst s 0#usize
  let v ←
    ascon.constraints.forwards voleringRingInst after_first 1#usize 4#usize
  let s1 := alloc.vec.Vec.deref v
  let v1 ←
    alloc.slice.Slice.to_vec voleringRingInst.coremarkerCopyInst.cloneInst
      midpoint
  let v2 ← ascon.constraints.backwards voleringRingInst v1 4#usize 6#usize
  let s2 := alloc.vec.Vec.deref v2
  let out1 ← ascon.constraints.push_sums voleringRingInst s1 s2 out
  let after_last ←
    vrf_primitives.ascon.State.inverse_linear vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      output
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) lifted { «end» := 192#usize }
  let before_last ←
    ascon.constraints.keyed_sbox voleringRingInst true after_last
      (Array.make 3#usize [ 3#usize, 4#usize, 0#usize ]) s3
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut before_last)
  let i ← vrf_primitives.ascon.ROUNDS - 1#usize
  let s5 ← ascon.constraints.add_constant voleringRingInst s4 i
  let v3 ←
    alloc.slice.Slice.to_vec voleringRingInst.coremarkerCopyInst.cloneInst
      midpoint
  let v4 ← ascon.constraints.forwards voleringRingInst v3 6#usize 9#usize
  let s6 := alloc.vec.Vec.deref v4
  let before_last1 := deref_mut_back s5
  let v5 ←
    ascon.constraints.backwards voleringRingInst before_last1 9#usize 11#usize
  let s7 := alloc.vec.Vec.deref v5
  ascon.constraints.push_sums voleringRingInst s6 s7 out1

end rotatable_vrf
