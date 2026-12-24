-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Hash
import VrfRust.LatticeVrf.Funs.Pack
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.Ring
import VrfRust.LatticeVrf.Funs.RingField
import VrfRust.LatticeVrf.Funs.Sample
import VrfRust.LatticeVrf.Models.Cache
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]
variable [D : Cache]

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::phase]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.PublicKey.phase
  (self : keys.PublicKey) (index : Std.Usize) (c : Array Std.I32 256#usize)
  (z : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  if index < 6#usize
  then
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ring.Matrix)
        self.t index
    let s ← lift (Array.to_slice (Array.make 1#usize [ c ]))
    let m1 ← cache.shared index
    ring.Matrix.sum_of_products m s m1 z
  else
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ring.Matrix)
        self.t index
    let s ← lift (Array.to_slice (Array.make 1#usize [ c ]))
    ring.Matrix.sum_of_products m s self.binding z

/-- [lattice_vrf::keys::{lattice_vrf::keys::SecretKey}::public_key]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.SecretKey.public_key
  (self : keys.SecretKey) : Result keys.PublicKey := do
  ok self.public

/-- [lattice_vrf::keys::shared_entries]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.shared_entries
  (index : Std.Usize) : Result (alloc.vec.Vec (Array Std.I64 256#usize)) := do
  let i ← lift (UScalar.cast .U8 index)
  let i1 ← i + 1#u8
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let stream ← hash.xof hash.SHARED_MATRIX s
  let s1 ← Array.index_usize params.SHAPES index
  let (v, _) ← sample.uniform stream s1
  ok v

/-- [lattice_vrf::keys::expand_shared]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.expand_shared_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (matrices : alloc.vec.Vec ring.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.Matrix)) (alloc.vec.Vec ring.Matrix))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrices)
  | some index =>
    let v ← keys.shared_entries index
    let s := alloc.vec.Vec.deref v
    let s1 ← Array.index_usize params.SHAPES index
    let m ← ring.Matrix.new s s1.columns
    let matrices1 ← alloc.vec.Vec.push matrices m
    ok (cont (iter1, matrices1))

/-- [lattice_vrf::keys::expand_shared]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.expand_shared_loop
  (iter : core.ops.range.Range Std.Usize)
  (matrices : alloc.vec.Vec ring.Matrix) :
  Result (alloc.vec.Vec ring.Matrix)
  := do
  loop
    (fun (iter1, matrices1) => keys.expand_shared_loop.body iter1 matrices1)
    (iter, matrices)

/-- [lattice_vrf::keys::expand_shared]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[reducible]
def _root_.lattice_vrf.keys.expand_shared : Result (alloc.vec.Vec ring.Matrix) := do
  keys.expand_shared_loop { start := 0#usize, «end» := 6#usize }
    (alloc.vec.Vec.new ring.Matrix)

/-- [lattice_vrf::keys::binding_matrix]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.binding_matrix (head : Slice Std.U8) : Result ring.Matrix := do
  let stream ← hash.xof hash.BINDING_MATRIX head
  let s ← Array.index_usize params.SHAPES 6#usize
  let (v, _) ← sample.uniform stream s
  let s1 := alloc.vec.Vec.deref v
  let s2 ← Array.index_usize params.SHAPES 6#usize
  ring.Matrix.new s1 s2.columns

/-- [lattice_vrf::keys::read_layer]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.read_layer_loop.body
  (bytes : Slice Std.U8) (offset : Std.Usize) (i : Std.I64) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.I64 256#usize)) (reduced : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × Bool) ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, reduced))
  | some k =>
    let i2 ← 8#usize * offset
    let i3 ← k * i1
    let i4 ← i2 + i3
    let x ← pack.unpack bytes i4 i1
    let i5 ← k / ring.DEGREE
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t i5
    let i6 ← k % ring.DEGREE
    let a1 ← Array.update a i6 x
    let v := index_mut_back a1
    ok (cont (iter1, v, reduced && (x < i)))

/-- [lattice_vrf::keys::read_layer]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.read_layer_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (offset : Std.Usize) (i : Std.I64) (i1 : Std.Usize)
  (t : alloc.vec.Vec (Array Std.I64 256#usize)) (reduced : Bool) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, t1, reduced1) => keys.read_layer_loop.body bytes offset i i1
      iter1 t1 reduced1)
    (iter, t, reduced)

/-- [lattice_vrf::keys::read_layer]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.read_layer
  (bytes : Slice Std.U8) (offset : Std.Usize) (index : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × Bool)
  := do
  let shape ← Array.index_usize params.SHAPES index
  let a := Array.repeat 256#usize 0#i64
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      shape.rows
  let i ← shape.rows * ring.DEGREE
  keys.read_layer_loop { start := 0#usize, «end» := i } bytes offset
    shape.modulus shape.bits t true

/-- [lattice_vrf::keys::append_layer]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.append_layer_loop.body
  (index : Std.Usize) (t : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some row =>
    let a ← Slice.index_usize t row
    let s ← lift (Array.to_slice a)
    let s1 ← Array.index_usize params.SHAPES index
    let bytes1 ← pack.pack bytes s s1.bits
    ok (cont (iter1, bytes1))

/-- [lattice_vrf::keys::append_layer]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.append_layer_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (index : Std.Usize) (t : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => keys.append_layer_loop.body index t iter1 bytes1)
    (iter, bytes)

/-- [lattice_vrf::keys::append_layer]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.append_layer
  (bytes : alloc.vec.Vec Std.U8) (index : Std.Usize)
  (t : Slice (Array Std.I64 256#usize)) :
  Result (ring.Matrix × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len t
  let bytes1 ←
    keys.append_layer_loop { start := 0#usize, «end» := i } bytes index t
  let m ← ring.Matrix.new t 1#usize
  ok (m, bytes1)

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::BYTES]
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.keys.PublicKey.BYTES : Std.Usize := params.PUBLIC_KEY_BYTES

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::from_bytes]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.PublicKey.from_bytes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec ring.Matrix) (offset : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.Matrix) × Std.Usize) (core.result.Result keys.PublicKey error.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := params.HEAD_BYTES }
    let binding ← keys.binding_matrix s
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
    let kh ← hash.KeyHash.new bytes
    ok (done (core.result.Result.Ok { bytes := v, t, binding, hash := kh }))
  | some index =>
    let (layer, reduced) ← keys.read_layer bytes offset index
    if reduced
    then
      let s := alloc.vec.Vec.deref layer
      let m ← ring.Matrix.new s 1#usize
      let t1 ← alloc.vec.Vec.push t m
      let s1 ← Array.index_usize params.SHAPES index
      let i ← ring.DEGREE / 8#usize
      let i1 ← s1.rows * i
      let s2 ← Array.index_usize params.SHAPES index
      let i2 ← i1 * s2.bits
      let offset1 ← offset + i2
      ok (cont (iter1, t1, offset1))
    else ok (done (core.result.Result.Err error.Error.KeyRange))

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::from_bytes]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.PublicKey.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (t : alloc.vec.Vec ring.Matrix) (offset : Std.Usize) :
  Result (core.result.Result keys.PublicKey error.Error)
  := do
  loop
    (fun (iter1, t1, offset1) => keys.PublicKey.from_bytes_loop.body bytes
      iter1 t1 offset1)
    (iter, t, offset)

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::from_bytes]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.PublicKey.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result keys.PublicKey error.Error)
  := do
  let i := Slice.len bytes
  if i != params.PUBLIC_KEY_BYTES
  then ok (core.result.Result.Err error.Error.KeyLength)
  else
    keys.PublicKey.from_bytes_loop { start := 0#usize, «end» := 7#usize } bytes
      (alloc.vec.Vec.new ring.Matrix) 0#usize

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::as_bytes]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.PublicKey.as_bytes
  (self : keys.PublicKey) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.bytes)

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::message]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.Secrets.message_loop.body
  (scale : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (message : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some n =>
    let i ← Array.index_usize message n
    let i1 ← i * scale
    let a ← Array.update message n i1
    ok (cont (iter1, a))

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::message]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.Secrets.message_loop
  (iter : core.ops.range.Range Std.Usize) (message : Array Std.I32 256#usize)
  (scale : Std.I32) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, message1) => keys.Secrets.message_loop.body scale iter1
      message1)
    (iter, message)

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::message]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.Secrets.message
  (self : keys.Secrets) (index : Std.Usize) (row : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  let message := Array.repeat 256#usize 0#i32
  if index < 6#usize
  then
    let i ← index + 1#usize
    let rank ← Array.index_usize params.RANKS i
    let block ← row / rank
    let i1 ← index + 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I32 256#usize))) self.s i1
    let i2 ← row % rank
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v i2
    let (message1, shift) ←
      if index < 2#usize
      then
        do
        let layer ← Array.index_usize params.STRETCH_LAYERS index
        let i3 ← lift (UScalar.cast .U32 block)
        let i4 ← i3 + 1#u32
        let i5 ← i4 * layer.base_bits
        let shift1 ← layer.modulus_bits - i5
        ok (f, shift1)
      else
        do
        let i3 ← index - 2#usize
        let fl ← Array.index_usize params.FAN_LAYERS i3
        let message2 ← expand.fan.FanLayer.copy_part fl f block message 0#usize
        ok (message2, params.SCALE_BITS)
    let scale ← 1#i32 <<< shift
    keys.Secrets.message_loop { start := 0#usize, «end» := ring.DEGREE }
      message1 scale
  else ok message

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::encrypt]: loop body 1:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.Secrets.encrypt_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (index : Std.Usize) (row : Std.Usize) (message : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some n =>
    let i ← Array.index_usize message n
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I32 256#usize))) v index
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v1 row
    let i1 ← Array.index_usize a n
    let i2 ← i + i1
    let i3 ← lift (IScalar.cast .I64 i2)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) t row
    let i4 ← Array.index_usize a1 n
    let i5 ← ring.centre i4
    let unreduced ← i3 - i5
    let i6 ←
      if index < 2#usize
      then
        do
        let s ← Array.index_usize params.SHAPES index
        let i7 ← s.modulus - 1#i64
        ok (unreduced &&& i7)
      else ring.raise unreduced
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t row
    let a3 ← Array.update a2 n i6
    let v2 := index_mut_back a3
    ok (cont (iter1, v2))

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::encrypt]: loop 1:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.Secrets.encrypt_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (index : Std.Usize) (t : alloc.vec.Vec (Array Std.I64 256#usize))
  (row : Std.Usize) (message : Array Std.I32 256#usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, t1) => keys.Secrets.encrypt_loop0_loop0.body v index row
      message iter1 t1)
    (iter, t)

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::encrypt]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.Secrets.encrypt_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (index : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some row =>
    let message ← keys.Secrets.message { s := v, e := v1 } index row
    let t1 ←
      keys.Secrets.encrypt_loop0_loop0
        { start := 0#usize, «end» := ring.DEGREE } v1 index t row message
    ok (cont (iter1, t1))

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::encrypt]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.Secrets.encrypt_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (index : Std.Usize) (t : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, t1) => keys.Secrets.encrypt_loop0.body v v1 index iter1 t1)
    (iter, t)

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::encrypt]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.Secrets.encrypt
  (self : keys.Secrets) (index : Std.Usize) (a : ring.Matrix) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) self.s index
  let s := alloc.vec.Vec.deref v
  let t ← ring.Matrix.product a s
  let s1 ← Array.index_usize params.SHAPES index
  keys.Secrets.encrypt_loop0 { start := 0#usize, «end» := s1.rows } self.s
    self.e index t

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::encrypt_shared]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.Secrets.encrypt_shared
  (self : keys.Secrets) (index : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let m ← cache.shared index
  keys.Secrets.encrypt self index m

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::from_secrets]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.PublicKey.from_secrets_loop.body
  (secrets : keys.Secrets) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (t : alloc.vec.Vec ring.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec ring.Matrix)) ((alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec ring.Matrix)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes, t))
  | some index =>
    let v ← keys.Secrets.encrypt_shared secrets index
    let s := alloc.vec.Vec.deref v
    let (m, bytes1) ← keys.append_layer bytes index s
    let t1 ← alloc.vec.Vec.push t m
    ok (cont (iter1, bytes1, t1))

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::from_secrets]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.PublicKey.from_secrets_loop
  (iter : core.ops.range.Range Std.Usize) (secrets : keys.Secrets)
  (bytes : alloc.vec.Vec Std.U8) (t : alloc.vec.Vec ring.Matrix) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec ring.Matrix))
  := do
  loop
    (fun (iter1, bytes1, t1) => keys.PublicKey.from_secrets_loop.body secrets
      iter1 bytes1 t1)
    (iter, bytes, t)

/-- [lattice_vrf::keys::{lattice_vrf::keys::PublicKey}::from_secrets]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.PublicKey.from_secrets
  (secrets : keys.Secrets) : Result keys.PublicKey := do
  let bytes := alloc.vec.Vec.with_capacity Std.U8 params.PUBLIC_KEY_BYTES
  let (bytes1, t) ←
    keys.PublicKey.from_secrets_loop { start := 0#usize, «end» := 6#usize }
      secrets bytes (alloc.vec.Vec.new ring.Matrix)
  let s := alloc.vec.Vec.deref bytes1
  let binding ← keys.binding_matrix s
  let v ← keys.Secrets.encrypt secrets 6#usize binding
  let s1 := alloc.vec.Vec.deref v
  let (m, bytes2) ← keys.append_layer bytes1 6#usize s1
  let t1 ← alloc.vec.Vec.push t m
  let s2 := alloc.vec.Vec.deref bytes2
  let hash1 ← hash.KeyHash.new s2
  ok { bytes := bytes2, t := t1, binding, hash := hash1 }

/-- [lattice_vrf::keys::{impl core::cmp::PartialEq<lattice_vrf::keys::PublicKey> for lattice_vrf::keys::PublicKey}::eq]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  (self : keys.PublicKey) (other : keys.PublicKey) : Result Bool := do
  alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.bytes
    other.bytes

/-- [lattice_vrf::keys::{impl core::cmp::PartialEq<lattice_vrf::keys::PublicKey> for lattice_vrf::keys::PublicKey}::ne]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.ne
  (self : keys.PublicKey) (other : keys.PublicKey) : Result Bool := do
  let b ← keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq self other
  ok (¬ b)

/-- Trait implementation: [lattice_vrf::keys::{impl core::cmp::PartialEq<lattice_vrf::keys::PublicKey> for lattice_vrf::keys::PublicKey}]
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[reducible]
def _root_.lattice_vrf.keys.PublicKey.Insts.CoreCmpPartialEqPublicKey : core.cmp.PartialEq
  keys.PublicKey keys.PublicKey := {
  eq := keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  ne := keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.ne
}

/-- [lattice_vrf::keys::TERNARY_ELEMENTS]
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.keys.TERNARY_ELEMENTS : Std.Usize := 324#usize

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::new]: loop body 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.Secrets.new_loop0.body
  (ternary : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (taken : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Std.Usize) ((alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, taken))
  | some i =>
    let i1 ← Array.index_usize params.RANKS i
    let i2 ← taken + i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I32 256#usize)) ternary { start := taken, «end» := i2 }
    let v ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
        core.clone.CloneI32) s1
    let s2 ← alloc.vec.Vec.push s v
    let i3 ← Array.index_usize params.RANKS i
    let taken1 ← taken + i3
    ok (cont (iter1, s2, taken1))

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::new]: loop 0:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.Secrets.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (ternary : alloc.vec.Vec (Array Std.I32 256#usize)) (taken : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, s1, taken1) => keys.Secrets.new_loop0.body ternary iter1 s1
      taken1)
    (iter, s, taken)

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::new]: loop body 1:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.keys.Secrets.new_loop1.body
  (ternary : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (taken : Std.Usize)
  (e : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))) (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some index =>
    let s ← Array.index_usize params.SHAPES index
    let i ← taken + s.rows
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I32 256#usize)) ternary { start := taken, «end» := i }
    let v ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
        core.clone.CloneI32) s1
    let e1 ← alloc.vec.Vec.push e v
    let s2 ← Array.index_usize params.SHAPES index
    let taken1 ← taken + s2.rows
    ok (cont (iter1, taken1, e1))

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::new]: loop 1:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
@[rust_loop]
def _root_.lattice_vrf.keys.Secrets.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (ternary : alloc.vec.Vec (Array Std.I32 256#usize)) (taken : Std.Usize)
  (e : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, taken1, e1) => keys.Secrets.new_loop1.body ternary iter1
      taken1 e1)
    (iter, taken, e)

/-- [lattice_vrf::keys::{lattice_vrf::keys::Secrets}::new]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.Secrets.new (seed : Array Std.U8 32#usize) : Result keys.Secrets := do
  let s ← lift (Array.to_slice seed)
  let stream ← hash.xof hash.SECRETS s
  let i ← Array.index_usize params.RANKS 0#usize
  let (v, stream1) ← sample.fixed_weight stream i params.FIRST_SECRET_WEIGHT
  let s1 ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I32
      256#usize))) v
  let i1 ← Array.index_usize params.RANKS 0#usize
  let i2 ← i1 * ring.DEGREE
  let used ← i2 * sample.PLACE_BYTES
  let (ternary, _) ← sample.ternary stream1 keys.TERNARY_ELEMENTS used
  let (s2, taken) ←
    keys.Secrets.new_loop0 { start := 1#usize, «end» := 7#usize } s1 ternary
      0#usize
  let e ←
    keys.Secrets.new_loop1 { start := 0#usize, «end» := 7#usize } ternary taken
      (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I32 256#usize)))
  ok { s := s2, e }

end lattice_vrf
