-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.LeanParams
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::salt::{ascon_vrf::lean::salt::Salt}::label_keys]:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
def _root_.ascon_vrf.lean.salt.Salt.label_keys
  (self : lean.salt.Salt) (count : Std.Usize) :
  Result (alloc.vec.Vec primitives.backend.chosen.Block)
  := do
  let i ← 1#u128 <<< 63#i32
  let i1 ← 2#usize * count
  oracle.keystream self.keys i i1

/-- [ascon_vrf::lean::salt::{ascon_vrf::lean::salt::Salt}::tree_cipher]:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
def _root_.ascon_vrf.lean.salt.Salt.tree_cipher
  (self : lean.salt.Salt) (kind : Std.U128) (tree : lean.params.TreeShape)
  (position : Std.Usize) :
  Result (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  := do
  let i ← kind <<< 64#i32
  let i1 ← lift (UScalar.cast .U128 tree.index)
  let i2 ← i1 <<< 32#i32
  let i3 ← lift (i ||| i2)
  let i4 ← lift (UScalar.cast .U128 position)
  let point ← lift (i3 ||| i4)
  let b ← primitives.backend.chosen.Block.new point
  let b1 ← oracle.encrypt256 self.keys b
  oracle.aes128 b1

/-- [ascon_vrf::lean::salt::{ascon_vrf::lean::salt::Salt}::leaf_cipher]:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
def _root_.ascon_vrf.lean.salt.Salt.leaf_cipher
  (self : lean.salt.Salt) (tree : lean.params.TreeShape) (n : Std.Usize) :
  Result (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  := do
  lean.salt.Salt.tree_cipher self 1#u128 tree n

/-- [ascon_vrf::lean::salt::{ascon_vrf::lean::salt::Salt}::node_cipher]:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
def _root_.ascon_vrf.lean.salt.Salt.node_cipher
  (self : lean.salt.Salt) (tree : lean.params.TreeShape) (level : Std.Usize) :
  Result (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  := do
  lean.salt.Salt.tree_cipher self 0#u128 tree level

/-- [ascon_vrf::lean::salt::RELATION_ID]
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.salt.RELATION_ID : Result Std.Usize := do
  let i ← 1#usize <<< 1#i32
  let i1 ← ascon.constraints.DEGREE <<< 3#i32
  let i2 ← lift (i ||| i1)
  let i3 ← ascon.statement.WitnessBits.LEN <<< 10#i32
  ok (i2 ||| i3)

/-- [ascon_vrf::lean::salt::header]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.salt.header_loop0.body
  (params : lean.params.Params) (iter : core.ops.range.Range Std.Usize)
  (header : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done header)
  | some index =>
    let ts ← lean.params.Params.tree params index
    let i ← lift (UScalar.cast .U128 ts.depth)
    let header1 ← primitives.bits.store header i 4#usize
    ok (cont (iter1, header1))

/-- [ascon_vrf::lean::salt::header]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.salt.header_loop0
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (header : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, header1) => lean.salt.header_loop0.body params iter1 header1)
    (iter, header)

/-- [ascon_vrf::lean::salt::header]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.salt.header_loop1.body
  (iter : core.ops.range.Range Std.Usize) (header : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done header)
  | some _ =>
    let header1 ← primitives.bits.store header 0#u128 4#usize
    ok (cont (iter1, header1))

/-- [ascon_vrf::lean::salt::header]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.salt.header_loop1
  (iter : core.ops.range.Range Std.Usize) (header : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, header1) => lean.salt.header_loop1.body iter1 header1)
    (iter, header)

/-- [ascon_vrf::lean::salt::header]:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
def _root_.ascon_vrf.lean.salt.header
  (params : lean.params.Params) : Result (alloc.vec.Vec Std.U8) := do
  let i ← 4#usize + lean.params.Params.MAX_TREES
  let i1 ← 4#usize * i
  let header := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← lean.salt.RELATION_ID
  let i3 ← lift (UScalar.cast .U128 i2)
  let header1 ← primitives.bits.store header i3 4#usize
  let i4 ← lean.params.Params.tree_count params
  let i5 ← lift (UScalar.cast .U128 i4)
  let header2 ← primitives.bits.store header1 i5 4#usize
  let i6 ← lean.params.Params.challenge_bits params
  let i7 ← lift (UScalar.cast .U128 i6)
  let header3 ← primitives.bits.store header2 i7 4#usize
  let i8 ← lean.params.Params.commitment_bytes params
  let i9 ← lift (UScalar.cast .U128 i8)
  let header4 ← primitives.bits.store header3 i9 4#usize
  let i10 ← lean.params.Params.tree_count params
  let header5 ←
    lean.salt.header_loop0 { start := 0#usize, «end» := i10 } params header4
  let i11 ← lean.params.Params.tree_count params
  lean.salt.header_loop1
    { start := i11, «end» := lean.params.Params.MAX_TREES } header5

/-- [ascon_vrf::lean::salt::{ascon_vrf::lean::salt::Salt}::new]:
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
def _root_.ascon_vrf.lean.salt.Salt.new
  (params : lean.params.Params) (statement : ascon.statement.Statement) :
  Result lean.salt.Salt
  := do
  let header ← lean.salt.header params
  let key := statement.commitment
  let s := alloc.vec.Vec.deref header
  let bytes ← oracle.salt s key statement.input statement.value
  let a ← oracle.aes256 bytes
  ok { bytes, keys := a }

end ascon_vrf
