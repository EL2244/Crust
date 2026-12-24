-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendMod
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesBits
import VrfRust.AsconRing.Funs.PrimitivesField
import VrfRust.AsconRing.Funs.PrimitivesSecret
import VrfRust.AsconRing.Funs.VoleithChallenge
import VrfRust.AsconRing.Funs.VoleithGadgetTables
import VrfRust.AsconRing.Funs.VoleithTree
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::voleith::vole::witness_part]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.witness_part_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (tape : primitives.bits.Bits 22#usize) (words : Array Std.U64 19#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (primitives.bits.Bits
    22#usize) × (Array Std.U64 19#usize)) (Array Std.U64 19#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← Array.index_usize tape i
    let a ← Array.update words i i1
    ok (cont (iter1, tape, a))

/-- [ascon_ring_vrf::voleith::vole::witness_part]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.witness_part_loop
  (iter : core.ops.range.Range Std.Usize)
  (tape : primitives.bits.Bits 22#usize) (words : Array Std.U64 19#usize) :
  Result (Array Std.U64 19#usize)
  := do
  loop
    (fun (iter1, tape1, words1) => voleith.vole.witness_part_loop.body iter1
      tape1 words1)
    (iter, tape, words)

/-- [ascon_ring_vrf::voleith::vole::witness_part]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.witness_part
  (tape : primitives.bits.Bits 22#usize) :
  Result (primitives.bits.Bits 19#usize)
  := do
  let words := Array.repeat 19#usize 0#u64
  let words1 ←
    voleith.vole.witness_part_loop
      { start := 0#usize, «end» := params.WITNESS_WORDS } tape words
  let i ← params.WITNESS_BITS
  let i1 ← i % 64#usize
  let i2 ← 1#u64 <<< i1
  let i3 ← i2 - 1#u64
  let i4 ← params.WITNESS_BITS
  let i5 ← i4 / 64#usize
  let i6 ← Array.index_usize words1 i5
  let i7 ← lift (i6 &&& i3)
  let words2 ← Array.update words1 i5 i7
  ok words2

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::corrections]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.corrections_loop.body
  (self : voleith.vole.TapeSums) (iter : core.ops.range.Range Std.Usize)
  (corrections : Array (primitives.bits.Bits 19#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (primitives.bits.Bits 19#usize) 11#usize)) (Array (primitives.bits.Bits
    19#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done corrections)
  | some group =>
    let (b, index_mut_back) ← Array.index_mut_usize corrections group
    let v := self.totals
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 22#usize)) v group
    let b2 ← voleith.vole.witness_part b1
    let b3 ← primitives.bits.Bits.xor_assign b b2
    let a := index_mut_back b3
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::corrections]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.corrections_loop
  (iter : core.ops.range.Range Std.Usize) (self : voleith.vole.TapeSums)
  (corrections : Array (primitives.bits.Bits 19#usize) 11#usize) :
  Result (Array (primitives.bits.Bits 19#usize) 11#usize)
  := do
  loop
    (fun (iter1, corrections1) => voleith.vole.TapeSums.corrections_loop.body
      self iter1 corrections1)
    (iter, corrections)

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::corrections]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.corrections
  (self : voleith.vole.TapeSums) (witness : primitives.bits.Bits 19#usize) :
  Result (Array (primitives.bits.Bits 19#usize) 11#usize)
  := do
  let corrections := Array.repeat 11#usize witness
  voleith.vole.TapeSums.corrections_loop
    { start := 0#usize, «end» := params.GROUPS } self corrections

/-- [ascon_ring_vrf::voleith::vole::accumulate]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.accumulate_loop.body
  (first : Std.Usize) (pending : Slice (primitives.bits.Bits 22#usize))
  (index : Std.Usize) (rows : Slice (primitives.bits.Bits 22#usize))
  (sum : primitives.bits.Bits 22#usize) (t : Std.Usize) :
  Result (ControlFlow ((Slice (primitives.bits.Bits 22#usize)) ×
    (primitives.bits.Bits 22#usize) × Std.Usize) ((Slice (primitives.bits.Bits
    22#usize)) × (primitives.bits.Bits 22#usize) × Std.Usize))
  := do
  let i ← index >>> t
  let i1 ← lift (i &&& 1#usize)
  if i1 = 1#usize
  then
    let i2 ← first + t
    let (b, index_mut_back) ← Slice.index_mut_usize rows i2
    let b1 ← primitives.bits.Bits.xor_assign b sum
    let b2 ← Slice.index_usize pending t
    let sum1 ← primitives.bits.Bits.xor_assign sum b2
    let t1 ← t + 1#usize
    let s := index_mut_back b1
    ok (cont (s, sum1, t1))
  else ok (done (rows, sum, t))

/-- [ascon_ring_vrf::voleith::vole::accumulate]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.accumulate_loop
  (rows : Slice (primitives.bits.Bits 22#usize)) (first : Std.Usize)
  (pending : Slice (primitives.bits.Bits 22#usize)) (index : Std.Usize)
  (sum : primitives.bits.Bits 22#usize) (t : Std.Usize) :
  Result ((Slice (primitives.bits.Bits 22#usize)) × (primitives.bits.Bits
    22#usize) × Std.Usize)
  := do
  loop
    (fun (rows1, sum1, t1) => voleith.vole.accumulate_loop.body first pending
      index rows1 sum1 t1)
    (rows, sum, t)

/-- [ascon_ring_vrf::voleith::vole::accumulate]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.accumulate
  (rows : Slice (primitives.bits.Bits 22#usize)) (first : Std.Usize)
  (pending : Slice (primitives.bits.Bits 22#usize)) (index : Std.Usize)
  (sum : primitives.bits.Bits 22#usize) :
  Result ((Slice (primitives.bits.Bits 22#usize)) × (Slice
    (primitives.bits.Bits 22#usize)))
  := do
  let (rows1, sum1, t) ←
    voleith.vole.accumulate_loop rows first pending index sum 0#usize
  let pending1 ← Slice.update pending t sum1
  ok (rows1, pending1)

/-- [ascon_ring_vrf::voleith::vole::sum_group]: loop body 1:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.sum_group_loop0_loop0.body
  (group : Std.Usize) (batch : Std.Usize)
  (leaves : Array voleith.tree.Leaf 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (primitives.bits.Bits 22#usize))
  (pending : Slice (primitives.bits.Bits 22#usize))
  (commitments : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (primitives.bits.Bits 22#usize)) × (Slice (primitives.bits.Bits 22#usize))
    × (alloc.vec.Vec (Array Std.U64 4#usize))) ((Slice (primitives.bits.Bits
    22#usize)) × (Slice (primitives.bits.Bits 22#usize)) × (alloc.vec.Vec
    (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, pending, commitments))
  | some i =>
    let i1 ← backend.BATCH * batch
    let index ← i1 + i
    let i2 ← group * params.INDEX_BITS
    let l ← Array.index_usize leaves i
    let (rows1, pending1) ←
      voleith.vole.accumulate rows i2 pending index l.tape
    let l1 ← Array.index_usize leaves i
    let commitments1 ← alloc.vec.Vec.push commitments l1.commitment
    ok (cont (iter1, rows1, pending1, commitments1))

/-- [ascon_ring_vrf::voleith::vole::sum_group]: loop 1:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.sum_group_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (group : Std.Usize)
  (rows : Slice (primitives.bits.Bits 22#usize))
  (pending : Slice (primitives.bits.Bits 22#usize))
  (commitments : alloc.vec.Vec (Array Std.U64 4#usize)) (batch : Std.Usize)
  (leaves : Array voleith.tree.Leaf 8#usize) :
  Result ((Slice (primitives.bits.Bits 22#usize)) × (Slice
    (primitives.bits.Bits 22#usize)) × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, rows1, pending1, commitments1) =>
      voleith.vole.sum_group_loop0_loop0.body group batch leaves iter1 rows1
      pending1 commitments1)
    (iter, rows, pending, commitments)

/-- [ascon_ring_vrf::voleith::vole::sum_group]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.sum_group_loop0.body
  (tree : voleith.tree.SeedTree) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (primitives.bits.Bits 22#usize))
  (pending : Slice (primitives.bits.Bits 22#usize))
  (commitments : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (primitives.bits.Bits 22#usize)) × (Slice (primitives.bits.Bits 22#usize))
    × (alloc.vec.Vec (Array Std.U64 4#usize))) ((Slice (primitives.bits.Bits
    22#usize)) × (Slice (primitives.bits.Bits 22#usize)) × (alloc.vec.Vec
    (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, pending, commitments))
  | some batch =>
    let i ← backend.BATCH * batch
    let leaves ← voleith.tree.SeedTree.leaves tree group i
    let (rows1, pending1, commitments1) ←
      voleith.vole.sum_group_loop0_loop0
        { start := 0#usize, «end» := backend.BATCH } group rows pending
        commitments batch leaves
    ok (cont (iter1, rows1, pending1, commitments1))

/-- [ascon_ring_vrf::voleith::vole::sum_group]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.sum_group_loop0
  (iter : core.ops.range.Range Std.Usize) (tree : voleith.tree.SeedTree)
  (group : Std.Usize) (rows : Slice (primitives.bits.Bits 22#usize))
  (pending : Slice (primitives.bits.Bits 22#usize))
  (commitments : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result ((Slice (primitives.bits.Bits 22#usize)) × (Slice
    (primitives.bits.Bits 22#usize)) × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, rows1, pending1, commitments1) =>
      voleith.vole.sum_group_loop0.body tree group iter1 rows1 pending1
      commitments1)
    (iter, rows, pending, commitments)

/-- [ascon_ring_vrf::voleith::vole::sum_group]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.sum_group
  (tree : voleith.tree.SeedTree) (group : Std.Usize)
  (rows : Slice (primitives.bits.Bits 22#usize))
  (pending : Slice (primitives.bits.Bits 22#usize))
  (commitments : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result ((Slice (primitives.bits.Bits 22#usize)) × (Slice
    (primitives.bits.Bits 22#usize)) × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let i ← 1#usize <<< params.INDEX_BITS
  let i1 ← i / backend.BATCH
  voleith.vole.sum_group_loop0 { start := 0#usize, «end» := i1 } tree group
    rows pending commitments

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::new]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.new_loop.body
  (tree : voleith.tree.SeedTree) (iter : core.ops.range.Range Std.Usize)
  (rows : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize))
  (totals : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize))
  (pending : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize))
  (commitments : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize)) ×
    (primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize)) ×
    (primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize)) ×
    (alloc.vec.Vec (Array Std.U64 4#usize))) ((primitives.secret.SecretBuffer
    (primitives.bits.Bits 22#usize)) × (primitives.secret.SecretBuffer
    (primitives.bits.Bits 22#usize)) × (alloc.vec.Vec (Array Std.U64
    4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, totals, commitments))
  | some group =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut pending)
    let (s2, s3, commitments1) ←
      voleith.vole.sum_group tree group s s1 commitments
    let v := deref_mut_back1 s3
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 22#usize)) v params.INDEX_BITS
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 22#usize)) totals group
    let v1 := index_mut_back b
    let v2 := deref_mut_back s2
    ok (cont (iter1, v2, v1, v, commitments1))

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::new]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.new_loop
  (iter : core.ops.range.Range Std.Usize) (tree : voleith.tree.SeedTree)
  (rows : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize))
  (totals : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize))
  (pending : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize))
  (commitments : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result ((primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize)) ×
    (primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize)) ×
    (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, rows1, totals1, pending1, commitments1) =>
      voleith.vole.TapeSums.new_loop.body tree iter1 rows1 totals1 pending1
      commitments1)
    (iter, rows, totals, pending, commitments)

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::new]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.new
  (tree : voleith.tree.SeedTree) :
  Result (voleith.vole.TapeSums × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let b ← primitives.bits.Bits.zero 22#usize
  let i ← params.CHALLENGE_BITS
  let rows ←
    primitives.secret.SecretBuffer.filled
      (primitives.bits.Bits.Insts.CoreMarkerCopy 22#usize)
      (primitives.bits.Bits.Insts.CoreDefaultDefault 22#usize) b i
  let b1 ← primitives.bits.Bits.zero 22#usize
  let totals ←
    primitives.secret.SecretBuffer.filled
      (primitives.bits.Bits.Insts.CoreMarkerCopy 22#usize)
      (primitives.bits.Bits.Insts.CoreDefaultDefault 22#usize) b1 params.GROUPS
  let b2 ← primitives.bits.Bits.zero 22#usize
  let i1 ← params.INDEX_BITS + 1#usize
  let pending ←
    primitives.secret.SecretBuffer.filled
      (primitives.bits.Bits.Insts.CoreMarkerCopy 22#usize)
      (primitives.bits.Bits.Insts.CoreDefaultDefault 22#usize) b2 i1
  let i2 ← voleith.tree.LEAVES
  let i3 ← 2#usize * i2
  let commitments := alloc.vec.Vec.with_capacity (Array Std.U64 4#usize) i3
  let (rows1, totals1, commitments1) ←
    voleith.vole.TapeSums.new_loop { start := 0#usize, «end» := params.GROUPS }
      tree rows totals pending commitments
  ok ({ rows := rows1, totals := totals1 }, commitments1)

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::witness_tag]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.witness_tag_loop.body
  (self : voleith.vole.TapeSums) (column : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some row =>
    let i ← Array.index_usize voleith.gadget.tables.LIFT row
    let v := self.rows
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 22#usize)) v row
    let i1 ← primitives.bits.Bits.get b column
    let g ← primitives.field.Gf128.times_bit i i1
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g
    ok (cont (iter1, sum1))

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::witness_tag]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.witness_tag_loop
  (iter : core.ops.range.Range Std.Usize) (self : voleith.vole.TapeSums)
  (column : Std.Usize) (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, sum1) => voleith.vole.TapeSums.witness_tag_loop.body self
      column iter1 sum1)
    (iter, sum)

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::witness_tag]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.witness_tag
  (self : voleith.vole.TapeSums) (column : Std.Usize) :
  Result primitives.field.Gf128
  := do
  let i ← params.CHALLENGE_BITS
  voleith.vole.TapeSums.witness_tag_loop { start := 0#usize, «end» := i } self
    column primitives.field.Gf128.ZERO

/-- [ascon_ring_vrf::voleith::vole::as_tape]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.as_tape_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (bits : primitives.bits.Bits 19#usize) (tape : primitives.bits.Bits 22#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (primitives.bits.Bits
    19#usize) × (primitives.bits.Bits 22#usize)) (primitives.bits.Bits
    22#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tape)
  | some i =>
    let i1 ← Array.index_usize bits i
    let a ← Array.update tape i i1
    ok (cont (iter1, bits, a))

/-- [ascon_ring_vrf::voleith::vole::as_tape]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.as_tape_loop
  (iter : core.ops.range.Range Std.Usize)
  (bits : primitives.bits.Bits 19#usize) (tape : primitives.bits.Bits 22#usize)
  :
  Result (primitives.bits.Bits 22#usize)
  := do
  loop
    (fun (iter1, bits1, tape1) => voleith.vole.as_tape_loop.body iter1 bits1
      tape1)
    (iter, bits, tape)

/-- [ascon_ring_vrf::voleith::vole::as_tape]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.as_tape
  (bits : primitives.bits.Bits 19#usize) :
  Result (primitives.bits.Bits 22#usize)
  := do
  let tape ← primitives.bits.Bits.zero 22#usize
  voleith.vole.as_tape_loop { start := 0#usize, «end» := params.WITNESS_WORDS }
    bits tape

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::correct]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.correct_loop.body
  (corrections : Array (primitives.bits.Bits 19#usize) 11#usize)
  (challenge : voleith.challenge.Challenge)
  (iter : core.ops.range.Range Std.Usize) (self : voleith.vole.TapeSums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    voleith.vole.TapeSums) voleith.vole.TapeSums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some row =>
    let i ← voleith.challenge.Challenge.bits challenge
    let i1 ← i >>> row
    let i2 ← lift (i1 &&& 1#u128)
    if i2 = 1#u128
    then
      let group ← row / params.INDEX_BITS
      let v := self.rows
      let (b, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (primitives.bits.Bits 22#usize)) v row
      let v1 := self.totals
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (primitives.bits.Bits 22#usize)) v1 group
      let b2 ← primitives.bits.Bits.xor_assign b b1
      let v2 := index_mut_back b2
      let (b3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (primitives.bits.Bits 22#usize)) v2 row
      let b4 ← Array.index_usize corrections group
      let b5 ← voleith.vole.as_tape b4
      let b6 ← primitives.bits.Bits.xor_assign b3 b5
      let v3 := index_mut_back1 b6
      ok (cont (iter1, { rows := v3, totals := self.totals }))
    else ok (cont (iter1, self))

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::correct]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.correct_loop
  (iter : core.ops.range.Range Std.Usize) (self : voleith.vole.TapeSums)
  (corrections : Array (primitives.bits.Bits 19#usize) 11#usize)
  (challenge : voleith.challenge.Challenge) :
  Result voleith.vole.TapeSums
  := do
  loop
    (fun (iter1, self1) => voleith.vole.TapeSums.correct_loop.body corrections
      challenge iter1 self1)
    (iter, self)

/-- [ascon_ring_vrf::voleith::vole::{ascon_ring_vrf::voleith::vole::TapeSums}::correct]:
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
def _root_.ascon_ring_vrf.voleith.vole.TapeSums.correct
  (self : voleith.vole.TapeSums)
  (corrections : Array (primitives.bits.Bits 19#usize) 11#usize)
  (challenge : voleith.challenge.Challenge) :
  Result voleith.vole.TapeSums
  := do
  let i ← params.CHALLENGE_BITS
  voleith.vole.TapeSums.correct_loop { start := 0#usize, «end» := i } self
    corrections challenge

end ascon_ring_vrf
