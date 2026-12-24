-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendMod
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesSecret
import VrfRust.AsconRing.Funs.VoleithChallenge
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::leaves]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.leaves_loop.body
  (self : voleith.tree.SeedTree) (group : Std.Usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (positions : Array Std.U64 8#usize)
  (seeds : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U128 8#usize)) (voleith.tree.SeedTree × (Array
    Std.U64 8#usize) × (Array Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, positions, seeds))
  | some i =>
    let i1 ← first + i
    let position ← voleith.tree.leaf_position group i1
    let i2 ← lift (UScalar.cast .U64 position)
    let a ← Array.update positions i i2
    let v := self.nodes
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v
        position
    let a1 ← Array.update seeds i i3
    ok (cont (iter1, a, a1))

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::leaves]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (self : voleith.tree.SeedTree)
  (group : Std.Usize) (first : Std.Usize) (positions : Array Std.U64 8#usize)
  (seeds : Array Std.U128 8#usize) :
  Result (voleith.tree.SeedTree × (Array Std.U64 8#usize) × (Array Std.U128
    8#usize))
  := do
  loop
    (fun (iter1, positions1, seeds1) => voleith.tree.SeedTree.leaves_loop.body
      self group first iter1 positions1 seeds1)
    (iter, positions, seeds)

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::leaves]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.leaves
  (self : voleith.tree.SeedTree) (group : Std.Usize) (first : Std.Usize) :
  Result (Array voleith.tree.Leaf 8#usize)
  := do
  let positions := Array.repeat 8#usize 0#u64
  let seeds := Array.repeat 8#usize 0#u128
  let (self1, positions1, seeds1) ←
    voleith.tree.SeedTree.leaves_loop
      { start := 0#usize, «end» := backend.BATCH } self group first positions
      seeds
  oracle.leaves self1.suite self1.h0 positions1 seeds1

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::open]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.open_loop0.body
  (self : voleith.tree.SeedTree) (positions : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some i =>
    let v := self.nodes
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        positions i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i1
    let seeds1 ← alloc.vec.Vec.push seeds i2
    ok (cont (iter1, seeds1))

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::open]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.open_loop0
  (iter : core.ops.range.Range Std.Usize) (self : voleith.tree.SeedTree)
  (positions : alloc.vec.Vec Std.Usize) (seeds : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, seeds1) => voleith.tree.SeedTree.open_loop0.body self
      positions iter1 seeds1)
    (iter, seeds)

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::open]: loop body 1:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.open_loop1.body
  (challenge : voleith.challenge.Challenge)
  (commitments : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (hidden_commitments : Array (Array Std.U64 4#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 11#usize)) (Array (Array Std.U64 4#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hidden_commitments)
  | some group =>
    let i ← group <<< params.INDEX_BITS
    let i1 ← voleith.challenge.Challenge.hidden_leaf challenge group
    let i2 ← i + i1
    let a ← Slice.index_usize commitments i2
    let a1 ← Array.update hidden_commitments group a
    ok (cont (iter1, a1))

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::open]: loop 1:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.open_loop1
  (iter : core.ops.range.Range Std.Usize)
  (challenge : voleith.challenge.Challenge)
  (commitments : Slice (Array Std.U64 4#usize))
  (hidden_commitments : Array (Array Std.U64 4#usize) 11#usize) :
  Result (Array (Array Std.U64 4#usize) 11#usize)
  := do
  loop
    (fun (iter1, hidden_commitments1) => voleith.tree.SeedTree.open_loop1.body
      challenge commitments iter1 hidden_commitments1)
    (iter, hidden_commitments)

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::open]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.open
  (self : voleith.tree.SeedTree) (challenge : voleith.challenge.Challenge)
  (commitments : Slice (Array Std.U64 4#usize)) :
  Result voleith.tree.Opening
  := do
  let positions ← voleith.challenge.Challenge.opened_nodes challenge
  let i := alloc.vec.Vec.len positions
  let seeds := alloc.vec.Vec.with_capacity Std.U128 i
  let i1 := alloc.vec.Vec.len positions
  let seeds1 ←
    voleith.tree.SeedTree.open_loop0 { start := 0#usize, «end» := i1 } self
      positions seeds
  let a := Array.repeat 4#usize 0#u64
  let hidden_commitments := Array.repeat 11#usize a
  let hidden_commitments1 ←
    voleith.tree.SeedTree.open_loop1
      { start := 0#usize, «end» := params.GROUPS } challenge commitments
      hidden_commitments
  ok { challenge, seeds := seeds1, hidden_commitments := hidden_commitments1 }

/-- [ascon_ring_vrf::voleith::tree::expand]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.tree.expand_loop0.body
  (nodes : Slice Std.U128) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (positions : Array Std.U64 8#usize)
  (seeds : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U128 8#usize)) ((Array Std.U64 8#usize) × (Array
    Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (positions, seeds))
  | some i =>
    let i1 ← first + i
    let i2 ← lift (UScalar.cast .U64 i1)
    let a ← Array.update positions i i2
    let i3 ← first + i
    let i4 ← Slice.index_usize nodes i3
    let a1 ← Array.update seeds i i4
    ok (cont (iter1, a, a1))

/-- [ascon_ring_vrf::voleith::tree::expand]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.tree.expand_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U128)
  (first : Std.Usize) (positions : Array Std.U64 8#usize)
  (seeds : Array Std.U128 8#usize) :
  Result ((Array Std.U64 8#usize) × (Array Std.U128 8#usize))
  := do
  loop
    (fun (iter1, positions1, seeds1) => voleith.tree.expand_loop0.body nodes
      first iter1 positions1 seeds1)
    (iter, positions, seeds)

/-- [ascon_ring_vrf::voleith::tree::expand]: loop body 1:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.tree.expand_loop1.body
  (first : Std.Usize) (children : Array (Array Std.U128 2#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some i =>
    let a ← Array.index_usize children i
    let i1 ← Array.index_usize a 0#usize
    let i2 ← first + i
    let i3 ← 2#usize * i2
    let nodes1 ← Slice.update nodes i3 i1
    let a1 ← Array.index_usize children i
    let i4 ← Array.index_usize a1 1#usize
    let i5 ← first + i
    let i6 ← 2#usize * i5
    let i7 ← i6 + 1#usize
    let s ← Slice.update nodes1 i7 i4
    ok (cont (iter1, s))

/-- [ascon_ring_vrf::voleith::tree::expand]: loop 1:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.tree.expand_loop1
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U128)
  (first : Std.Usize) (children : Array (Array Std.U128 2#usize) 8#usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, nodes1) => voleith.tree.expand_loop1.body first children iter1
      nodes1)
    (iter, nodes)

/-- [ascon_ring_vrf::voleith::tree::expand]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_vrf.voleith.tree.expand
  (suite : params.Suite) (h0 : Array Std.U64 4#usize) (nodes : Slice Std.U128)
  (first : Std.Usize) (count : Std.Usize) :
  Result (Slice Std.U128)
  := do
  let positions := Array.repeat 8#usize 0#u64
  let seeds := Array.repeat 8#usize 0#u128
  let (positions1, seeds1) ←
    voleith.tree.expand_loop0 { start := 0#usize, «end» := backend.BATCH }
      nodes first positions seeds
  let children ← oracle.nodes suite h0 positions1 seeds1
  voleith.tree.expand_loop1 { start := 0#usize, «end» := count } nodes first
    children

/-- [ascon_ring_vrf::voleith::tree::place]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.tree.place_loop.body
  (positions : Slice Std.Usize) (seeds : Slice Std.U128) («end» : Std.Usize)
  (nodes : Slice Std.U128) (next : Std.Usize) :
  Result (ControlFlow ((Slice Std.U128) × Std.Usize) (Std.Usize × (Slice
    Std.U128)))
  := do
  let i := Slice.len positions
  if next < i
  then
    let i1 ← Slice.index_usize positions next
    if i1 < «end»
    then
      let i2 ← Slice.index_usize seeds next
      let i3 ← Slice.index_usize positions next
      let s ← Slice.update nodes i3 i2
      let next1 ← next + 1#usize
      ok (cont (s, next1))
    else ok (done (next, nodes))
  else ok (done (next, nodes))

/-- [ascon_ring_vrf::voleith::tree::place]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.tree.place_loop
  (nodes : Slice Std.U128) (positions : Slice Std.Usize)
  (seeds : Slice Std.U128) (next : Std.Usize) («end» : Std.Usize) :
  Result (Std.Usize × (Slice Std.U128))
  := do
  loop
    (fun (nodes1, next1) => voleith.tree.place_loop.body positions seeds «end»
      nodes1 next1)
    (nodes, next)

/-- [ascon_ring_vrf::voleith::tree::place]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.tree.place
  (nodes : Slice Std.U128) (positions : Slice Std.Usize)
  (seeds : Slice Std.U128) (next : Std.Usize) («end» : Std.Usize) :
  Result (Std.Usize × (Slice Std.U128))
  := do
  voleith.tree.place_loop nodes positions seeds next «end»

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::grow]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.grow_loop.body
  (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (positions : Slice Std.Usize) (seeds : Slice Std.U128)
  (v : alloc.vec.Vec Std.U128) (first : Std.Usize) (placed : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U128) × Std.Usize × Std.Usize)
    (alloc.vec.Vec Std.U128))
  := do
  let i ← voleith.tree.LEAVES
  if first < i
  then
    let count ← if first < backend.BATCH
                then ok first
                else ok backend.BATCH
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← voleith.tree.expand suite h0 s first count
    let first1 ← first + count
    let v1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i1 ← 2#usize * first1
    let (placed1, s3) ← voleith.tree.place s2 positions seeds placed i1
    let v2 := deref_mut_back1 s3
    ok (cont (v2, first1, placed1))
  else ok (done v)

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::grow]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.grow_loop
  (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (positions : Slice Std.Usize) (seeds : Slice Std.U128)
  (v : alloc.vec.Vec Std.U128) (first : Std.Usize) (placed : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (v1, first1, placed1) => voleith.tree.SeedTree.grow_loop.body suite h0
      positions seeds v1 first1 placed1)
    (v, first, placed)

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::grow]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.grow
  (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (positions : Slice Std.Usize) (seeds : Slice Std.U128) :
  Result voleith.tree.SeedTree
  := do
  let i ← voleith.tree.LEAVES
  let i1 ← 2#usize * i
  let nodes ←
    primitives.secret.SecretBuffer.filled core.marker.CopyU128
      core.default.DefaultU128 0#u128 i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut nodes)
  let i2 ← 2#usize * 2#usize
  let (placed, s1) ← voleith.tree.place s positions seeds 0#usize i2
  let v := deref_mut_back s1
  let v1 ←
    voleith.tree.SeedTree.grow_loop suite h0 positions seeds v 2#usize placed
  ok { suite, h0, nodes := v1 }

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::new]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.new
  (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (top : Array Std.U128 2#usize) :
  Result voleith.tree.SeedTree
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 2#usize, 3#usize ]))
  let s1 ← lift (Array.to_slice top)
  voleith.tree.SeedTree.grow suite h0 s s1

/-- [ascon_ring_vrf::voleith::tree::{ascon_ring_vrf::voleith::tree::SeedTree}::from_opening]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_vrf.voleith.tree.SeedTree.from_opening
  (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (opening : voleith.tree.Opening) :
  Result voleith.tree.SeedTree
  := do
  let v ← voleith.challenge.Challenge.opened_nodes opening.challenge
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref opening.seeds
  voleith.tree.SeedTree.grow suite h0 s s1

end ascon_ring_vrf
