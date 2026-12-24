-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendMod
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesField
import VrfRust.AsconRing.Funs.VoleithGadgetTables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::voleith::tree::LEAVES]
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.voleith.tree.LEAVES : Result Std.Usize :=
  params.GROUPS <<< params.INDEX_BITS

/-- [ascon_ring_vrf::voleith::tree::leaf_position]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_vrf.voleith.tree.leaf_position
  (group : Std.Usize) (index : Std.Usize) : Result Std.Usize := do
  let i ← index * params.GROUPS
  let i1 ← voleith.tree.LEAVES
  let i2 ← i1 + i
  i2 + group

/-- [ascon_ring_vrf::voleith::challenge::mark_path]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.challenge.mark_path_loop.body
  (hidden : Slice Bool) (node : Std.Usize) :
  Result (ControlFlow ((Slice Bool) × Std.Usize) (Slice Bool))
  := do
  if node > 0#usize
  then
    let s ← Slice.update hidden node true
    let node1 ← node / 2#usize
    ok (cont (s, node1))
  else ok (done hidden)

/-- [ascon_ring_vrf::voleith::challenge::mark_path]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.challenge.mark_path_loop
  (hidden : Slice Bool) (node : Std.Usize) : Result (Slice Bool) := do
  loop
    (fun (hidden1, node1) => voleith.challenge.mark_path_loop.body hidden1
      node1)
    (hidden, node)

/-- [ascon_ring_vrf::voleith::challenge::mark_path]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.challenge.mark_path
  (hidden : Slice Bool) (node : Std.Usize) : Result (Slice Bool) := do
  voleith.challenge.mark_path_loop hidden node

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::hidden_leaf]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.hidden_leaf
  (self : voleith.challenge.Challenge) (group : Std.Usize) :
  Result Std.Usize
  := do
  let i ← group * params.INDEX_BITS
  let i1 ← self >>> i
  let i2 ← 1#u128 <<< params.INDEX_BITS
  let i3 ← i1 % i2
  ok (UScalar.cast .Usize i3)

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::opened_nodes]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.opened_nodes_loop0.body
  (self : voleith.challenge.Challenge) (iter : core.ops.range.Range Std.Usize)
  (hidden : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hidden)
  | some group =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hidden)
    let i ← voleith.challenge.Challenge.hidden_leaf self group
    let i1 ← voleith.tree.leaf_position group i
    let s1 ← voleith.challenge.mark_path s i1
    let hidden1 := deref_mut_back s1
    ok (cont (iter1, hidden1))

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::opened_nodes]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.opened_nodes_loop0
  (iter : core.ops.range.Range Std.Usize) (self : voleith.challenge.Challenge)
  (hidden : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, hidden1) =>
      voleith.challenge.Challenge.opened_nodes_loop0.body self iter1 hidden1)
    (iter, hidden)

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::opened_nodes]: loop body 1:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.opened_nodes_loop1.body
  (hidden : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some parent =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) hidden
        parent
    if b
    then
      let i ← 2#usize * parent
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) hidden
          i
      let nodes1 ←
        if b1
        then ok nodes
        else do
             let i1 ← 2#usize * parent
             alloc.vec.Vec.push nodes i1
      let i1 ← 2#usize * parent
      let i2 ← i1 + 1#usize
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) hidden
          i2
      if b2
      then ok (cont (iter1, nodes1))
      else
        let i3 ← 2#usize * parent
        let i4 ← i3 + 1#usize
        let nodes2 ← alloc.vec.Vec.push nodes1 i4
        ok (cont (iter1, nodes2))
    else ok (cont (iter1, nodes))

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::opened_nodes]: loop 1:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.opened_nodes_loop1
  (iter : core.ops.range.Range Std.Usize) (hidden : alloc.vec.Vec Bool)
  (nodes : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, nodes1) => voleith.challenge.Challenge.opened_nodes_loop1.body
      hidden iter1 nodes1)
    (iter, nodes)

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::opened_nodes]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.opened_nodes
  (self : voleith.challenge.Challenge) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← voleith.tree.LEAVES
  let i1 ← 2#usize * i
  let hidden ← alloc.vec.from_elem core.clone.CloneBool false i1
  let hidden1 ←
    voleith.challenge.Challenge.opened_nodes_loop0
      { start := 0#usize, «end» := params.GROUPS } self hidden
  let i2 ← voleith.tree.LEAVES
  voleith.challenge.Challenge.opened_nodes_loop1
    { start := 1#usize, «end» := i2 } hidden1 (alloc.vec.Vec.new Std.Usize)

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::new]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.new
  (bits : Std.U128) : Result (Option voleith.challenge.Challenge) := do
  let i ← params.CHALLENGE_BITS
  let i1 ← 1#u128 <<< i
  let i2 ← bits % i1
  if i2 = 0#u128
  then ok none
  else
    let v ← voleith.challenge.Challenge.opened_nodes bits
    let i3 := alloc.vec.Vec.len v
    if i3 > params.MAX_OPENED_SEEDS
    then ok none
    else ok (some bits)

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::with_work]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.with_work
  (bits : Std.U128) (work : Std.U64) :
  Result (Option voleith.challenge.Challenge)
  := do
  let i ← 1#u64 <<< params.GRINDING_BITS
  let i1 ← work % i
  if i1 != 0#u64
  then ok none
  else voleith.challenge.Challenge.new bits

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::search]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.search_loop.body
  (first : Std.U64) (bits : Array Std.U128 8#usize)
  (work : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option (Std.U32 ×
    voleith.challenge.Challenge)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 ← Array.index_usize bits i
    let i2 ← Array.index_usize work i
    let o1 ← voleith.challenge.Challenge.with_work i1 i2
    match o1 with
    | none => ok (cont iter1)
    | some challenge =>
      let i3 ← lift (UScalar.cast .U64 i)
      let i4 ← first + i3
      let i5 ← lift (UScalar.cast .U32 i4)
      ok (done (some (i5, challenge)))

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::search]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.search_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.U64)
  (bits : Array Std.U128 8#usize) (work : Array Std.U64 8#usize) :
  Result (Option (Std.U32 × voleith.challenge.Challenge))
  := do
  loop
    (fun iter1 => voleith.challenge.Challenge.search_loop.body first bits work
      iter1)
    iter

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::search]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.search
  (h3 : Array Std.U64 4#usize) (first : Std.U64) :
  Result (Option (Std.U32 × voleith.challenge.Challenge))
  := do
  let (bits, work) ← oracle.grinding h3 first
  voleith.challenge.Challenge.search_loop
    { start := 0#usize, «end» := backend.BATCH } first bits work

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::grind]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.grind_loop.body
  (h3 : Array Std.U64 4#usize) (first : Std.U64) :
  Result (ControlFlow Std.U64 (Option (Std.U32 × voleith.challenge.Challenge)))
  := do
  let i ← 1#u64 <<< 32#i32
  if first < i
  then
    let o ← voleith.challenge.Challenge.search h3 first
    match o with
    | none =>
      let i1 ← lift (UScalar.cast .U64 backend.BATCH)
      let first1 ← first + i1
      ok (cont first1)
    | some _ => ok (done o)
  else ok (done none)

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::grind]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.grind_loop
  (h3 : Array Std.U64 4#usize) (first : Std.U64) :
  Result (Option (Std.U32 × voleith.challenge.Challenge))
  := do
  loop
    (fun first1 => voleith.challenge.Challenge.grind_loop.body h3 first1)
    first

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::grind]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.grind
  (h3 : Array Std.U64 4#usize) :
  Result (Option (Std.U32 × voleith.challenge.Challenge))
  := do
  voleith.challenge.Challenge.grind_loop h3 0#u64

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::bits]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.bits
  (self : voleith.challenge.Challenge) : Result Std.U128 := do
  ok self

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::delta]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.delta
  (self : voleith.challenge.Challenge) : Result primitives.field.Gf128 := do
  let s ← lift (Array.to_slice voleith.gadget.tables.LIFT)
  primitives.field.Gf128.subset_sum s self

/-- [ascon_ring_vrf::voleith::challenge::{ascon_ring_vrf::voleith::challenge::Challenge}::follows]:
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
def _root_.ascon_ring_vrf.voleith.challenge.Challenge.follows
  (self : voleith.challenge.Challenge) (h3 : Array Std.U64 4#usize)
  (counter : Std.U32) :
  Result Bool
  := do
  let i ← lift (UScalar.cast .U64 counter)
  let (bits, work) ← oracle.grinding h3 i
  let i1 ← Array.index_usize work 0#usize
  let i2 ← 1#u64 <<< params.GRINDING_BITS
  let i3 ← i1 % i2
  if i3 = 0#u64
  then let i4 ← Array.index_usize bits 0#usize
       ok (i4 = self)
  else ok false

end ascon_ring_vrf
