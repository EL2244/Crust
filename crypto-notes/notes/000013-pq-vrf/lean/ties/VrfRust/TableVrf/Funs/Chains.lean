-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import VrfRust.TableVrf.Funs.Error
import VrfRust.TableVrf.Funs.Merkle
import VrfRust.TableVrf.Funs.Node
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::chains::walk_lanes]: loop body 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop_body]
def _root_.table_vrf.chains.walk_lanes_loop.body
  (iter : core.ops.range.Range Std.U32) (x : node.Node node.Lanes) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (node.Node node.Lanes))
    (node.Node node.Lanes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done x)
  | some _ => let x1 ← hash.step_lanes x
              ok (cont (iter1, x1))

/-- [table_vrf::chains::walk_lanes]: loop 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop]
def _root_.table_vrf.chains.walk_lanes_loop
  (iter : core.ops.range.Range Std.U32) (x : node.Node node.Lanes) :
  Result (node.Node node.Lanes)
  := do
  loop
    (fun (iter1, x1) => chains.walk_lanes_loop.body iter1 x1)
    (iter, x)

/-- [table_vrf::chains::walk_lanes]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[reducible]
def _root_.table_vrf.chains.walk_lanes
  (secrets : node.Node node.Lanes) (steps : Std.U32) :
  Result (node.Node node.Lanes)
  := do
  chains.walk_lanes_loop { start := 0#u32, «end» := steps } secrets

/-- [table_vrf::chains::heads]: loop body 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop_body]
def _root_.table_vrf.chains.heads_loop.body
  (count : Std.U32) (length : Std.U32) (seed : types.Seed)
  (heads : alloc.vec.Vec (node.Node Std.U32)) (first : Std.U32) :
  Result (ControlFlow (types.Seed × (alloc.vec.Vec (node.Node Std.U32)) ×
    Std.U32) (alloc.vec.Vec (node.Node Std.U32)))
  := do
  if first < count
  then
    let l ← node.Lanes.counting first 1#u32
    let ends ← hash.chain_end_lanes seed l
    let i ← count - first
    let left ← lift (UScalar.cast .Usize i)
    let lanes ← if left < node.LANES
                then ok left
                else ok node.LANES
    let n ← chains.walk_lanes ends length
    let heads1 ← node.NodeLanes.append_lanes n lanes heads
    let i1 ← lift (UScalar.cast .U32 node.LANES)
    let first1 ← first + i1
    ok (cont (seed, heads1, first1))
  else ok (done heads)

/-- [table_vrf::chains::heads]: loop 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop]
def _root_.table_vrf.chains.heads_loop
  (seed : types.Seed) (count : Std.U32) (length : Std.U32)
  (heads : alloc.vec.Vec (node.Node Std.U32)) (first : Std.U32) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  loop
    (fun (seed1, heads1, first1) => chains.heads_loop.body count length seed1
      heads1 first1)
    (seed, heads, first)

/-- [table_vrf::chains::heads]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.heads
  (seed : types.Seed) (count : Std.U32) (length : Std.U32) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  let i ← lift (UScalar.cast .Usize count)
  let heads := alloc.vec.Vec.with_capacity (node.Node Std.U32) i
  chains.heads_loop seed count length heads 0#u32

/-- [table_vrf::chains::{table_vrf::chains::CachedChain}::derive]: loop body 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop_body]
def _root_.table_vrf.chains.CachedChain.derive_loop.body
  (iter : core.ops.range.Range Std.U32) (x : node.Node Std.U32)
  (secrets : alloc.vec.Vec (node.Node Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (node.Node Std.U32) ×
    (alloc.vec.Vec (node.Node Std.U32))) (alloc.vec.Vec (node.Node Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done secrets)
  | some _ =>
    let x1 ← hash.step x
    let secrets1 ← alloc.vec.Vec.push secrets x1
    ok (cont (iter1, x1, secrets1))

/-- [table_vrf::chains::{table_vrf::chains::CachedChain}::derive]: loop 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop]
def _root_.table_vrf.chains.CachedChain.derive_loop
  (iter : core.ops.range.Range Std.U32) (x : node.Node Std.U32)
  (secrets : alloc.vec.Vec (node.Node Std.U32)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  loop
    (fun (iter1, x1, secrets1) => chains.CachedChain.derive_loop.body iter1 x1
      secrets1)
    (iter, x, secrets)

/-- [table_vrf::chains::{table_vrf::chains::CachedChain}::derive]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.CachedChain.derive
  (seed : types.Seed) (chain : Std.U32) (length : Std.U32) :
  Result chains.CachedChain
  := do
  let x ← hash.chain_end seed chain
  let i ← lift (UScalar.cast .Usize length)
  let secrets := alloc.vec.Vec.with_capacity (node.Node Std.U32) i
  let secrets1 ← alloc.vec.Vec.push secrets x
  let secrets2 ←
    chains.CachedChain.derive_loop { start := 1#u32, «end» := length } x
      secrets1
  ok { chain, secrets := secrets2 }

/-- [table_vrf::chains::{table_vrf::chains::Chains}::generate]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Chains.generate
  (seed : types.Seed) (count : Std.U32) (length : Std.U32) :
  Result chains.Chains
  := do
  let (heads, i, v) ←
    if count = 1#u32
    then
      do
      let «only» ← chains.CachedChain.derive seed 0#u32 length
      let i1 ← lift (UScalar.cast .Usize length)
      let i2 ← i1 - 1#usize
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (node.Node
          Std.U32)) «only».secrets i2
      let head ← hash.step n
      let heads1 ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (node.Node Std.U32)) head
      ok (heads1, «only».chain, «only».secrets)
    else
      do
      let v1 ← chains.heads seed count length
      ok (v1, 0#u32, alloc.vec.Vec.new (node.Node Std.U32))
  let t ← merkle.Tree.new node.NodeU32.Insts.Table_vrfMerkleBranch heads
  ok { seed, length, tree := t, cached := { chain := i, secrets := v } }

/-- [table_vrf::chains::{table_vrf::chains::Chains}::root]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Chains.root
  (self : chains.Chains) : Result (node.Node Std.U32) := do
  merkle.Tree.root node.NodeU32.Insts.Table_vrfMerkleBranch self.tree

/-- [table_vrf::chains::{table_vrf::chains::Chains}::cached_secret]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Chains.cached_secret
  (self : chains.Chains) (position : chains.Position) :
  Result ((node.Node Std.U32) × chains.Chains)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.cached.secrets
  let cc ←
    if b
    then chains.CachedChain.derive self.seed position.chain self.length
    else
      if self.cached.chain != position.chain
      then chains.CachedChain.derive self.seed position.chain self.length
      else ok self.cached
  let i ← self.length - position.step
  let i1 ← lift (UScalar.cast .Usize i)
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (node.Node
      Std.U32)) cc.secrets i1
  ok (n, { self with cached := cc })

/-- [table_vrf::chains::walk]: loop body 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop_body]
def _root_.table_vrf.chains.walk_loop.body
  (iter : core.ops.range.Range Std.U32) (x : node.Node Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (node.Node Std.U32))
    (node.Node Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done x)
  | some _ => let x1 ← hash.step x
              ok (cont (iter1, x1))

/-- [table_vrf::chains::walk]: loop 0:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[rust_loop]
def _root_.table_vrf.chains.walk_loop
  (iter : core.ops.range.Range Std.U32) (x : node.Node Std.U32) :
  Result (node.Node Std.U32)
  := do
  loop
    (fun (iter1, x1) => chains.walk_loop.body iter1 x1)
    (iter, x)

/-- [table_vrf::chains::walk]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
@[reducible]
def _root_.table_vrf.chains.walk
  (secret : node.Node Std.U32) (steps : Std.U32) :
  Result (node.Node Std.U32)
  := do
  chains.walk_loop { start := 0#u32, «end» := steps } secret

/-- [table_vrf::chains::{table_vrf::chains::Chains}::secret]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Chains.secret
  (self : chains.Chains) (position : chains.Position) :
  Result (node.Node Std.U32)
  := do
  let n := self.seed
  let «end» ← hash.chain_end n position.chain
  let i ← self.length - position.step
  chains.walk «end» i

/-- [table_vrf::chains::{table_vrf::chains::Chains}::open]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Chains.open
  (self : chains.Chains) (chain : Std.U32) (secret : node.Node Std.U32) :
  Result chains.Opening
  := do
  let siblings ←
    merkle.Tree.append_siblings node.NodeU32.Insts.Table_vrfMerkleBranch
      self.tree chain (alloc.vec.Vec.new (node.Node Std.U32))
  ok { secret, path := siblings }

/-- [table_vrf::chains::{impl core::clone::Clone for table_vrf::chains::Opening}::clone]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Opening.Insts.CoreCloneClone.clone
  (self : chains.Opening) : Result chains.Opening := do
  let n ← node.Node.Insts.CoreCloneClone.clone core.clone.CloneU32 self.secret
  let p ← merkle.Path.Insts.CoreCloneClone.clone self.path
  ok { secret := n, path := p }

/-- [table_vrf::chains::{impl core::cmp::PartialEq<table_vrf::chains::Opening> for table_vrf::chains::Opening}::eq]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Opening.Insts.CoreCmpPartialEqOpening.eq
  (self : chains.Opening) (other : chains.Opening) : Result Bool := do
  let b ←
    node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 self.secret
      other.secret
  if b
  then merkle.Path.Insts.CoreCmpPartialEqPath.eq self.path other.path
  else ok false

/-- [table_vrf::chains::{table_vrf::chains::Opening}::size]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Opening.size (height : Std.Usize) : Result Std.Usize := do
  let i ← 1#usize + height
  node.NodeU32.BYTES * i

/-- [table_vrf::chains::{table_vrf::chains::Opening}::read]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Opening.read
  (bytes : Slice Std.U8) (height : Std.Usize) :
  Result (core.result.Result chains.Opening error.Error)
  := do
  let i ← chains.Opening.size height
  let r ← error.check_length bytes i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← node.read_words 8#usize bytes 0#usize
    let p ← merkle.Path.read bytes node.NodeU32.BYTES height
    ok (core.result.Result.Ok { secret := a, path := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      chains.Opening (core.convert.FromSame error.Error) residual

/-- [table_vrf::chains::{table_vrf::chains::Opening}::write]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Opening.write
  (self : chains.Opening) (bytes : Slice Std.U8) : Result (Slice Std.U8) := do
  let a := self.secret
  let s ← lift (Array.to_slice a)
  let bytes1 ← node.write_words bytes 0#usize s
  merkle.Path.write self.path bytes1 node.NodeU32.BYTES

/-- [table_vrf::chains::{impl core::cmp::PartialEq<table_vrf::chains::Position> for table_vrf::chains::Position}::eq]:
    Source: 'designs/d-hash/rust/src/chains.rs' -/
def _root_.table_vrf.chains.Position.Insts.CoreCmpPartialEqPosition.eq
  (self : chains.Position) (other : chains.Position) : Result Bool := do
  if self.chain = other.chain
  then ok (self.step = other.step)
  else ok false

end table_vrf
