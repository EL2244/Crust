-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.LeanSalt
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBlock
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::tree::orthomorphism]:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
def _root_.ascon_vrf.lean.tree.orthomorphism
  (x : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  let b ← primitives.backend.chosen.Block.swap_halves x
  let i ← lift (UScalar.cast .U128 core.num.U64.MAX)
  let b1 ← primitives.backend.chosen.Block.new i
  let b2 ←
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitAndBlockBlock.bitand x
      b1
  primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b b2

/-- [ascon_vrf::lean::tree::open]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.tree.open_loop.body
  (salt : lean.salt.Salt) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (hidden : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block)
  (node : primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.backend.chosen.Block) × primitives.backend.chosen.Block)
    (primitives.backend.chosen.Block × (alloc.vec.Vec
    primitives.backend.chosen.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (node, siblings))
  | some level =>
    let cipher ←
      lean.salt.Salt.node_cipher salt
        { index := i, depth := i1, first_bit := i2 } level
    let i3 ← 1#usize <<< level
    let i4 ← hidden % i3
    let i5 ← lift (UScalar.cast .U128 i4)
    let index ← primitives.backend.chosen.Block.new i5
    let b ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
        node index
    let b1 ← oracle.encrypt128 cipher b
    let b2 ← lean.tree.orthomorphism node
    let left ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
        b1 b2
    let b3 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
        left node
    let i6 ← hidden >>> level
    let turn ← lift (i6 &&& 1#usize)
    let node1 ← Array.index_usize (Array.make 2#usize [ left, b3 ]) turn
    let i7 ← lift (turn ^^^ 1#usize)
    let b4 ← Array.index_usize (Array.make 2#usize [ left, b3 ]) i7
    let siblings1 ← alloc.vec.Vec.push siblings b4
    ok (cont (iter1, siblings1, node1))

/-- [ascon_vrf::lean::tree::open]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.tree.open_loop
  (iter : core.ops.range.Range Std.Usize) (salt : lean.salt.Salt)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (hidden : Std.Usize)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block)
  (node : primitives.backend.chosen.Block) :
  Result (primitives.backend.chosen.Block × (alloc.vec.Vec
    primitives.backend.chosen.Block))
  := do
  loop
    (fun (iter1, siblings1, node1) => lean.tree.open_loop.body salt i i1 i2
      hidden iter1 siblings1 node1)
    (iter, siblings, node)

/-- [ascon_vrf::lean::tree::open]:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
def _root_.ascon_vrf.lean.tree.open
  (salt : lean.salt.Salt) (shape : lean.params.TreeShape)
  (top : Array primitives.backend.chosen.Block 2#usize) (hidden : Std.Usize)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (primitives.backend.chosen.Block × (alloc.vec.Vec
    primitives.backend.chosen.Block))
  := do
  let i ← lift (hidden &&& 1#usize)
  let node ← Array.index_usize top i
  let i1 ← lift (hidden &&& 1#usize)
  let i2 ← lift (i1 ^^^ 1#usize)
  let b ← Array.index_usize top i2
  let siblings1 ← alloc.vec.Vec.push siblings b
  lean.tree.open_loop { start := 1#usize, «end» := shape.depth } salt
    shape.index shape.depth shape.first_bit hidden siblings1 node

/-- [ascon_vrf::lean::tree::split_level]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.tree.split_level_loop0.body
  (parents : Slice primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize)
  (rights : Slice primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    primitives.backend.chosen.Block)) (Slice primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rights)
  | some j =>
    let b ← Slice.index_usize parents j
    let i ← lift (UScalar.cast .U128 j)
    let b1 ← primitives.backend.chosen.Block.new i
    let b2 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b
        b1
    let s ← Slice.update rights j b2
    ok (cont (iter1, s))

/-- [ascon_vrf::lean::tree::split_level]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.tree.split_level_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parents : Slice primitives.backend.chosen.Block)
  (rights : Slice primitives.backend.chosen.Block) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, rights1) => lean.tree.split_level_loop0.body parents iter1
      rights1)
    (iter, rights)

/-- [ascon_vrf::lean::tree::split_level]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.tree.split_level_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (parents : Slice primitives.backend.chosen.Block)
  (rights : Slice primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    primitives.backend.chosen.Block) × (Slice primitives.backend.chosen.Block))
    ((Slice primitives.backend.chosen.Block) × (Slice
    primitives.backend.chosen.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parents, rights))
  | some j =>
    let b ← Slice.index_usize rights j
    let b1 ← Slice.index_usize parents j
    let b2 ← lean.tree.orthomorphism b1
    let left ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b
        b2
    let b3 ← Slice.index_usize parents j
    let b4 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
        left b3
    let s ← Slice.update rights j b4
    let s1 ← Slice.update parents j left
    ok (cont (iter1, s1, s))

/-- [ascon_vrf::lean::tree::split_level]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.tree.split_level_loop1
  (iter : core.ops.range.Range Std.Usize)
  (parents : Slice primitives.backend.chosen.Block)
  (rights : Slice primitives.backend.chosen.Block) :
  Result ((Slice primitives.backend.chosen.Block) × (Slice
    primitives.backend.chosen.Block))
  := do
  loop
    (fun (iter1, parents1, rights1) => lean.tree.split_level_loop1.body iter1
      parents1 rights1)
    (iter, parents, rights)

/-- [ascon_vrf::lean::tree::split_level]:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
def _root_.ascon_vrf.lean.tree.split_level
  (salt : lean.salt.Salt) (shape : lean.params.TreeShape)
  (nodes : Slice primitives.backend.chosen.Block) (level : Std.Usize) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  let cipher ← lean.salt.Salt.node_cipher salt shape level
  let i ← 1#usize <<< level
  let ((parents, rest), split_at_mut_back) ←
    core.slice.Slice.split_at_mut nodes i
  let i1 := Slice.len parents
  let (rights, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice
      primitives.backend.chosen.Block) rest { «end» := i1 }
  let i2 := Slice.len parents
  let rights1 ←
    lean.tree.split_level_loop0 { start := 0#usize, «end» := i2 } parents
      rights
  let rights2 ← oracle.encrypt128_all cipher rights1
  let i3 := Slice.len parents
  let (parents1, rights3) ←
    lean.tree.split_level_loop1 { start := 0#usize, «end» := i3 } parents
      rights2
  let rest1 := index_mut_back rights3
  ok (split_at_mut_back (parents1, rest1))

/-- [ascon_vrf::lean::tree::grow]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.tree.grow_loop.body
  (salt : lean.salt.Salt) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.backend.chosen.Block)) (alloc.vec.Vec
    primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some level =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut nodes)
    let s1 ←
      lean.tree.split_level salt { index := i, depth := i1, first_bit := i2 } s
        level
    let nodes1 := deref_mut_back s1
    ok (cont (iter1, nodes1))

/-- [ascon_vrf::lean::tree::grow]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.tree.grow_loop
  (iter : core.ops.range.Range Std.Usize) (salt : lean.salt.Salt)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (nodes : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (alloc.vec.Vec primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, nodes1) => lean.tree.grow_loop.body salt i i1 i2 iter1 nodes1)
    (iter, nodes)

/-- [ascon_vrf::lean::tree::grow]:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
def _root_.ascon_vrf.lean.tree.grow
  (salt : lean.salt.Salt) (shape : lean.params.TreeShape)
  (top : Array primitives.backend.chosen.Block 2#usize) :
  Result (alloc.vec.Vec primitives.backend.chosen.Block)
  := do
  let i ← 1#usize <<< shape.depth
  let b ← primitives.block.Block.ZERO
  let nodes ←
    alloc.vec.from_elem primitives.backend.chosen.Block.Insts.CoreCloneClone b
      i
  let b1 ← Array.index_usize top 0#usize
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      primitives.backend.chosen.Block) nodes 0#usize
  let b2 ← Array.index_usize top 1#usize
  let nodes1 := index_mut_back b1
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      primitives.backend.chosen.Block) nodes1 1#usize
  let nodes2 := index_mut_back1 b2
  lean.tree.grow_loop { start := 1#usize, «end» := shape.depth } salt
    shape.index shape.depth shape.first_bit nodes2

/-- [ascon_vrf::lean::tree::regrow]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.tree.regrow_loop.body
  (salt : lean.salt.Salt) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (siblings : Slice primitives.backend.chosen.Block) (hidden : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.backend.chosen.Block)) (alloc.vec.Vec
    primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some level =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut nodes)
    let s1 ←
      lean.tree.split_level salt { index := i, depth := i1, first_bit := i2 } s
        level
    let i3 ← 2#usize <<< level
    let on_path ← hidden % i3
    let b ← Slice.index_usize siblings level
    let nodes1 := deref_mut_back s1
    let i4 ← 1#usize <<< level
    let i5 ← lift (on_path ^^^ i4)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        primitives.backend.chosen.Block) nodes1 i5
    let nodes2 := index_mut_back b
    ok (cont (iter1, nodes2))

/-- [ascon_vrf::lean::tree::regrow]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.tree.regrow_loop
  (iter : core.ops.range.Range Std.Usize) (salt : lean.salt.Salt)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (siblings : Slice primitives.backend.chosen.Block) (hidden : Std.Usize)
  (nodes : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (alloc.vec.Vec primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, nodes1) => lean.tree.regrow_loop.body salt i i1 i2 siblings
      hidden iter1 nodes1)
    (iter, nodes)

/-- [ascon_vrf::lean::tree::regrow]:
    Source: 'designs/d-symmetric/rust/src/lean/tree.rs' -/
def _root_.ascon_vrf.lean.tree.regrow
  (salt : lean.salt.Salt) (shape : lean.params.TreeShape)
  (siblings : Slice primitives.backend.chosen.Block) (hidden : Std.Usize) :
  Result (alloc.vec.Vec primitives.backend.chosen.Block)
  := do
  let i ← 1#usize <<< shape.depth
  let b ← primitives.block.Block.ZERO
  let nodes ←
    alloc.vec.from_elem primitives.backend.chosen.Block.Insts.CoreCloneClone b
      i
  let b1 ← Slice.index_usize siblings 0#usize
  let i1 ← lift (hidden &&& 1#usize)
  let i2 ← lift (i1 ^^^ 1#usize)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      primitives.backend.chosen.Block) nodes i2
  let nodes1 := index_mut_back b1
  lean.tree.regrow_loop { start := 1#usize, «end» := shape.depth } salt
    shape.index shape.depth shape.first_bit siblings hidden nodes1

end ascon_vrf
