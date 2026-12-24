-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.CoreSrcOption
import VrfRust.Rotatable.Funs.VoleParams
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::tree::hidden_index]:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
def _root_.rotatable_vrf.vole.tree.hidden_index
  (challenge : Std.U128) (group : Std.Usize) : Result Std.Usize := do
  let i ← group * vole.params.GROUP_BITS
  let i1 ← challenge >>> i
  let i2 ← lift (UScalar.cast .U128 vole.params.GROUP_SIZE)
  let i3 ← i1 % i2
  ok (UScalar.cast .Usize i3)

/-- [rotatable_vrf::vole::tree::LEAVES]
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.tree.LEAVES : Std.Usize := 22528#usize

/-- [rotatable_vrf::vole::tree::leaf_node]:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
def _root_.rotatable_vrf.vole.tree.leaf_node
  (group : Std.Usize) (index : Std.Usize) : Result Std.Usize := do
  let i ← index * vole.params.GROUPS
  let i1 ← vole.tree.LEAVES + i
  i1 + group

/-- [rotatable_vrf::vole::tree::copath]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.tree.copath_loop0_loop0.body
  (on_path : alloc.vec.Vec Bool) (node : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Bool) × Std.Usize) (alloc.vec.Vec Bool))
  := do
  if node > 0#usize
  then
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        on_path node
    let node1 ← node / 2#usize
    let on_path1 := index_mut_back true
    ok (cont (on_path1, node1))
  else ok (done on_path)

/-- [rotatable_vrf::vole::tree::copath]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.tree.copath_loop0_loop0
  (on_path : alloc.vec.Vec Bool) (node : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (on_path1, node1) => vole.tree.copath_loop0_loop0.body on_path1 node1)
    (on_path, node)

/-- [rotatable_vrf::vole::tree::copath]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.tree.copath_loop0.body
  (challenge : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (on_path : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done on_path)
  | some group =>
    let i ← vole.tree.hidden_index challenge group
    let node ← vole.tree.leaf_node group i
    let on_path1 ← vole.tree.copath_loop0_loop0 on_path node
    ok (cont (iter1, on_path1))

/-- [rotatable_vrf::vole::tree::copath]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.tree.copath_loop0
  (iter : core.ops.range.Range Std.Usize) (challenge : Std.U128)
  (on_path : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, on_path1) => vole.tree.copath_loop0.body challenge iter1
      on_path1)
    (iter, on_path)

/-- [rotatable_vrf::vole::tree::copath]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.tree.copath_loop1.body
  (on_path : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some node =>
    let i ← node / 2#usize
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) on_path
        i
    if b
    then
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
          on_path node
      if b1
      then ok (cont (iter1, nodes))
      else let nodes1 ← alloc.vec.Vec.push nodes node
           ok (cont (iter1, nodes1))
    else ok (cont (iter1, nodes))

/-- [rotatable_vrf::vole::tree::copath]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.tree.copath_loop1
  (iter : core.ops.range.Range Std.Usize) (on_path : alloc.vec.Vec Bool)
  (nodes : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, nodes1) => vole.tree.copath_loop1.body on_path iter1 nodes1)
    (iter, nodes)

/-- [rotatable_vrf::vole::tree::copath]:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
def _root_.rotatable_vrf.vole.tree.copath
  (challenge : Std.U128) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← 2#usize * vole.tree.LEAVES
  let on_path ← alloc.vec.from_elem core.clone.CloneBool false i
  let on_path1 ←
    vole.tree.copath_loop0 { start := 0#usize, «end» := vole.params.GROUPS }
      challenge on_path
  let i1 ← 2#usize * vole.tree.LEAVES
  vole.tree.copath_loop1 { start := 2#usize, «end» := i1 } on_path1
    (alloc.vec.Vec.new Std.Usize)

/-- [rotatable_vrf::vole::tree::grow]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.tree.grow_loop0.body
  (nodes : Slice Std.Usize) (seeds : Slice Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (tree : alloc.vec.Vec (Option Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.U128))) (alloc.vec.Vec (Option Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tree)
  | some i =>
    let i1 ← Slice.index_usize seeds i
    let i2 ← Slice.index_usize nodes i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        Std.U128)) tree i2
    let tree1 := index_mut_back (some i1)
    ok (cont (iter1, tree1))

/-- [rotatable_vrf::vole::tree::grow]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.tree.grow_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.Usize)
  (seeds : Slice Std.U128) (tree : alloc.vec.Vec (Option Std.U128)) :
  Result (alloc.vec.Vec (Option Std.U128))
  := do
  loop
    (fun (iter1, tree1) => vole.tree.grow_loop0.body nodes seeds iter1 tree1)
    (iter, tree)

/-- [rotatable_vrf::vole::tree::grow]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.tree.grow_loop1.body
  (salt : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (tree : alloc.vec.Vec (Option Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.U128))) (alloc.vec.Vec (Option Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tree)
  | some node =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.U128)) tree node
    match o1 with
    | none => ok (cont (iter1, tree))
    | some seed =>
      let children ← hash.tree salt node seed
      let i ← Array.index_usize children 0#usize
      let i1 ← 2#usize * node
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          Std.U128)) tree i1
      let i2 ← Array.index_usize children 1#usize
      let tree1 := index_mut_back (some i)
      let i3 ← 2#usize * node
      let i4 ← i3 + 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          Std.U128)) tree1 i4
      let tree2 := index_mut_back1 (some i2)
      ok (cont (iter1, tree2))

/-- [rotatable_vrf::vole::tree::grow]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.tree.grow_loop1
  (iter : core.ops.range.Range Std.Usize) (salt : Std.U128)
  (tree : alloc.vec.Vec (Option Std.U128)) :
  Result (alloc.vec.Vec (Option Std.U128))
  := do
  loop
    (fun (iter1, tree1) => vole.tree.grow_loop1.body salt iter1 tree1)
    (iter, tree)

/-- [rotatable_vrf::vole::tree::grow]:
    Source: 'designs/d-sys-transparency/rust/src/vole/tree.rs' -/
def _root_.rotatable_vrf.vole.tree.grow
  (salt : Std.U128) (nodes : Slice Std.Usize) (seeds : Slice Std.U128) :
  Result (alloc.vec.Vec (Option Std.U128))
  := do
  let i ← 2#usize * vole.tree.LEAVES
  let tree ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneU128) none i
  let i1 := Slice.len nodes
  let tree1 ←
    vole.tree.grow_loop0 { start := 0#usize, «end» := i1 } nodes seeds tree
  vole.tree.grow_loop1 { start := 1#usize, «end» := vole.tree.LEAVES } salt
    tree1

end rotatable_vrf
