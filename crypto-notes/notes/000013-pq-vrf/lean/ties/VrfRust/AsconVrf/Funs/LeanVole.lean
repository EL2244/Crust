-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.LeanCrtMod
import VrfRust.AsconVrf.Funs.LeanMod
import VrfRust.AsconVrf.Funs.LeanParams
import VrfRust.AsconVrf.Funs.LeanProof
import VrfRust.AsconVrf.Funs.LeanSalt
import VrfRust.AsconVrf.Funs.LeanTree
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
import VrfRust.AsconVrf.Funs.PrimitivesBlock
import VrfRust.AsconVrf.Funs.PrimitivesField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::vole::add_to_planes]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.add_to_planes_loop.body
  (row : ascon.statement.WitnessBits)
  (planes : Array ascon.statement.WitnessBits 128#usize) (powers : Std.U128) :
  Result (ControlFlow ((Array ascon.statement.WitnessBits 128#usize) ×
    Std.U128) (Array ascon.statement.WitnessBits 128#usize))
  := do
  if powers != 0#u128
  then
    let i ← core.num.U128.trailing_zeros powers
    let i1 ← lift (UScalar.cast .Usize i)
    let (wb, index_mut_back) ← Array.index_mut_usize planes i1
    let wb1 ← ascon.statement.WitnessBits.add wb row
    let i2 ← powers - 1#u128
    let powers1 ← lift (powers &&& i2)
    let a := index_mut_back wb1
    ok (cont (a, powers1))
  else ok (done planes)

/-- [ascon_vrf::lean::vole::add_to_planes]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.add_to_planes_loop
  (planes : Array ascon.statement.WitnessBits 128#usize)
  (row : ascon.statement.WitnessBits) (powers : Std.U128) :
  Result (Array ascon.statement.WitnessBits 128#usize)
  := do
  loop
    (fun (planes1, powers1) => lean.vole.add_to_planes_loop.body row planes1
      powers1)
    (planes, powers)

/-- [ascon_vrf::lean::vole::add_to_planes]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.vole.add_to_planes
  (planes : Array ascon.statement.WitnessBits 128#usize)
  (row : ascon.statement.WitnessBits) (powers : Std.U128) :
  Result (Array ascon.statement.WitnessBits 128#usize)
  := do
  lean.vole.add_to_planes_loop planes row powers

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop0.body
  (self : lean.vole.Vole) (lifts : alloc.vec.Vec Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array ascon.statement.WitnessBits 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ascon.statement.WitnessBits 128#usize)) (Array ascon.statement.WitnessBits
    128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some r =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        lean.vole.Share) self.rows r
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        lifts r
    let planes1 ← lean.vole.add_to_planes planes s.witness i
    ok (cont (iter1, planes1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (self : lean.vole.Vole)
  (lifts : alloc.vec.Vec Std.U128)
  (planes : Array ascon.statement.WitnessBits 128#usize) :
  Result (Array ascon.statement.WitnessBits 128#usize)
  := do
  loop
    (fun (iter1, planes1) => lean.vole.Vole.witness_tags_loop0.body self lifts
      iter1 planes1)
    (iter, planes)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop body 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop1_loop0.body
  (planes : Array ascon.statement.WitnessBits 128#usize) (word : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (square : Array Std.U128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    128#usize)) (Array Std.U128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done square)
  | some power =>
    let wb ← Array.index_usize planes power
    let i ← Array.index_usize wb word
    let a ← Array.update square power i
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array ascon.statement.WitnessBits 128#usize) (word : Std.Usize)
  (square : Array Std.U128 128#usize) :
  Result (Array Std.U128 128#usize)
  := do
  loop
    (fun (iter1, square1) => lean.vole.Vole.witness_tags_loop1_loop0.body
      planes word iter1 square1)
    (iter, square)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop body 3:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop1_loop1.body
  (square : Array Std.U128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some column =>
    let i ← Array.index_usize square column
    let g ← primitives.field.Gf128.new i
    let tags1 ← alloc.vec.Vec.push tags g
    ok (cont (iter1, tags1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop 3:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec primitives.field.Gf128)
  (square : Array Std.U128 128#usize) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, tags1) => lean.vole.Vole.witness_tags_loop1_loop1.body square
      iter1 tags1)
    (iter, tags)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop1.body
  (planes : Array ascon.statement.WitnessBits 128#usize)
  (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some word =>
    let square := Array.repeat 128#usize 0#u128
    let square1 ←
      lean.vole.Vole.witness_tags_loop1_loop0
        { start := 0#usize, «end» := 128#usize } planes word square
    let square2 ← primitives.bits.transpose square1
    let tags1 ←
      lean.vole.Vole.witness_tags_loop1_loop1
        { start := 0#usize, «end» := 128#usize } tags square2
    ok (cont (iter1, tags1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.witness_tags_loop1
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array ascon.statement.WitnessBits 128#usize)
  (tags : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, tags1) => lean.vole.Vole.witness_tags_loop1.body planes iter1
      tags1)
    (iter, tags)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::witness_tags]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.Vole.witness_tags
  (self : lean.vole.Vole) (params : lean.params.Params) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  let lifts ← lean.crt.lifts params
  let planes := Array.repeat 128#usize ascon.statement.WitnessBits.ZERO
  let i := alloc.vec.Vec.len lifts
  let planes1 ←
    lean.vole.Vole.witness_tags_loop0 { start := 0#usize, «end» := i } self
      lifts planes
  let i1 ← ascon.statement.WitnessBits.WORDS
  let i2 ← 128#usize * i1
  let tags := alloc.vec.Vec.with_capacity primitives.field.Gf128 i2
  let i3 ← ascon.statement.WitnessBits.WORDS
  let tags1 ←
    lean.vole.Vole.witness_tags_loop1 { start := 0#usize, «end» := i3 } planes1
      tags
  alloc.vec.Vec.truncate Global tags1 ascon.statement.WitnessBits.LEN

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitment]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitment
  (self : lean.vole.LeafHash) (leaf : primitives.backend.chosen.Block)
  (index : Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U128 index)
  let b ← primitives.backend.chosen.Block.new i
  let input ←
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
      leaf b
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize))
      self.ciphers 0#usize
  let pad ← oracle.encrypt128 a input
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize))
      self.ciphers 1#usize
  let b1 ← oracle.encrypt128 a1 input
  let first ←
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b1
      pad
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize))
      self.ciphers 2#usize
  let b2 ← oracle.encrypt128 a2 input
  let second ←
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b2
      pad
  let i1 ← primitives.backend.chosen.Block.bits first
  let bytes1 ← primitives.bits.store bytes i1 primitives.block.Block.BYTES
  let i2 ← primitives.backend.chosen.Block.bits second
  let i3 ← self.commitment_bytes - primitives.block.Block.BYTES
  primitives.bits.store bytes1 i2 i3

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::new]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.new_loop.body
  (salt : lean.salt.Salt) (i : Std.Usize) (depth : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (ciphers : alloc.vec.Vec (vrf_primitives.aes.Aes
  primitives.backend.chosen.Block 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)))
    (alloc.vec.Vec (vrf_primitives.aes.Aes primitives.backend.chosen.Block
    11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ciphers)
  | some n =>
    let a ←
      lean.salt.Salt.leaf_cipher salt { index := i, depth, first_bit := i1 } n
    let ciphers1 ← alloc.vec.Vec.push ciphers a
    ok (cont (iter1, ciphers1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::new]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.new_loop
  (iter : core.ops.range.Range Std.Usize) (salt : lean.salt.Salt)
  (i : Std.Usize) (depth : Std.Usize) (i1 : Std.Usize)
  (ciphers : alloc.vec.Vec (vrf_primitives.aes.Aes
  primitives.backend.chosen.Block 11#usize)) :
  Result (alloc.vec.Vec (vrf_primitives.aes.Aes primitives.backend.chosen.Block
    11#usize))
  := do
  loop
    (fun (iter1, ciphers1) => lean.vole.LeafHash.new_loop.body salt i depth i1
      iter1 ciphers1)
    (iter, ciphers)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::new]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.new
  (params : lean.params.Params) (salt : lean.salt.Salt)
  (shape : lean.params.TreeShape) :
  Result lean.vole.LeafHash
  := do
  let commitment_bytes ← lean.params.Params.commitment_bytes params
  let i ← ascon.statement.WitnessBits.TAIL_BYTES
  let i1 ← commitment_bytes + i
  let i2 ← 8#usize * i1
  let i3 ← lean.MASKS
  let i4 ← i3 * shape.depth
  let bits ← i2 + i4
  let i5 ← core.num.Usize.div_ceil bits 128#usize
  let i6 ← 1#usize + i5
  let ciphers ←
    lean.vole.LeafHash.new_loop { start := 0#usize, «end» := i6 } salt
      shape.index shape.depth shape.first_bit (alloc.vec.Vec.new
      (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize))
  ok { commitment_bytes, depth := shape.depth, ciphers }

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::open]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.open_loop0.body
  (params : lean.params.Params) (salt : lean.salt.Salt)
  (tops : Slice (Array primitives.backend.chosen.Block 2#usize))
  (challenge : lean.params.Challenge) (iter : core.ops.range.Range Std.Usize)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block)
  (commitments : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.backend.chosen.Block) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    primitives.backend.chosen.Block) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (siblings, commitments))
  | some index =>
    let shape ← lean.params.Params.tree params index
    let hidden ← lean.params.Challenge.hidden_leaf challenge shape
    let a ← Slice.index_usize tops index
    let (leaf, siblings1) ← lean.tree.open salt shape a hidden siblings
    let lh ← lean.vole.LeafHash.new params salt shape
    let commitments1 ←
      lean.vole.LeafHash.store_commitment lh leaf hidden commitments
    ok (cont (iter1, siblings1, commitments1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::open]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.open_loop0
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (salt : lean.salt.Salt)
  (tops : Slice (Array primitives.backend.chosen.Block 2#usize))
  (challenge : lean.params.Challenge)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block)
  (commitments : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec primitives.backend.chosen.Block) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, siblings1, commitments1) => lean.vole.Vole.open_loop0.body
      params salt tops challenge iter1 siblings1 commitments1)
    (iter, siblings, commitments)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::open]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.open_loop1.body
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        primitives.backend.chosen.Block) siblings i
    let i1 ← primitives.backend.chosen.Block.bits b
    let bytes1 ← primitives.bits.store bytes i1 primitives.block.Block.BYTES
    ok (cont (iter1, bytes1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::open]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.open_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => lean.vole.Vole.open_loop1.body siblings iter1
      bytes1)
    (iter, bytes)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::open]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.Vole.open
  (params : lean.params.Params) (salt : lean.salt.Salt)
  (tops : Slice (Array primitives.backend.chosen.Block 2#usize))
  (challenge : lean.params.Challenge) (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lean.params.Params.tree_count params
  let (siblings, commitments) ←
    lean.vole.Vole.open_loop0 { start := 0#usize, «end» := i } params salt tops
      challenge (alloc.vec.Vec.new primitives.backend.chosen.Block)
      (alloc.vec.Vec.new Std.U8)
  let i1 := alloc.vec.Vec.len siblings
  let bytes1 ←
    lean.vole.Vole.open_loop1 { start := 0#usize, «end» := i1 } bytes siblings
  let s := alloc.vec.Vec.deref commitments
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s

/-- [ascon_vrf::lean::vole::BATCH]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[global_simps, irreducible] def _root_.ascon_vrf.lean.vole.BATCH : Std.Usize := 64#usize

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::total]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.IndexedSums.total_loop.body
  (self : lean.vole.IndexedSums) (iter : core.ops.range.Range Std.Usize)
  (sum : primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.backend.chosen.Block) primitives.backend.chosen.Block)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let b ← Array.index_usize self.by_position i
    let sum1 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign
        sum b
    ok (cont (iter1, sum1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::total]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.IndexedSums.total_loop
  (iter : core.ops.range.Range Std.Usize) (self : lean.vole.IndexedSums)
  (sum : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  loop
    (fun (iter1, sum1) => lean.vole.IndexedSums.total_loop.body self iter1
      sum1)
    (iter, sum)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::total]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.IndexedSums.total
  (self : lean.vole.IndexedSums) : Result primitives.backend.chosen.Block := do
  let sum ← primitives.block.Block.ZERO
  lean.vole.IndexedSums.total_loop
    { start := 0#usize, «end» := lean.vole.BATCH } self sum

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::parse]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.parse_loop0.body
  (words : Array Std.U128 11#usize) (tail : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (witness : Array Std.U128 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    7#usize)) (Array Std.U128 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done witness)
  | some i =>
    let s ← lift (Array.to_slice words)
    let i1 ← i - 1#usize
    let i2 ← 128#usize * i1
    let i3 ← tail + i2
    let i4 ← primitives.bits.window s i3
    let a ← Array.update witness i i4
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::parse]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.parse_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U128 11#usize)
  (tail : Std.Usize) (witness : Array Std.U128 7#usize) :
  Result (Array Std.U128 7#usize)
  := do
  loop
    (fun (iter1, witness1) => lean.vole.LeafHash.parse_loop0.body words tail
      iter1 witness1)
    (iter, witness)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::parse]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.parse_loop1.body
  (i : Std.Usize) (words : Array Std.U128 11#usize) (tail : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (masks : Array Std.U32 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    12#usize)) (Array Std.U32 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some m =>
    let i1 ← ascon.statement.WitnessBits.TAIL_BYTES
    let i2 ← 8#usize * i1
    let i3 ← tail + i2
    let i4 ← m * i
    let start ← i3 + i4
    let s ← lift (Array.to_slice words)
    let i5 ← primitives.bits.window s start
    let i6 ← primitives.bits.truncate i5 i
    let i7 ← lift (UScalar.cast .U32 i6)
    let a ← Array.update masks m i7
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::parse]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.parse_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (words : Array Std.U128 11#usize) (tail : Std.Usize)
  (masks : Array Std.U32 12#usize) :
  Result (Array Std.U32 12#usize)
  := do
  loop
    (fun (iter1, masks1) => lean.vole.LeafHash.parse_loop1.body i words tail
      iter1 masks1)
    (iter, masks)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::parse]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.parse
  (self : lean.vole.LeafHash) (words : Array Std.U128 11#usize) :
  Result lean.vole.Share
  := do
  let i ← 8#usize * self.commitment_bytes
  let tail ← 128#usize + i
  let i1 ← Array.index_usize words 0#usize
  let witness := Array.repeat 7#usize i1
  let i2 ← ascon.statement.WitnessBits.WORDS
  let witness1 ←
    lean.vole.LeafHash.parse_loop0 { start := 1#usize, «end» := i2 } words tail
      witness
  let i3 ← ascon.statement.WitnessBits.WORDS
  let last ← i3 - 1#usize
  let i4 ← Array.index_usize witness1 last
  let i5 ← ascon.statement.WitnessBits.LEN % 128#usize
  let i6 ← primitives.bits.truncate i4 i5
  let witness2 ← Array.update witness1 last i6
  let masks := Array.repeat 12#usize 0#u32
  let i7 ← lean.MASKS
  let masks1 ←
    lean.vole.LeafHash.parse_loop1 { start := 0#usize, «end» := i7 } 
      self.depth words tail masks
  ok { witness := witness2, masks := masks1 }

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::total]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.total_loop.body
  (sums : Slice lean.vole.IndexedSums) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U128 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    11#usize)) (Array Std.U128 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some n =>
    let is ← Slice.index_usize sums n
    let b ← lean.vole.IndexedSums.total is
    let i ← primitives.backend.chosen.Block.bits b
    let a ← Array.update words n i
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::total]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.total_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice lean.vole.IndexedSums)
  (words : Array Std.U128 11#usize) :
  Result (Array Std.U128 11#usize)
  := do
  loop
    (fun (iter1, words1) => lean.vole.LeafHash.total_loop.body sums iter1
      words1)
    (iter, words)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::total]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.total
  (self : lean.vole.LeafHash) (sums : Slice lean.vole.IndexedSums) :
  Result lean.vole.Share
  := do
  let words := Array.repeat 11#usize 0#u128
  let i := Slice.len sums
  let words1 ←
    lean.vole.LeafHash.total_loop { start := 0#usize, «end» := i } sums words
  lean.vole.LeafHash.parse self words1

/-- [ascon_vrf::lean::vole::sum_with_index_bit]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.sum_with_index_bit_loop.body
  (blocks : Slice primitives.backend.chosen.Block) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.backend.chosen.Block) primitives.backend.chosen.Block)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← i >>> t
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let b ← Slice.index_usize blocks i
      let sum1 ←
        primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign
          sum b
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [ascon_vrf::lean::vole::sum_with_index_bit]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.sum_with_index_bit_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block) (t : Std.Usize)
  (sum : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  loop
    (fun (iter1, sum1) => lean.vole.sum_with_index_bit_loop.body blocks t iter1
      sum1)
    (iter, sum)

/-- [ascon_vrf::lean::vole::sum_with_index_bit]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.sum_with_index_bit
  (blocks : Slice primitives.backend.chosen.Block) (t : Std.Usize) :
  Result primitives.backend.chosen.Block
  := do
  let sum ← primitives.block.Block.ZERO
  let i := Slice.len blocks
  lean.vole.sum_with_index_bit_loop { start := 0#usize, «end» := i } blocks t
    sum

/-- [ascon_vrf::lean::vole::BATCH_BITS]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[global_simps, irreducible] def _root_.ascon_vrf.lean.vole.BATCH_BITS : Std.Usize := 6#usize

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::with_index_bit]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.IndexedSums.with_index_bit
  (self : lean.vole.IndexedSums) (t : Std.Usize) :
  Result primitives.backend.chosen.Block
  := do
  if t < lean.vole.BATCH_BITS
  then
    let s ← lift (Array.to_slice self.by_position)
    lean.vole.sum_with_index_bit s t
  else
    let s := alloc.vec.Vec.deref self.by_batch
    let i ← t - lean.vole.BATCH_BITS
    lean.vole.sum_with_index_bit s i

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::row]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.row_loop.body
  (sums : Slice lean.vole.IndexedSums) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U128 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    11#usize)) (Array Std.U128 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some n =>
    let is ← Slice.index_usize sums n
    let b ← lean.vole.IndexedSums.with_index_bit is t
    let i ← primitives.backend.chosen.Block.bits b
    let a ← Array.update words n i
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::row]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.row_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice lean.vole.IndexedSums)
  (t : Std.Usize) (words : Array Std.U128 11#usize) :
  Result (Array Std.U128 11#usize)
  := do
  loop
    (fun (iter1, words1) => lean.vole.LeafHash.row_loop.body sums t iter1
      words1)
    (iter, words)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::row]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.row
  (self : lean.vole.LeafHash) (sums : Slice lean.vole.IndexedSums)
  (t : Std.Usize) :
  Result lean.vole.Share
  := do
  let words := Array.repeat 11#usize 0#u128
  let i := Slice.len sums
  let words1 ←
    lean.vole.LeafHash.row_loop { start := 0#usize, «end» := i } sums t words
  lean.vole.LeafHash.parse self words1

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::push]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.IndexedSums.push_loop.body
  (batch : Array primitives.backend.chosen.Block 64#usize)
  (iter : core.ops.range.Range Std.Usize) (self : lean.vole.IndexedSums)
  (all : primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lean.vole.IndexedSums
    × primitives.backend.chosen.Block) (lean.vole.IndexedSums ×
    primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, all))
  | some i =>
    let (b, index_mut_back) ← Array.index_mut_usize self.by_position i
    let b1 ← Array.index_usize batch i
    let b2 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign
        b b1
    let b3 ← Array.index_usize batch i
    let all1 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign
        all b3
    let a := index_mut_back b2
    ok (cont (iter1, { self with by_position := a }, all1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::push]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.IndexedSums.push_loop
  (iter : core.ops.range.Range Std.Usize) (self : lean.vole.IndexedSums)
  (batch : Array primitives.backend.chosen.Block 64#usize)
  (all : primitives.backend.chosen.Block) :
  Result (lean.vole.IndexedSums × primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, self1, all1) => lean.vole.IndexedSums.push_loop.body batch
      iter1 self1 all1)
    (iter, self, all)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::push]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.IndexedSums.push
  (self : lean.vole.IndexedSums)
  (batch : Array primitives.backend.chosen.Block 64#usize) :
  Result lean.vole.IndexedSums
  := do
  let all ← primitives.block.Block.ZERO
  let (self1, all1) ←
    lean.vole.IndexedSums.push_loop
      { start := 0#usize, «end» := lean.vole.BATCH } self batch all
  let v ← alloc.vec.Vec.push self1.by_batch all1
  ok { self1 with by_batch := v }

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::IndexedSums}::new]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.IndexedSums.new : Result lean.vole.IndexedSums := do
  let b ← primitives.block.Block.ZERO
  let a := Array.repeat 64#usize b
  ok
    {
      by_position := a,
      by_batch := (alloc.vec.Vec.new primitives.backend.chosen.Block)
    }

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitments]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitments_loop0.body
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (iter : core.ops.range.Range Std.Usize) (firsts : Array Std.U8 1024#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    1024#usize)) (Array Std.U8 1024#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done firsts)
  | some i =>
    let i1 ← 16#usize * i
    let i2 ← 16#usize * i
    let i3 ← i2 + 16#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) firsts
        { start := i1, «end» := i3 }
    let a ← Slice.index_usize columns 1#usize
    let b ← Array.index_usize a i
    let a1 ← primitives.block.Block.to_bytes b
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let firsts1 := index_mut_back s2
    ok (cont (iter1, firsts1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitments]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitments_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (firsts : Array Std.U8 1024#usize) :
  Result (Array Std.U8 1024#usize)
  := do
  loop
    (fun (iter1, firsts1) => lean.vole.LeafHash.store_commitments_loop0.body
      columns iter1 firsts1)
    (iter, firsts)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitments]: loop body 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitments_loop1_loop0.body
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (byte : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stripe : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done stripe)
  | some i =>
    let a ← Slice.index_usize columns 2#usize
    let b ← Array.index_usize a i
    let i1 ← primitives.backend.chosen.Block.bits b
    let i2 ← 8#usize * byte
    let i3 ← i1 >>> i2
    let i4 ← lift (UScalar.cast .U8 i3)
    let a1 ← Array.update stripe i i4
    ok (cont (iter1, a1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitments]: loop 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitments_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (byte : Std.Usize) (stripe : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, stripe1) =>
      lean.vole.LeafHash.store_commitments_loop1_loop0.body columns byte iter1
      stripe1)
    (iter, stripe)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitments]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitments_loop1.body
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some byte =>
    let stripe := Array.repeat 64#usize 0#u8
    let stripe1 ←
      lean.vole.LeafHash.store_commitments_loop1_loop0
        { start := 0#usize, «end» := lean.vole.BATCH } columns byte stripe
    let s ← lift (Array.to_slice stripe1)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitments]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitments_loop1
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => lean.vole.LeafHash.store_commitments_loop1.body
      columns iter1 bytes1)
    (iter, bytes)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::store_commitments]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.store_commitments
  (self : lean.vole.LeafHash)
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let firsts := Array.repeat 1024#usize 0#u8
  let firsts1 ←
    lean.vole.LeafHash.store_commitments_loop0
      { start := 0#usize, «end» := lean.vole.BATCH } columns firsts
  let s ← lift (Array.to_slice firsts1)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
  let i ← self.commitment_bytes - primitives.block.Block.BYTES
  lean.vole.LeafHash.store_commitments_loop1 { start := 0#usize, «end» := i }
    columns bytes1

/-- [ascon_vrf::lean::vole::encrypt_and_add]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.encrypt_and_add_loop0_loop0.body
  (pads : Array primitives.backend.chosen.Block 64#usize) (first : Std.Usize)
  (blocks : Array primitives.backend.chosen.Block 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (outputs : Array primitives.backend.chosen.Block 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.backend.chosen.Block 64#usize)) (Array
    primitives.backend.chosen.Block 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outputs)
  | some i =>
    let b ← Array.index_usize blocks i
    let i1 ← first + i
    let b1 ← Array.index_usize pads i1
    let b2 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b
        b1
    let i2 ← first + i
    let a ← Array.update outputs i2 b2
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::vole::encrypt_and_add]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.encrypt_and_add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pads : Array primitives.backend.chosen.Block 64#usize)
  (outputs : Array primitives.backend.chosen.Block 64#usize)
  (first : Std.Usize) (blocks : Array primitives.backend.chosen.Block 8#usize)
  :
  Result (Array primitives.backend.chosen.Block 64#usize)
  := do
  loop
    (fun (iter1, outputs1) => lean.vole.encrypt_and_add_loop0_loop0.body pads
      first blocks iter1 outputs1)
    (iter, outputs)

/-- [ascon_vrf::lean::vole::encrypt_and_add]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.encrypt_and_add_loop0.body
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (inputs : Array primitives.backend.chosen.Block 64#usize)
  (pads : Array primitives.backend.chosen.Block 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (outputs : Array primitives.backend.chosen.Block 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.backend.chosen.Block 64#usize)) (Array
    primitives.backend.chosen.Block 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outputs)
  | some group =>
    let first ← 8#usize * group
    let b ← primitives.block.Block.ZERO
    let blocks := Array.repeat 8#usize b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
    let i ← first + 8#usize
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.backend.chosen.Block)) inputs { start := first, «end» := i }
    let s2 ←
      core.slice.Slice.copy_from_slice
        primitives.backend.chosen.Block.Insts.CoreMarkerCopy s s1
    let blocks1 := to_slice_mut_back s2
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut blocks1)
    let s4 ← oracle.encrypt128_all cipher s3
    let blocks2 := to_slice_mut_back1 s4
    let outputs1 ←
      lean.vole.encrypt_and_add_loop0_loop0
        { start := 0#usize, «end» := 8#usize } pads outputs first blocks2
    ok (cont (iter1, outputs1))

/-- [ascon_vrf::lean::vole::encrypt_and_add]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.encrypt_and_add_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (inputs : Array primitives.backend.chosen.Block 64#usize)
  (pads : Array primitives.backend.chosen.Block 64#usize)
  (outputs : Array primitives.backend.chosen.Block 64#usize) :
  Result (Array primitives.backend.chosen.Block 64#usize)
  := do
  loop
    (fun (iter1, outputs1) => lean.vole.encrypt_and_add_loop0.body cipher
      inputs pads iter1 outputs1)
    (iter, outputs)

/-- [ascon_vrf::lean::vole::encrypt_and_add]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.encrypt_and_add
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (inputs : Array primitives.backend.chosen.Block 64#usize)
  (pads : Array primitives.backend.chosen.Block 64#usize)
  (outputs : Array primitives.backend.chosen.Block 64#usize) :
  Result (Array primitives.backend.chosen.Block 64#usize)
  := do
  let i ← lean.vole.BATCH / 8#usize
  lean.vole.encrypt_and_add_loop0 { start := 0#usize, «end» := i } cipher
    inputs pads outputs

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::expand]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.expand_loop0.body
  (leaves : Slice primitives.backend.chosen.Block) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (inputs : Array primitives.backend.chosen.Block 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.backend.chosen.Block 64#usize)) (Array
    primitives.backend.chosen.Block 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some i =>
    let i1 ← first + i
    let b ← Slice.index_usize leaves i1
    let i2 ← first + i
    let i3 ← lift (UScalar.cast .U128 i2)
    let b1 ← primitives.backend.chosen.Block.new i3
    let b2 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b
        b1
    let a ← Array.update inputs i b2
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::expand]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.expand_loop0
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Slice primitives.backend.chosen.Block) (first : Std.Usize)
  (inputs : Array primitives.backend.chosen.Block 64#usize) :
  Result (Array primitives.backend.chosen.Block 64#usize)
  := do
  loop
    (fun (iter1, inputs1) => lean.vole.LeafHash.expand_loop0.body leaves first
      iter1 inputs1)
    (iter, inputs)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::expand]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.expand_loop1.body
  (v : alloc.vec.Vec (vrf_primitives.aes.Aes primitives.backend.chosen.Block
  11#usize)) (inputs : Array primitives.backend.chosen.Block 64#usize)
  (pads : Array primitives.backend.chosen.Block 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    primitives.backend.chosen.Block 64#usize))) (Slice (Array
    primitives.backend.chosen.Block 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some n =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)) v n
    let (a1, index_mut_back) ← Slice.index_mut_usize columns n
    let a2 ← lean.vole.encrypt_and_add a inputs pads a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::expand]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.expand_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (vrf_primitives.aes.Aes primitives.backend.chosen.Block
  11#usize)) (columns : Slice (Array primitives.backend.chosen.Block 64#usize))
  (inputs : Array primitives.backend.chosen.Block 64#usize)
  (pads : Array primitives.backend.chosen.Block 64#usize) :
  Result (Slice (Array primitives.backend.chosen.Block 64#usize))
  := do
  loop
    (fun (iter1, columns1) => lean.vole.LeafHash.expand_loop1.body v inputs
      pads iter1 columns1)
    (iter, columns)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::expand]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.expand
  (self : lean.vole.LeafHash) (leaves : Slice primitives.backend.chosen.Block)
  (first : Std.Usize)
  (columns : Slice (Array primitives.backend.chosen.Block 64#usize)) :
  Result (Slice (Array primitives.backend.chosen.Block 64#usize))
  := do
  let b ← primitives.block.Block.ZERO
  let inputs := Array.repeat 64#usize b
  let (a, index_mut_back) ← Slice.index_mut_usize columns 0#usize
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let i ← first + lean.vole.BATCH
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      primitives.backend.chosen.Block) leaves { start := first, «end» := i }
  let s2 ←
    core.slice.Slice.copy_from_slice
      primitives.backend.chosen.Block.Insts.CoreMarkerCopy s s1
  let a1 := to_slice_mut_back s2
  let pads ←
    lean.vole.LeafHash.expand_loop0
      { start := 0#usize, «end» := lean.vole.BATCH } leaves first inputs
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize))
      self.ciphers 0#usize
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut pads)
  let s4 ← oracle.encrypt128_all a2 s3
  let columns1 := index_mut_back a1
  let i1 := Slice.len columns1
  let pads1 := to_slice_mut_back1 s4
  lean.vole.LeafHash.expand_loop1 { start := 1#usize, «end» := i1 }
    self.ciphers columns1 pads pads1

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::sum]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.sum_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec lean.vole.IndexedSums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lean.vole.IndexedSums)) (alloc.vec.Vec lean.vole.IndexedSums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some _ =>
    let is ← lean.vole.IndexedSums.new
    let sums1 ← alloc.vec.Vec.push sums is
    ok (cont (iter1, sums1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::sum]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.sum_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec lean.vole.IndexedSums) :
  Result (alloc.vec.Vec lean.vole.IndexedSums)
  := do
  loop
    (fun (iter1, sums1) => lean.vole.LeafHash.sum_loop0.body iter1 sums1)
    (iter, sums)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::sum]: loop body 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.sum_loop1_loop0.body
  (columns : alloc.vec.Vec (Array primitives.backend.chosen.Block 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec lean.vole.IndexedSums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lean.vole.IndexedSums)) (alloc.vec.Vec lean.vole.IndexedSums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some n =>
    let (is, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        lean.vole.IndexedSums) sums n
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        primitives.backend.chosen.Block 64#usize)) columns n
    let is1 ← lean.vole.IndexedSums.push is a
    let sums1 := index_mut_back is1
    ok (cont (iter1, sums1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::sum]: loop 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.sum_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec (Array primitives.backend.chosen.Block 64#usize))
  (sums : alloc.vec.Vec lean.vole.IndexedSums) :
  Result (alloc.vec.Vec lean.vole.IndexedSums)
  := do
  loop
    (fun (iter1, sums1) => lean.vole.LeafHash.sum_loop1_loop0.body columns
      iter1 sums1)
    (iter, sums)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::sum]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.LeafHash.sum_loop1.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (vrf_primitives.aes.Aes primitives.backend.chosen.Block
  11#usize)) (leaves : Slice primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize)
  (stand_in : Option (Std.Usize × (Array primitives.backend.chosen.Block
  2#usize))) (commitments : alloc.vec.Vec Std.U8)
  (columns : alloc.vec.Vec (Array primitives.backend.chosen.Block 64#usize))
  (sums : alloc.vec.Vec lean.vole.IndexedSums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Std.Usize ×
    (Array primitives.backend.chosen.Block 2#usize))) × (alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec (Array primitives.backend.chosen.Block 64#usize)) ×
    (alloc.vec.Vec lean.vole.IndexedSums)) ((alloc.vec.Vec
    lean.vole.IndexedSums) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, commitments))
  | some number =>
    let i2 ← lean.vole.BATCH * number
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut columns)
    let s1 ←
      lean.vole.LeafHash.expand
        { commitment_bytes := i, depth := i1, ciphers := v } leaves i2 s
    let (stand_in1, columns1, r) ←
      match stand_in with
      | none => let columns2 := deref_mut_back s1
                ok (none, columns2, iter1)
      | some p =>
        do
        let (hidden, commitment) := p
        let i3 ← hidden / lean.vole.BATCH
        let v1 ←
          if i3 = number
          then
            do
            let b ← Array.index_usize commitment 0#usize
            let columns2 := deref_mut_back s1
            let (a, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Array primitives.backend.chosen.Block 64#usize)) columns2
                1#usize
            let i4 ← hidden % lean.vole.BATCH
            let a1 ← Array.update a i4 b
            let b1 ← Array.index_usize commitment 1#usize
            let columns3 := index_mut_back a1
            let (a2, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Array primitives.backend.chosen.Block 64#usize)) columns3
                2#usize
            let i5 ← hidden % lean.vole.BATCH
            let a3 ← Array.update a2 i5 b1
            ok (index_mut_back1 a3)
          else ok (deref_mut_back s1)
        ok (stand_in, v1, iter1)
    let s2 := alloc.vec.Vec.deref columns1
    let commitments1 ←
      lean.vole.LeafHash.store_commitments
        { commitment_bytes := i, depth := i1, ciphers := v } s2 commitments
    let i3 := alloc.vec.Vec.len columns1
    let sums1 ←
      lean.vole.LeafHash.sum_loop1_loop0 { start := 0#usize, «end» := i3 }
        columns1 sums
    ok (cont (r, stand_in1, commitments1, columns1, sums1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::sum]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.LeafHash.sum_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (vrf_primitives.aes.Aes primitives.backend.chosen.Block
  11#usize)) (leaves : Slice primitives.backend.chosen.Block)
  (stand_in : Option (Std.Usize × (Array primitives.backend.chosen.Block
  2#usize))) (commitments : alloc.vec.Vec Std.U8)
  (columns : alloc.vec.Vec (Array primitives.backend.chosen.Block 64#usize))
  (sums : alloc.vec.Vec lean.vole.IndexedSums) :
  Result ((alloc.vec.Vec lean.vole.IndexedSums) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, stand_in1, commitments1, columns1, sums1) =>
      lean.vole.LeafHash.sum_loop1.body i i1 v leaves iter1 stand_in1
      commitments1 columns1 sums1)
    (iter, stand_in, commitments, columns, sums)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::LeafHash}::sum]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.LeafHash.sum
  (self : lean.vole.LeafHash) (leaves : Slice primitives.backend.chosen.Block)
  (stand_in : Option (Std.Usize × (Array primitives.backend.chosen.Block
  2#usize))) (commitments : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec lean.vole.IndexedSums) × (alloc.vec.Vec Std.U8))
  := do
  let b ← primitives.block.Block.ZERO
  let a := Array.repeat 64#usize b
  let i := alloc.vec.Vec.len self.ciphers
  let columns ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize
      primitives.backend.chosen.Block.Insts.CoreCloneClone) a i
  let i1 := alloc.vec.Vec.len columns
  let sums ←
    lean.vole.LeafHash.sum_loop0 { start := 0#usize, «end» := i1 }
      (alloc.vec.Vec.new lean.vole.IndexedSums)
  let i2 := Slice.len leaves
  let i3 ← i2 / lean.vole.BATCH
  lean.vole.LeafHash.sum_loop1 { start := 0#usize, «end» := i3 }
    self.commitment_bytes self.depth self.ciphers leaves stand_in commitments
    columns sums

/-- [ascon_vrf::lean::vole::room_for_commitments]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.room_for_commitments
  (params : lean.params.Params) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lean.params.Params.tree_count params
  let ts ← lean.params.Params.tree params 0#usize
  let most_leaves ← i <<< ts.depth
  let i1 ← lean.params.Params.commitment_bytes params
  let i2 ← most_leaves * i1
  ok (alloc.vec.Vec.with_capacity Std.U8 i2)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::commit]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.commit_loop0_loop0.body
  (hash : lean.vole.LeafHash) (sums : alloc.vec.Vec lean.vole.IndexedSums)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec lean.vole.Share) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lean.vole.Share)) (alloc.vec.Vec lean.vole.Share))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some t =>
    let s := alloc.vec.Vec.deref sums
    let s1 ← lean.vole.LeafHash.row hash s t
    let rows1 ← alloc.vec.Vec.push rows s1
    ok (cont (iter1, rows1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::commit]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec lean.vole.Share) (hash : lean.vole.LeafHash)
  (sums : alloc.vec.Vec lean.vole.IndexedSums) :
  Result (alloc.vec.Vec lean.vole.Share)
  := do
  loop
    (fun (iter1, rows1) => lean.vole.Vole.commit_loop0_loop0.body hash sums
      iter1 rows1)
    (iter, rows)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::commit]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.commit_loop0.body
  (params : lean.params.Params) (salt : lean.salt.Salt)
  (tops : Slice (Array primitives.backend.chosen.Block 2#usize))
  (iter : core.ops.range.Range Std.Usize) (commitments : alloc.vec.Vec Std.U8)
  (rows : alloc.vec.Vec lean.vole.Share)
  (totals : alloc.vec.Vec lean.vole.Share) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec lean.vole.Share) × (alloc.vec.Vec
    lean.vole.Share)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec lean.vole.Share)
    × (alloc.vec.Vec lean.vole.Share)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (commitments, rows, totals))
  | some index =>
    let shape ← lean.params.Params.tree params index
    let a ← Slice.index_usize tops index
    let leaves ← lean.tree.grow salt shape a
    let hash ← lean.vole.LeafHash.new params salt shape
    let s := alloc.vec.Vec.deref leaves
    let (sums, commitments1) ← lean.vole.LeafHash.sum hash s none commitments
    let rows1 ←
      lean.vole.Vole.commit_loop0_loop0
        { start := 0#usize, «end» := shape.depth } rows hash sums
    let s1 := alloc.vec.Vec.deref sums
    let s2 ← lean.vole.LeafHash.total hash s1
    let totals1 ← alloc.vec.Vec.push totals s2
    ok (cont (iter1, commitments1, rows1, totals1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::commit]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (salt : lean.salt.Salt)
  (tops : Slice (Array primitives.backend.chosen.Block 2#usize))
  (commitments : alloc.vec.Vec Std.U8) (rows : alloc.vec.Vec lean.vole.Share)
  (totals : alloc.vec.Vec lean.vole.Share) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec lean.vole.Share) ×
    (alloc.vec.Vec lean.vole.Share))
  := do
  loop
    (fun (iter1, commitments1, rows1, totals1) =>
      lean.vole.Vole.commit_loop0.body params salt tops iter1 commitments1
      rows1 totals1)
    (iter, commitments, rows, totals)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::commit]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.Vole.commit
  (params : lean.params.Params) (salt : lean.salt.Salt)
  (tops : Slice (Array primitives.backend.chosen.Block 2#usize)) :
  Result (lean.vole.Vole × (alloc.vec.Vec lean.vole.Share))
  := do
  let commitments ← lean.vole.room_for_commitments params
  let i ← lean.params.Params.tree_count params
  let (commitments1, rows, totals) ←
    lean.vole.Vole.commit_loop0 { start := 0#usize, «end» := i } params salt
      tops commitments (alloc.vec.Vec.new lean.vole.Share) (alloc.vec.Vec.new
      lean.vole.Share)
  let s := alloc.vec.Vec.deref commitments1
  let digest ← oracle.digest s
  ok ({ digest, rows }, totals)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Share}::add]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Share.add_loop.body
  (a : Array Std.U32 12#usize) (iter : core.ops.range.Range Std.Usize)
  (a1 : Array Std.U32 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    12#usize)) (Array Std.U32 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a1)
  | some m =>
    let i ← Array.index_usize a m
    let i1 ← Array.index_usize a1 m
    let i2 ← lift (i1 ^^^ i)
    let a2 ← Array.update a1 m i2
    ok (cont (iter1, a2))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Share}::add]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Share.add_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 12#usize)
  (a1 : Array Std.U32 12#usize) :
  Result (Array Std.U32 12#usize)
  := do
  loop
    (fun (iter1, a2) => lean.vole.Share.add_loop.body a1 iter1 a2)
    (iter, a)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Share}::add]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.Share.add
  (self : lean.vole.Share) (other : lean.vole.Share) :
  Result lean.vole.Share
  := do
  let wb ← ascon.statement.WitnessBits.add self.witness other.witness
  let i ← lean.MASKS
  let a ←
    lean.vole.Share.add_loop { start := 0#usize, «end» := i } self.masks
      other.masks
  ok { witness := wb, masks := a }

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::reconstruct]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.reconstruct_loop0_loop0.body
  (params : lean.params.Params) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.backend.chosen.Block)) (alloc.vec.Vec
    primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done siblings)
  | some t =>
    let i1 ← i + t
    let b ← lean.proof.Proof.seed { params, bytes := v } i1
    let siblings1 ← alloc.vec.Vec.push siblings b
    ok (cont (iter1, siblings1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::reconstruct]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.reconstruct_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (siblings : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (alloc.vec.Vec primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, siblings1) => lean.vole.Vole.reconstruct_loop0_loop0.body
      params v i iter1 siblings1)
    (iter, siblings)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::reconstruct]: loop body 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.reconstruct_loop0_loop1.body
  (hidden : Std.Usize) (hash : lean.vole.LeafHash)
  (sums : alloc.vec.Vec lean.vole.IndexedSums)
  (wb : ascon.statement.WitnessBits) (a : Array Std.U32 12#usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec lean.vole.Share) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lean.vole.Share)) (alloc.vec.Vec lean.vole.Share))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some t =>
    let s := alloc.vec.Vec.deref sums
    let row ← lean.vole.LeafHash.row hash s t
    let i ← lift (UScalar.cast .U128 hidden)
    let b ← primitives.bits.bit i t
    let row1 ←
      if b
      then lean.vole.Share.add row { witness := wb, masks := a }
      else ok row
    let rows1 ← alloc.vec.Vec.push rows row1
    ok (cont (iter1, rows1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::reconstruct]: loop 2:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.reconstruct_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec lean.vole.Share) (hidden : Std.Usize)
  (hash : lean.vole.LeafHash) (sums : alloc.vec.Vec lean.vole.IndexedSums)
  (wb : ascon.statement.WitnessBits) (a : Array Std.U32 12#usize) :
  Result (alloc.vec.Vec lean.vole.Share)
  := do
  loop
    (fun (iter1, rows1) => lean.vole.Vole.reconstruct_loop0_loop1.body hidden
      hash sums wb a iter1 rows1)
    (iter, rows)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::reconstruct]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.vole.Vole.reconstruct_loop0.body
  (proof : lean.proof.Proof) (salt : lean.salt.Salt)
  (params : lean.params.Params) (v : alloc.vec.Vec Std.U8)
  (challenge : lean.params.Challenge) (iter : core.ops.range.Range Std.Usize)
  (commitments : alloc.vec.Vec Std.U8) (rows : alloc.vec.Vec lean.vole.Share) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec lean.vole.Share)) ((alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec lean.vole.Share)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (commitments, rows))
  | some index =>
    let shape ← lean.params.Params.tree proof.params index
    let hidden ← lean.params.Challenge.hidden_leaf challenge shape
    let siblings ←
      lean.vole.Vole.reconstruct_loop0_loop0
        { start := 0#usize, «end» := shape.depth } params v shape.first_bit
        (alloc.vec.Vec.new primitives.backend.chosen.Block)
    let s := alloc.vec.Vec.deref siblings
    let leaves ← lean.tree.regrow salt shape s hidden
    let hash ← lean.vole.LeafHash.new proof.params salt shape
    let a ← lean.proof.Proof.commitment { params, bytes := v } index
    let s1 := alloc.vec.Vec.deref leaves
    let (sums, commitments1) ←
      lean.vole.LeafHash.sum hash s1 (some (hidden, a)) commitments
    let s2 := alloc.vec.Vec.deref sums
    let total ← lean.vole.LeafHash.total hash s2
    let wb ← lean.proof.Proof.correction { params, bytes := v } index
    let wb1 ← ascon.statement.WitnessBits.add total.witness wb
    let rows1 ←
      lean.vole.Vole.reconstruct_loop0_loop1
        { start := 0#usize, «end» := shape.depth } rows hidden hash sums wb1
        total.masks
    ok (cont (iter1, commitments1, rows1))

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::reconstruct]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.vole.Vole.reconstruct_loop0
  (proof : lean.proof.Proof) (iter : core.ops.range.Range Std.Usize)
  (salt : lean.salt.Salt) (params : lean.params.Params)
  (v : alloc.vec.Vec Std.U8) (challenge : lean.params.Challenge)
  (commitments : alloc.vec.Vec Std.U8) (rows : alloc.vec.Vec lean.vole.Share) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec lean.vole.Share))
  := do
  loop
    (fun (iter1, commitments1, rows1) => lean.vole.Vole.reconstruct_loop0.body
      proof salt params v challenge iter1 commitments1 rows1)
    (iter, commitments, rows)

/-- [ascon_vrf::lean::vole::{ascon_vrf::lean::vole::Vole}::reconstruct]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.Vole.reconstruct
  (salt : lean.salt.Salt) (proof : lean.proof.Proof)
  (challenge : lean.params.Challenge) :
  Result lean.vole.Vole
  := do
  let commitments ← lean.vole.room_for_commitments proof.params
  let i ← lean.params.Params.tree_count proof.params
  let (commitments1, rows) ←
    lean.vole.Vole.reconstruct_loop0 proof { start := 0#usize, «end» := i }
      salt proof.params proof.bytes challenge commitments (alloc.vec.Vec.new
      lean.vole.Share)
  let s := alloc.vec.Vec.deref commitments1
  let digest ← oracle.digest s
  ok { digest, rows }

/-- [ascon_vrf::lean::vole::MAX_BLOCKS]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[global_simps, irreducible] def _root_.ascon_vrf.lean.vole.MAX_BLOCKS : Std.Usize := 9#usize

/-- [ascon_vrf::lean::vole::{impl core::clone::Clone for ascon_vrf::lean::vole::Share}::clone]:
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
def _root_.ascon_vrf.lean.vole.Share.Insts.CoreCloneClone.clone
  (self : lean.vole.Share) : Result lean.vole.Share := do
  ok self

/-- Trait implementation: [ascon_vrf::lean::vole::{impl core::clone::Clone for ascon_vrf::lean::vole::Share}]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.vole.Share.Insts.CoreCloneClone : core.clone.Clone lean.vole.Share
  := {
  clone := lean.vole.Share.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::lean::vole::{impl core::marker::Copy for ascon_vrf::lean::vole::Share}]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.vole.Share.Insts.CoreMarkerCopy : core.marker.Copy lean.vole.Share
  := {
  cloneInst := lean.vole.Share.Insts.CoreCloneClone
}

end ascon_vrf
