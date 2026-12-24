-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::arch::block::{impl core::clone::Clone for rotatable_vrf::arch::block::Block}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
def _root_.rotatable_vrf.arch.block.Block.Insts.CoreCloneClone.clone
  (self : arch.block.Block) : Result arch.block.Block := do
  ok self

/-- Trait implementation: [rotatable_vrf::arch::block::{impl core::clone::Clone for rotatable_vrf::arch::block::Block}]
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.block.Block.Insts.CoreCloneClone : core.clone.Clone arch.block.Block
  := {
  clone := arch.block.Block.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::new]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
def _root_.rotatable_vrf.arch.block.Block.new
  (words : Array Std.U64 8#usize) : Result arch.block.Block := do
  ok words

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::words]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
def _root_.rotatable_vrf.arch.block.Block.words
  (self : arch.block.Block) : Result (Array Std.U64 8#usize) := do
  ok self

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::splat]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
def _root_.rotatable_vrf.arch.block.Block.splat (word : Std.U64) : Result arch.block.Block := do
  let a := Array.repeat 8#usize word
  ok a

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::xor]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.arch.block.Block.xor_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : arch.block.Block)
  (other : arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.block.Block ×
    arch.block.Block) arch.block.Block)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize other i
    let i2 ← Array.index_usize self i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update self i i3
    ok (cont (iter1, a, other))

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::xor]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.arch.block.Block.xor_loop
  (iter : core.ops.range.Range Std.Usize) (self : arch.block.Block)
  (other : arch.block.Block) :
  Result arch.block.Block
  := do
  loop
    (fun (iter1, self1, other1) => arch.block.Block.xor_loop.body iter1 self1
      other1)
    (iter, self, other)

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::xor]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.block.Block.xor
  (self : arch.block.Block) (other : arch.block.Block) :
  Result arch.block.Block
  := do
  arch.block.Block.xor_loop { start := 0#usize, «end» := 8#usize } self other

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::and]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.arch.block.Block.and_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : arch.block.Block)
  (other : arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.block.Block ×
    arch.block.Block) arch.block.Block)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize other i
    let i2 ← Array.index_usize self i
    let i3 ← lift (i2 &&& i1)
    let a ← Array.update self i i3
    ok (cont (iter1, a, other))

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::and]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.arch.block.Block.and_loop
  (iter : core.ops.range.Range Std.Usize) (self : arch.block.Block)
  (other : arch.block.Block) :
  Result arch.block.Block
  := do
  loop
    (fun (iter1, self1, other1) => arch.block.Block.and_loop.body iter1 self1
      other1)
    (iter, self, other)

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::and]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.block.Block.and
  (self : arch.block.Block) (other : arch.block.Block) :
  Result arch.block.Block
  := do
  arch.block.Block.and_loop { start := 0#usize, «end» := 8#usize } self other

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::shift_up]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.arch.block.Block.shift_up_loop.body
  (places : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.block.Block)
    arch.block.Block)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← i1 <<< places
    let a ← Array.update self i i2
    ok (cont (iter1, a))

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::shift_up]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.arch.block.Block.shift_up_loop
  (iter : core.ops.range.Range Std.Usize) (self : arch.block.Block)
  (places : Std.U32) :
  Result arch.block.Block
  := do
  loop
    (fun (iter1, self1) => arch.block.Block.shift_up_loop.body places iter1
      self1)
    (iter, self)

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::shift_up]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.block.Block.shift_up
  (self : arch.block.Block) (places : Std.U32) : Result arch.block.Block := do
  arch.block.Block.shift_up_loop { start := 0#usize, «end» := 8#usize } self
    places

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::shift_down]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.arch.block.Block.shift_down_loop.body
  (places : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.block.Block)
    arch.block.Block)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← i1 >>> places
    let a ← Array.update self i i2
    ok (cont (iter1, a))

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::shift_down]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.arch.block.Block.shift_down_loop
  (iter : core.ops.range.Range Std.Usize) (self : arch.block.Block)
  (places : Std.U32) :
  Result arch.block.Block
  := do
  loop
    (fun (iter1, self1) => arch.block.Block.shift_down_loop.body places iter1
      self1)
    (iter, self)

/-- [rotatable_vrf::arch::block::{rotatable_vrf::arch::block::Block}::shift_down]:
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.block.Block.shift_down
  (self : arch.block.Block) (places : Std.U32) : Result arch.block.Block := do
  arch.block.Block.shift_down_loop { start := 0#usize, «end» := 8#usize } self
    places

end rotatable_vrf
