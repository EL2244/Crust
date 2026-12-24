-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.LeanMod
import VrfRust.AsconVrf.Funs.LeanTranscript
import VrfRust.AsconVrf.Funs.PrimitivesField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::line_check::TERMS]
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.line_check.TERMS : Result Std.Usize := do
  let i ← lean.MASKS
  let i1 ← ascon.statement.WitnessBits.LEN + i
  let i2 ← ascon.constraints.PRODUCT_CONSTRAINTS
  i1 + i2

/-- [ascon_vrf::lean::line_check::combine]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.line_check.combine_loop.body
  (weights : Slice primitives.field.Gf128)
  (terms : Slice primitives.field.Gf128) (before : Std.Usize)
  (after : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array primitives.field.Gf128 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 4#usize)) (Array primitives.field.Gf128 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some line =>
    let i ← lean.line_check.TERMS
    let i1 ← line * i
    let i2 ← line + 1#usize
    let i3 ← lean.line_check.TERMS
    let i4 ← i2 * i3
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.field.Gf128) weights { start := i1, «end» := i4 }
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice primitives.field.Gf128)
        row { «end» := before }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice primitives.field.Gf128)
        terms { «end» := before }
    let g ← primitives.field.Gf128.dot s s1
    let i5 ← before + line
    let g1 ← Slice.index_usize terms i5
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice primitives.field.Gf128)
        row { start := after }
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice primitives.field.Gf128)
        terms { start := after }
    let g3 ← primitives.field.Gf128.dot s2 s3
    let g4 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g2 g3
    let a ← Array.update sums line g4
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::line_check::combine]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.line_check.combine_loop
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice primitives.field.Gf128)
  (terms : Slice primitives.field.Gf128) (before : Std.Usize)
  (after : Std.Usize) (sums : Array primitives.field.Gf128 4#usize) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  loop
    (fun (iter1, sums1) => lean.line_check.combine_loop.body weights terms
      before after iter1 sums1)
    (iter, sums)

/-- [ascon_vrf::lean::line_check::combine]:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
def _root_.ascon_vrf.lean.line_check.combine
  (weights : Slice primitives.field.Gf128)
  (terms : Slice primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  let i ← lean.DEGREE_MASKS
  let before ← ascon.statement.WitnessBits.LEN + i
  let i1 ← lean.MASKS
  let after ← ascon.statement.WitnessBits.LEN + i1
  let g ← primitives.field.Gf128.ZERO
  let sums := Array.repeat 4#usize g
  lean.line_check.combine_loop { start := 0#usize, «end» := lean.LINES }
    weights terms before after sums

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::prove]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.line_check.Lines.prove_loop0.body
  (w : ascon.statement.WitnessBits) (iter : core.ops.range.Range Std.Usize)
  (slopes : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slopes)
  | some i =>
    let b ← ascon.statement.WitnessBits.bit w i
    let g ← primitives.field.Gf128.Insts.CoreConvertFromBool.from b
    let slopes1 ← alloc.vec.Vec.push slopes g
    ok (cont (iter1, slopes1))

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::prove]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.line_check.Lines.prove_loop0
  (iter : core.ops.range.Range Std.Usize) (w : ascon.statement.WitnessBits)
  (slopes : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, slopes1) => lean.line_check.Lines.prove_loop0.body w iter1
      slopes1)
    (iter, slopes)

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::prove]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.line_check.Lines.prove_loop1.body
  (w : ascon.statement.WitnessBits) (v : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (slopes : alloc.vec.Vec primitives.field.Gf128)
  (intercepts : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128) × (alloc.vec.Vec primitives.field.Gf128))
    ((alloc.vec.Vec primitives.field.Gf128) × (alloc.vec.Vec
    primitives.field.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (slopes, intercepts))
  | some n =>
    let (a, b, c) ← ascon.constraints.product_constraint n
    let g ← Slice.index_usize v a
    let b1 ← ascon.statement.WitnessBits.bit w b
    let g1 ← primitives.field.Gf128.Insts.CoreOpsArithMulBoolGf128.mul g b1
    let g2 ← Slice.index_usize v b
    let b2 ← ascon.statement.WitnessBits.bit w a
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithMulBoolGf128.mul g2 b2
    let g4 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g1 g3
    let g5 ← Slice.index_usize v c
    let g6 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g4 g5
    let slopes1 ← alloc.vec.Vec.push slopes g6
    let g7 ← Slice.index_usize v a
    let g8 ← Slice.index_usize v b
    let g9 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g7 g8
    let intercepts1 ← alloc.vec.Vec.push intercepts g9
    ok (cont (iter1, slopes1, intercepts1))

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::prove]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.line_check.Lines.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (w : ascon.statement.WitnessBits)
  (v : Slice primitives.field.Gf128)
  (slopes : alloc.vec.Vec primitives.field.Gf128)
  (intercepts : alloc.vec.Vec primitives.field.Gf128) :
  Result ((alloc.vec.Vec primitives.field.Gf128) × (alloc.vec.Vec
    primitives.field.Gf128))
  := do
  loop
    (fun (iter1, slopes1, intercepts1) =>
      lean.line_check.Lines.prove_loop1.body w v iter1 slopes1 intercepts1)
    (iter, slopes, intercepts)

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::prove]:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
def _root_.ascon_vrf.lean.line_check.Lines.prove
  (transcript : lean.transcript.Transcript)
  (witness : ascon.statement.WitnessBits)
  (witness_intercepts : Slice primitives.field.Gf128)
  (masks : Array primitives.field.Gf128 12#usize)
  (mask_intercepts : Array primitives.field.Gf128 12#usize) :
  Result lean.line_check.Lines
  := do
  let i ← lean.line_check.TERMS
  let slopes := alloc.vec.Vec.with_capacity primitives.field.Gf128 i
  let slopes1 ←
    lean.line_check.Lines.prove_loop0
      { start := 0#usize, «end» := ascon.statement.WitnessBits.LEN } witness
      slopes
  let s ← lift (Array.to_slice masks)
  let slopes2 ←
    alloc.vec.Vec.extend_from_slice primitives.field.Gf128.Insts.CoreCloneClone
      slopes1 s
  let i1 ← lean.line_check.TERMS
  let intercepts := alloc.vec.Vec.with_capacity primitives.field.Gf128 i1
  let intercepts1 ←
    alloc.vec.Vec.extend_from_slice primitives.field.Gf128.Insts.CoreCloneClone
      intercepts witness_intercepts
  let s1 ← lift (Array.to_slice mask_intercepts)
  let intercepts2 ←
    alloc.vec.Vec.extend_from_slice primitives.field.Gf128.Insts.CoreCloneClone
      intercepts1 s1
  let i2 ← ascon.constraints.PRODUCT_CONSTRAINTS
  let (slopes3, intercepts3) ←
    lean.line_check.Lines.prove_loop1 { start := 0#usize, «end» := i2 } witness
      witness_intercepts slopes2 intercepts2
  let i3 ← lean.line_check.TERMS
  let i4 ← lean.LINES * i3
  let weights ← lean.transcript.Transcript.weights transcript i4
  let s2 := alloc.vec.Vec.deref weights
  let s3 := alloc.vec.Vec.deref slopes3
  let a ← lean.line_check.combine s2 s3
  let s4 := alloc.vec.Vec.deref weights
  let s5 := alloc.vec.Vec.deref intercepts3
  let a1 ← lean.line_check.combine s4 s5
  ok { slopes := a, intercepts := a1 }

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::recover]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.line_check.Lines.recover_loop0.body
  (delta : primitives.field.Gf128) (q : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some n =>
    let (a, b, c) ← ascon.constraints.product_constraint n
    let g ← Slice.index_usize q a
    let g1 ← Slice.index_usize q b
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g g1
    let g3 ← Slice.index_usize q c
    let g4 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g3 delta
    let g5 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g2 g4
    let terms1 ← alloc.vec.Vec.push terms g5
    ok (cont (iter1, terms1))

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::recover]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.line_check.Lines.recover_loop0
  (iter : core.ops.range.Range Std.Usize) (delta : primitives.field.Gf128)
  (q : Slice primitives.field.Gf128)
  (terms : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, terms1) => lean.line_check.Lines.recover_loop0.body delta q
      iter1 terms1)
    (iter, terms)

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::recover]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.line_check.Lines.recover_loop1.body
  (slopes : Array primitives.field.Gf128 4#usize)
  (delta : primitives.field.Gf128) (iter : core.ops.range.Range Std.Usize)
  (intercepts : Array primitives.field.Gf128 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 4#usize)) (Array primitives.field.Gf128 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done intercepts)
  | some line =>
    let (g, index_mut_back) ← Array.index_mut_usize intercepts line
    let g1 ← Array.index_usize slopes line
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 delta
    let g3 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g2
    let a := index_mut_back g3
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::recover]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.line_check.Lines.recover_loop1
  (iter : core.ops.range.Range Std.Usize)
  (slopes : Array primitives.field.Gf128 4#usize)
  (delta : primitives.field.Gf128)
  (intercepts : Array primitives.field.Gf128 4#usize) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  loop
    (fun (iter1, intercepts1) => lean.line_check.Lines.recover_loop1.body
      slopes delta iter1 intercepts1)
    (iter, intercepts)

/-- [ascon_vrf::lean::line_check::{ascon_vrf::lean::line_check::Lines}::recover]:
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
def _root_.ascon_vrf.lean.line_check.Lines.recover
  (transcript : lean.transcript.Transcript)
  (slopes : Array primitives.field.Gf128 4#usize)
  (witness_tags : Slice primitives.field.Gf128)
  (mask_tags : Array primitives.field.Gf128 12#usize)
  (delta : primitives.field.Gf128) :
  Result lean.line_check.Lines
  := do
  let i ← lean.line_check.TERMS
  let terms := alloc.vec.Vec.with_capacity primitives.field.Gf128 i
  let terms1 ←
    alloc.vec.Vec.extend_from_slice primitives.field.Gf128.Insts.CoreCloneClone
      terms witness_tags
  let s ← lift (Array.to_slice mask_tags)
  let terms2 ←
    alloc.vec.Vec.extend_from_slice primitives.field.Gf128.Insts.CoreCloneClone
      terms1 s
  let i1 ← ascon.constraints.PRODUCT_CONSTRAINTS
  let terms3 ←
    lean.line_check.Lines.recover_loop0 { start := 0#usize, «end» := i1 } delta
      witness_tags terms2
  let i2 ← lean.line_check.TERMS
  let i3 ← lean.LINES * i2
  let v ← lean.transcript.Transcript.weights transcript i3
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref terms3
  let intercepts ← lean.line_check.combine s1 s2
  let intercepts1 ←
    lean.line_check.Lines.recover_loop1
      { start := 0#usize, «end» := lean.LINES } slopes delta intercepts
  ok { slopes, intercepts := intercepts1 }

end ascon_vrf
