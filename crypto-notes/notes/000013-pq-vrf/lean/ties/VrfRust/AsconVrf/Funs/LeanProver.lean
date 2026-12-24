-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.LeanDegreeCheck
import VrfRust.AsconVrf.Funs.LeanLineCheck
import VrfRust.AsconVrf.Funs.LeanMasks
import VrfRust.AsconVrf.Funs.LeanMod
import VrfRust.AsconVrf.Funs.LeanParams
import VrfRust.AsconVrf.Funs.LeanProof
import VrfRust.AsconVrf.Funs.LeanSalt
import VrfRust.AsconVrf.Funs.LeanTranscript
import VrfRust.AsconVrf.Funs.LeanVole
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
import VrfRust.AsconVrf.Funs.PrimitivesBlock
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::prover::store_corrections]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/prover.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.prover.store_corrections_loop.body
  (totals : Slice lean.vole.Share) (witness : ascon.statement.WitnessBits)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some index =>
    let s ← Slice.index_usize totals index
    let correction ← ascon.statement.WitnessBits.add s.witness witness
    let bytes1 ← ascon.statement.WitnessBits.store_tail correction bytes
    ok (cont (iter1, bytes1))

/-- [ascon_vrf::lean::prover::store_corrections]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/prover.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.prover.store_corrections_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (totals : Slice lean.vole.Share) (witness : ascon.statement.WitnessBits) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => lean.prover.store_corrections_loop.body totals
      witness iter1 bytes1)
    (iter, bytes)

/-- [ascon_vrf::lean::prover::store_corrections]:
    Source: 'designs/d-symmetric/rust/src/lean/prover.rs' -/
def _root_.ascon_vrf.lean.prover.store_corrections
  (bytes : alloc.vec.Vec Std.U8) (totals : Slice lean.vole.Share)
  (witness : ascon.statement.WitnessBits) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len totals
  lean.prover.store_corrections_loop { start := 0#usize, «end» := i } bytes
    totals witness

/-- [ascon_vrf::lean::prover::tops]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/prover.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.prover.tops_loop.body
  (coins : Slice primitives.backend.chosen.Block)
  (offset : primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize)
  (tops : alloc.vec.Vec (Array primitives.backend.chosen.Block 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    primitives.backend.chosen.Block 2#usize))) (alloc.vec.Vec (Array
    primitives.backend.chosen.Block 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tops)
  | some index =>
    let b ← Slice.index_usize coins index
    let b1 ← Slice.index_usize coins index
    let b2 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
        b1 offset
    let tops1 ←
      alloc.vec.Vec.push tops (Array.make 2#usize [ b, b2 ] : Array
        primitives.backend.chosen.Block 2#usize)
    ok (cont (iter1, tops1))

/-- [ascon_vrf::lean::prover::tops]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/prover.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.prover.tops_loop
  (iter : core.ops.range.Range Std.Usize)
  (coins : Slice primitives.backend.chosen.Block)
  (offset : primitives.backend.chosen.Block)
  (tops : alloc.vec.Vec (Array primitives.backend.chosen.Block 2#usize)) :
  Result (alloc.vec.Vec (Array primitives.backend.chosen.Block 2#usize))
  := do
  loop
    (fun (iter1, tops1) => lean.prover.tops_loop.body coins offset iter1 tops1)
    (iter, tops)

/-- [ascon_vrf::lean::prover::tops]:
    Source: 'designs/d-symmetric/rust/src/lean/prover.rs' -/
def _root_.ascon_vrf.lean.prover.tops
  (params : lean.params.Params) (coins : Slice primitives.backend.chosen.Block)
  (offset : primitives.backend.chosen.Block) :
  Result (alloc.vec.Vec (Array primitives.backend.chosen.Block 2#usize))
  := do
  let i ← lean.params.Params.tree_count params
  lean.prover.tops_loop { start := 0#usize, «end» := i } coins offset
    (alloc.vec.Vec.new (Array primitives.backend.chosen.Block 2#usize))

/-- [ascon_vrf::lean::prover::prove]:
    Source: 'designs/d-symmetric/rust/src/lean/prover.rs' -/
def _root_.ascon_vrf.lean.prover.prove
  (params : lean.params.Params) (statement : ascon.statement.Statement)
  (witness : ascon.statement.WitnessBits) :
  Result lean.proof.Proof
  := do
  let salt ← lean.salt.Salt.new params statement
  let i ← lean.proof.Proof.encoded_len params
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i
  let s ← lift (Array.to_slice statement.value)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
  let offset ← ascon.statement.WitnessBits.head witness
  let a ← primitives.block.Block.to_bytes offset
  let coin_key ← oracle.coins salt.bytes a
  let a1 ← oracle.aes256 coin_key
  let i1 ← lean.MASKS
  let i2 ← lean.params.Params.MAX_TREES + i1
  let coins ← oracle.keystream a1 0#u128 i2
  let s1 := alloc.vec.Vec.deref coins
  let tops ← lean.prover.tops params s1 offset
  let s2 := alloc.vec.Vec.deref tops
  let (vole, totals) ← lean.vole.Vole.commit params salt s2
  let s3 := alloc.vec.Vec.deref totals
  let bytes2 ← lean.prover.store_corrections bytes1 s3 witness
  let intercepts ← lean.vole.Vole.witness_tags vole params
  let s4 := alloc.vec.Vec.deref totals
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      primitives.backend.chosen.Block) coins
      { start := lean.params.Params.MAX_TREES }
  let masks ← lean.masks.values params s4 s5
  let s6 := alloc.vec.Vec.deref vole.rows
  let (mask_intercepts, garbled) ←
    lean.masks.garble params salt s6 offset masks
  let bytes3 ← lean.proof.store_garbled bytes2 garbled
  let s7 := alloc.vec.Vec.deref bytes3
  let transcript ← lean.transcript.Transcript.first_message salt vole.digest s7
  let s8 := alloc.vec.Vec.deref intercepts
  let lines ←
    lean.line_check.Lines.prove transcript witness s8 masks mask_intercepts
  let transcript1 ← lean.transcript.Transcript.second_message transcript lines
  let constraints ← ascon.constraints.RoundConstraints.new statement
  let s9 := alloc.vec.Vec.deref intercepts
  let polynomial ←
    lean.degree_check.Polynomial.prove transcript1 constraints witness s9 masks
      mask_intercepts
  let p ←
    lean.transcript.Transcript.third_message transcript1 params polynomial
  let (counter, challenge) ← lean.transcript.Puzzle.solve p
  let s10 ← lift (Array.to_slice lines.slopes)
  let bytes4 ← lean.proof.store_elements bytes3 s10
  let s11 ← lift (Array.to_slice polynomial.coefficients)
  let bytes5 ← lean.proof.store_elements bytes4 s11
  let s12 := alloc.vec.Vec.deref tops
  let bytes6 ← lean.vole.Vole.open params salt s12 challenge bytes5
  let i3 ← lean.params.Challenge.bits challenge
  let i4 ← lean.params.Params.challenge_bytes params
  let bytes7 ← primitives.bits.store bytes6 i3 i4
  let i5 ← lift (UScalar.cast .U128 counter)
  let bytes8 ← primitives.bits.store bytes7 i5 4#usize
  ok { params, bytes := bytes8 }

end ascon_vrf
