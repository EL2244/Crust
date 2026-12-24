-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
import VrfRust.AsconVrf.Funs.LeanParams
import VrfRust.AsconVrf.Funs.LeanProof
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Transcript}::weights]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.transcript.Transcript.weights_loop.body
  (blocks : alloc.vec.Vec primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        primitives.backend.chosen.Block) blocks i
    let weights1 ← alloc.vec.Vec.push weights b
    ok (cont (iter1, weights1))

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Transcript}::weights]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.transcript.Transcript.weights_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec primitives.backend.chosen.Block)
  (weights : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, weights1) => lean.transcript.Transcript.weights_loop.body
      blocks iter1 weights1)
    (iter, weights)

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Transcript}::weights]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Transcript.weights
  (self : lean.transcript.Transcript) (count : Std.Usize) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  let a ← oracle.aes256 self
  let blocks ← oracle.keystream a 0#u128 count
  let weights := alloc.vec.Vec.with_capacity primitives.field.Gf128 count
  lean.transcript.Transcript.weights_loop { start := 0#usize, «end» := count }
    blocks weights

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::passes]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Puzzle.passes
  (self : lean.transcript.Puzzle) (block : primitives.backend.chosen.Block) :
  Result Bool
  := do
  let i ← lean.params.Params.challenge_bits self.params
  let i1 ← i - 64#usize
  let i2 ← 1#u64 <<< i1
  let i3 ← lift (UScalar.cast .U64 ascon.constraints.DEGREE)
  let threshold ← i2 / i3
  let i4 ← primitives.backend.chosen.Block.bits block
  let i5 ← lift (UScalar.cast .U64 i4)
  ok (i5 < threshold)

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::challenge]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Puzzle.challenge
  (self : lean.transcript.Puzzle) (counter : Std.U32) :
  Result (Option lean.params.Challenge)
  := do
  let i ← lift (UScalar.cast .U128 counter)
  let b ← primitives.backend.chosen.Block.new i
  let block ← oracle.encrypt256 self.cipher b
  let b1 ← lean.transcript.Puzzle.passes self block
  if b1
  then
    let a ← lift (core.num.U32.to_le_bytes counter)
    let bytes ← oracle.challenge self.hash a
    let s ← lift (Array.to_slice bytes)
    let i1 ← primitives.bits.load s 0#usize 16#usize
    let i2 ← lean.params.Params.challenge_bits self.params
    let bits ← primitives.bits.truncate i1 i2
    lean.params.Challenge.new self.params bits
  else ok none

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve_in]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.transcript.Puzzle.solve_in_loop0.body
  (p : lean.params.Params) (a : Array Std.U8 32#usize)
  (a1 : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  (blocks : Array primitives.backend.chosen.Block 8#usize)
  (iter : core.ops.range.Range Std.Usize) (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let b ← Array.index_usize blocks i
    let b1 ←
      lean.transcript.Puzzle.passes { params := p, hash := a, cipher := a1 } b
    ok (cont (iter1, any || b1))

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve_in]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.transcript.Puzzle.solve_in_loop0
  (iter : core.ops.range.Range Std.Usize) (p : lean.params.Params)
  (a : Array Std.U8 32#usize)
  (a1 : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  (blocks : Array primitives.backend.chosen.Block 8#usize) (any : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, any1) => lean.transcript.Puzzle.solve_in_loop0.body p a a1
      blocks iter1 any1)
    (iter, any)

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve_in]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.transcript.Puzzle.solve_in_loop1.body
  (p : lean.params.Params) (a : Array Std.U8 32#usize)
  (a1 : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  (first : Std.U32) (any : Bool)
  (found : Option (Std.U32 × lean.params.Challenge)) (i : Std.U32) :
  Result (ControlFlow (Bool × (Option (Std.U32 × lean.params.Challenge)) ×
    Std.U32) (Option (Std.U32 × lean.params.Challenge)))
  := do
  if any
  then
    let b := core.option.Option.is_none found
    if b
    then
      let i1 ← lift (UScalar.cast .U32 vrf_primitives.aes.PARALLEL_BLOCKS)
      if i < i1
      then
        let i2 ← first + i
        let o ←
          lean.transcript.Puzzle.challenge
            { params := p, hash := a, cipher := a1 } i2
        let found1 ←
          match o with
          | none => ok found
          | some challenge => do
                              let i3 ← first + i
                              ok (some (i3, challenge))
        let i3 ← i + 1#u32
        ok (cont (true, found1, i3))
      else ok (done found)
    else ok (done found)
  else ok (done found)

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve_in]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.transcript.Puzzle.solve_in_loop1
  (p : lean.params.Params) (a : Array Std.U8 32#usize)
  (a1 : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  (first : Std.U32) (any : Bool)
  (found : Option (Std.U32 × lean.params.Challenge)) (i : Std.U32) :
  Result (Option (Std.U32 × lean.params.Challenge))
  := do
  loop
    (fun (any1, found1, i1) => lean.transcript.Puzzle.solve_in_loop1.body p a
      a1 first any1 found1 i1)
    (any, found, i)

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve_in]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Puzzle.solve_in
  (self : lean.transcript.Puzzle) (first : Std.U32) :
  Result (Option (Std.U32 × lean.params.Challenge))
  := do
  let i ← lift (UScalar.cast .U128 first)
  let blocks ← oracle.encrypt256_counters self.cipher i
  let any ←
    lean.transcript.Puzzle.solve_in_loop0
      { start := 0#usize, «end» := vrf_primitives.aes.PARALLEL_BLOCKS }
      self.params self.hash self.cipher blocks false
  lean.transcript.Puzzle.solve_in_loop1 self.params self.hash self.cipher first
    any none 0#u32

/-- [ascon_vrf::lean::transcript::GROUPS]
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.transcript.GROUPS : Result Std.U32 := 1#u32 <<< 29#i32

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.transcript.Puzzle.solve_loop.body
  (self : lean.transcript.Puzzle)
  (found : Option (Std.U32 × lean.params.Challenge)) (group : Std.U32) :
  Result (ControlFlow ((Option (Std.U32 × lean.params.Challenge)) × Std.U32)
    (Option (Std.U32 × lean.params.Challenge)))
  := do
  let b := core.option.Option.is_none found
  if b
  then
    let i ← lean.transcript.GROUPS
    if group < i
    then
      let i1 ← lift (UScalar.cast .U32 vrf_primitives.aes.PARALLEL_BLOCKS)
      let i2 ← group * i1
      let found1 ← lean.transcript.Puzzle.solve_in self i2
      let group1 ← group + 1#u32
      ok (cont (found1, group1))
    else ok (done found)
  else ok (done found)

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.transcript.Puzzle.solve_loop
  (self : lean.transcript.Puzzle)
  (found : Option (Std.U32 × lean.params.Challenge)) (group : Std.U32) :
  Result (Option (Std.U32 × lean.params.Challenge))
  := do
  loop
    (fun (found1, group1) => lean.transcript.Puzzle.solve_loop.body self found1
      group1)
    (found, group)

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Puzzle}::solve]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Puzzle.solve
  (self : lean.transcript.Puzzle) :
  Result (Std.U32 × lean.params.Challenge)
  := do
  let found ← lean.transcript.Puzzle.solve_loop self none 0#u32
  core.option.Option.expect found (Rust.toStr
    "all counters fail with probability below 2^-1300")

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Transcript}::third_message]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Transcript.third_message
  (self : lean.transcript.Transcript) (params : lean.params.Params)
  (polynomial : lean.degree_check.Polynomial) :
  Result lean.transcript.Puzzle
  := do
  let s ← lift (Array.to_slice polynomial.coefficients)
  let message ← lean.proof.store_elements (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ polynomial.constant ]))
  let message1 ← lean.proof.store_elements message s1
  let s2 := alloc.vec.Vec.deref message1
  let hash ← oracle.third_message self s2
  let a ← oracle.aes256 hash
  ok { params, hash, cipher := a }

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Transcript}::second_message]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Transcript.second_message
  (self : lean.transcript.Transcript) (lines : lean.line_check.Lines) :
  Result lean.transcript.Transcript
  := do
  let s ← lift (Array.to_slice lines.slopes)
  let message ← lean.proof.store_elements (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice lines.intercepts)
  let message1 ← lean.proof.store_elements message s1
  let s2 := alloc.vec.Vec.deref message1
  let a ← oracle.second_message self s2
  ok a

/-- [ascon_vrf::lean::transcript::{ascon_vrf::lean::transcript::Transcript}::first_message]:
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
def _root_.ascon_vrf.lean.transcript.Transcript.first_message
  (salt : lean.salt.Salt) (digest : Array Std.U8 256#usize)
  (sent : Slice Std.U8) :
  Result lean.transcript.Transcript
  := do
  let a ← oracle.first_message salt.bytes digest sent
  ok a

end ascon_vrf
