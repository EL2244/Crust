-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrfHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf_hash

/-- [ascon_vrf::oracle::start]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.start («prefix» : Std.U8) : Result vrf_primitives.keccak.Xof := do
  let x ← vrf_primitives.keccak.Xof.shake256
  let s ← lift (Array.to_slice (Array.make 1#usize [ «prefix» ]))
  vrf_primitives.keccak.Xof.with x s

/-- [ascon_vrf::oracle::key_point]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.key_point
  (seed : Slice Std.U8) : Result (Array Std.U8 40#usize) := do
  let x ← oracle.start 75#u8
  let x1 ← vrf_primitives.keccak.Xof.with x seed
  let s ← vrf_primitives.keccak.Xof.finish x1
  let (a, _) ← vrf_primitives.keccak.Stream.read 40#usize s
  ok a

/-- [ascon_vrf::oracle::first_matrix]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.first_matrix
  (seed : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let x ← oracle.start 77#u8
  let x1 ← vrf_primitives.keccak.Xof.with x seed
  let s ← vrf_primitives.keccak.Xof.finish x1
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s
  ok a

/-- [ascon_vrf::oracle::second_matrix]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.second_matrix
  («prefix» : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let x ← oracle.start 78#u8
  let x1 ← vrf_primitives.keccak.Xof.with x «prefix»
  let s ← vrf_primitives.keccak.Xof.finish x1
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s
  ok a

/-- [ascon_vrf::oracle::input_point]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.input_point
  (key : Array Std.U8 56#usize) (input : Slice Std.U8) :
  Result (Array Std.U8 40#usize)
  := do
  let x ← oracle.start 70#u8
  let s ← lift (Array.to_slice key)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let x2 ← vrf_primitives.keccak.Xof.with x1 input
  let s1 ← vrf_primitives.keccak.Xof.finish x2
  let (a, _) ← vrf_primitives.keccak.Stream.read 40#usize s1
  ok a

/-- [ascon_vrf::oracle::output]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.output
  (key : Array Std.U8 56#usize) (input : Slice Std.U8)
  (value : Array Std.U8 40#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let x ← oracle.start 79#u8
  let s ← lift (Array.to_slice key)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let x2 ← vrf_primitives.keccak.Xof.with x1 input
  let s1 ← lift (Array.to_slice value)
  let hash ← vrf_primitives.keccak.Xof.with x2 s1
  let s2 ← vrf_primitives.keccak.Xof.finish hash
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s2
  ok a

/-- [ascon_vrf::oracle::salt]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.salt
  (header : Slice Std.U8) (key : Array Std.U8 56#usize) (input : Slice Std.U8)
  (value : Array Std.U8 40#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let x ← oracle.start 83#u8
  let x1 ← vrf_primitives.keccak.Xof.with x header
  let s ← lift (Array.to_slice key)
  let x2 ← vrf_primitives.keccak.Xof.with x1 s
  let x3 ← vrf_primitives.keccak.Xof.with x2 input
  let s1 ← lift (Array.to_slice value)
  let hash ← vrf_primitives.keccak.Xof.with x3 s1
  let s2 ← vrf_primitives.keccak.Xof.finish hash
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s2
  ok a

/-- [ascon_vrf::oracle::coins]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.coins
  (salt : Array Std.U8 32#usize) (offset : Array Std.U8 16#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let x ← oracle.start 67#u8
  let s ← lift (Array.to_slice salt)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let s1 ← lift (Array.to_slice offset)
  let x2 ← vrf_primitives.keccak.Xof.with x1 s1
  let s2 ← vrf_primitives.keccak.Xof.finish x2
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s2
  ok a

/-- [ascon_vrf::oracle::first_message]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.first_message
  (salt : Array Std.U8 32#usize) (digest : Array Std.U8 256#usize)
  (sent : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let x ← oracle.start 1#u8
  let s ← lift (Array.to_slice salt)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let s1 ← lift (Array.to_slice digest)
  let x2 ← vrf_primitives.keccak.Xof.with x1 s1
  let x3 ← vrf_primitives.keccak.Xof.with x2 sent
  let s2 ← vrf_primitives.keccak.Xof.finish x3
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s2
  ok a

/-- [ascon_vrf::oracle::second_message]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.second_message
  (previous : Array Std.U8 32#usize) (message : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let x ← oracle.start 2#u8
  let s ← lift (Array.to_slice previous)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let x2 ← vrf_primitives.keccak.Xof.with x1 message
  let s1 ← vrf_primitives.keccak.Xof.finish x2
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s1
  ok a

/-- [ascon_vrf::oracle::third_message]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.third_message
  (previous : Array Std.U8 32#usize) (message : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let x ← oracle.start 3#u8
  let s ← lift (Array.to_slice previous)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let x2 ← vrf_primitives.keccak.Xof.with x1 message
  let s1 ← vrf_primitives.keccak.Xof.finish x2
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s1
  ok a

/-- [ascon_vrf::oracle::challenge]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.challenge
  (previous : Array Std.U8 32#usize) (counter : Array Std.U8 4#usize) :
  Result (Array Std.U8 16#usize)
  := do
  let x ← oracle.start 4#u8
  let s ← lift (Array.to_slice previous)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let s1 ← lift (Array.to_slice counter)
  let x2 ← vrf_primitives.keccak.Xof.with x1 s1
  let s2 ← vrf_primitives.keccak.Xof.finish x2
  let (a, _) ← vrf_primitives.keccak.Stream.read 16#usize s2
  ok a

/-- [ascon_vrf::oracle::digest]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.oracle.digest_loop0.body
  (commitments : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (streams : vrf_primitives.keccak8.Xof8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak8.Xof8) vrf_primitives.keccak8.Xof8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done streams)
  | some stripe =>
    let bytes := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let i ← 64#usize * stripe
    let i1 ← 64#usize * stripe
    let i2 ← i1 + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) commitments { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let bytes1 := to_slice_mut_back s2
    let streams1 ←
      vrf_primitives.keccak8.Xof8.absorb_stripe
        vrf_primitives.keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute
        streams bytes1
    ok (cont (iter1, streams1))

/-- [ascon_vrf::oracle::digest]: loop 0:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.oracle.digest_loop0
  (iter : core.ops.range.Range Std.Usize) (commitments : Slice Std.U8)
  (streams : vrf_primitives.keccak8.Xof8) :
  Result vrf_primitives.keccak8.Xof8
  := do
  loop
    (fun (iter1, streams1) => oracle.digest_loop0.body commitments iter1
      streams1)
    (iter, streams)

/-- [ascon_vrf::oracle::digest]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.oracle.digest_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (streams : vrf_primitives.keccak8.Stream8) (digest : Array Std.U8 256#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak8.Stream8 × (Array Std.U8 256#usize)) (Array Std.U8
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digest)
  | some stripe =>
    let (bytes, streams1) ←
      vrf_primitives.keccak8.Stream8.squeeze_stripe
        vrf_primitives.keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute
        streams
    let i ← 64#usize * stripe
    let i1 ← 64#usize * stripe
    let i2 ← i1 + 64#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) digest
        { start := i, «end» := i2 }
    let s1 ← lift (Array.to_slice bytes)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let digest1 := index_mut_back s2
    ok (cont (iter1, streams1, digest1))

/-- [ascon_vrf::oracle::digest]: loop 1:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.oracle.digest_loop1
  (iter : core.ops.range.Range Std.Usize)
  (streams : vrf_primitives.keccak8.Stream8) (digest : Array Std.U8 256#usize)
  :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, streams1, digest1) => oracle.digest_loop1.body iter1 streams1
      digest1)
    (iter, streams, digest)

/-- [ascon_vrf::oracle::digest]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.digest
  (commitments : Slice Std.U8) : Result (Array Std.U8 256#usize) := do
  let streams ← vrf_primitives.keccak8.Xof8.shake128
  let i := Slice.len commitments
  let i1 ← i / 64#usize
  let streams1 ←
    oracle.digest_loop0 { start := 0#usize, «end» := i1 } commitments streams
  let streams2 ← vrf_primitives.keccak8.Xof8.finish streams1
  let digest := Array.repeat 256#usize 0#u8
  oracle.digest_loop1 { start := 0#usize, «end» := 4#usize } streams2 digest

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::last_round]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop0.body
  (blocks : Slice primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let b ← Slice.index_usize blocks i
    let a ← Array.update words i b
    ok (cont (iter1, a))

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::last_round]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block)
  (words : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, words1) =>
      primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop0.body
      blocks iter1 words1)
    (iter, words)

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::last_round]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop1.body
  (words : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    primitives.backend.chosen.Block)) (Slice primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← Array.index_usize words i
    let s ← Slice.update blocks i i1
    ok (cont (iter1, s))

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::last_round]: loop 1:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop1
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block)
  (words : Array Std.U128 8#usize) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, blocks1) =>
      primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop1.body
      words iter1 blocks1)
    (iter, blocks)

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::last_round]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round
  (blocks : Slice primitives.backend.chosen.Block)
  (key : primitives.backend.chosen.Block) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  let words := Array.repeat 8#usize 0#u128
  let i := Slice.len blocks
  let words1 ←
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop0
      { start := 0#usize, «end» := i } blocks words
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut words1)
  let s1 ← vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.last_round s key
  let i1 := Slice.len blocks
  let words2 := to_slice_mut_back s1
  primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round_loop1
    { start := 0#usize, «end» := i1 } blocks words2

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::round]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop0.body
  (blocks : Slice primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let b ← Slice.index_usize blocks i
    let a ← Array.update words i b
    ok (cont (iter1, a))

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::round]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block)
  (words : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, words1) =>
      primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop0.body
      blocks iter1 words1)
    (iter, words)

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::round]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop1.body
  (words : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    primitives.backend.chosen.Block)) (Slice primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← Array.index_usize words i
    let s ← Slice.update blocks i i1
    ok (cont (iter1, s))

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::round]: loop 1:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop1
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block)
  (words : Array Std.U128 8#usize) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, blocks1) =>
      primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop1.body
      words iter1 blocks1)
    (iter, blocks)

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::round]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round
  (blocks : Slice primitives.backend.chosen.Block)
  (key : primitives.backend.chosen.Block) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  let words := Array.repeat 8#usize 0#u128
  let i := Slice.len blocks
  let words1 ←
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop0
      { start := 0#usize, «end» := i } blocks words
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut words1)
  let s1 ← vrf_primitives.U128.Insts.Vrf_primitivesAesBlock.round s key
  let i1 := Slice.len blocks
  let words2 := to_slice_mut_back s1
  primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round_loop1
    { start := 0#usize, «end» := i1 } blocks words2

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::xor]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.xor
  (self : primitives.backend.chosen.Block)
  (other : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  let i ← lift (self ^^^ other)
  ok i

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::to_bits]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.to_bits
  (self : primitives.backend.chosen.Block) : Result Std.U128 := do
  ok self

/-- [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}::from_bits]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.from_bits
  (bits : Std.U128) : Result primitives.backend.chosen.Block := do
  ok bits

/-- [ascon_vrf::primitives::backend::chosen::{impl core::clone::Clone for ascon_vrf::primitives::backend::chosen::Block}::clone]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.CoreCloneClone.clone
  (self : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  ok self

/-- Trait implementation: [ascon_vrf::primitives::backend::chosen::{impl core::clone::Clone for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.CoreCloneClone : core.clone.Clone
  primitives.backend.chosen.Block := {
  clone := primitives.backend.chosen.Block.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::primitives::backend::chosen::{impl core::marker::Copy for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.CoreMarkerCopy : core.marker.Copy
  primitives.backend.chosen.Block := {
  cloneInst := primitives.backend.chosen.Block.Insts.CoreCloneClone
}

/-- Trait implementation: [ascon_vrf::primitives::backend::chosen::{impl vrf_primitives::aes::Block for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock :
  vrf_primitives.aes.Block primitives.backend.chosen.Block := {
  coremarkerCopyInst := primitives.backend.chosen.Block.Insts.CoreMarkerCopy
  from_bits :=
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.from_bits
  to_bits :=
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.to_bits
  xor := primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.xor
  round := primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.round
  last_round :=
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock.last_round
}

/-- [ascon_vrf::oracle::aes128]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.aes128
  (key : primitives.backend.chosen.Block) :
  Result (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  := do
  vrf_primitives.aes.aes128
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock key

/-- [ascon_vrf::oracle::encrypt128]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.encrypt128
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (block : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  vrf_primitives.aes.Aes.encrypt
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock cipher block

/-- [ascon_vrf::primitives::backend::chosen::{ascon_vrf::primitives::backend::chosen::Block}::new]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf_hash.primitives.backend.chosen.Block.new
  (bits : Std.U128) : Result primitives.backend.chosen.Block := do
  ok bits

/-- [ascon_vrf::primitives::block::{ascon_vrf::primitives::backend::chosen::Block}::ZERO]
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf_hash.primitives.block.Block.ZERO : Result primitives.backend.chosen.Block :=
  primitives.backend.chosen.Block.new 0#u128

/-- [ascon_vrf::oracle::encrypt128_all]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.oracle.encrypt128_all_loop0.body
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    primitives.backend.chosen.Block)) (Slice primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some group =>
    let first ← vrf_primitives.aes.PARALLEL_BLOCKS * group
    let b ← primitives.block.Block.ZERO
    let inputs := Array.repeat 8#usize b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut inputs)
    let i ← first + vrf_primitives.aes.PARALLEL_BLOCKS
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.backend.chosen.Block) blocks { start := first, «end» := i }
    let s2 ←
      core.slice.Slice.copy_from_slice
        primitives.backend.chosen.Block.Insts.CoreMarkerCopy s s1
    let inputs1 := to_slice_mut_back s2
    let outputs ←
      vrf_primitives.aes.Aes.encrypt_parallel
        primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock cipher
        inputs1
    let i1 ← first + vrf_primitives.aes.PARALLEL_BLOCKS
    let (s3, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.backend.chosen.Block) blocks { start := first, «end» := i1 }
    let s4 ← lift (Array.to_slice outputs)
    let s5 ←
      core.slice.Slice.copy_from_slice
        primitives.backend.chosen.Block.Insts.CoreMarkerCopy s3 s4
    let blocks1 := index_mut_back s5
    ok (cont (iter1, blocks1))

/-- [ascon_vrf::oracle::encrypt128_all]: loop 0:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.oracle.encrypt128_all_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (blocks : Slice primitives.backend.chosen.Block) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, blocks1) => oracle.encrypt128_all_loop0.body cipher iter1
      blocks1)
    (iter, blocks)

/-- [ascon_vrf::oracle::encrypt128_all]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.oracle.encrypt128_all_loop1.body
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice primitives.backend.chosen.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    primitives.backend.chosen.Block)) (Slice primitives.backend.chosen.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let b ← Slice.index_usize blocks i
    let b1 ←
      vrf_primitives.aes.Aes.encrypt
        primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock cipher b
    let s ← Slice.update blocks i b1
    ok (cont (iter1, s))

/-- [ascon_vrf::oracle::encrypt128_all]: loop 1:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.oracle.encrypt128_all_loop1
  (iter : core.ops.range.Range Std.Usize)
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (blocks : Slice primitives.backend.chosen.Block) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  loop
    (fun (iter1, blocks1) => oracle.encrypt128_all_loop1.body cipher iter1
      blocks1)
    (iter, blocks)

/-- [ascon_vrf::oracle::encrypt128_all]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.encrypt128_all
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  (blocks : Slice primitives.backend.chosen.Block) :
  Result (Slice primitives.backend.chosen.Block)
  := do
  let i := Slice.len blocks
  let groups ← i / vrf_primitives.aes.PARALLEL_BLOCKS
  let blocks1 ←
    oracle.encrypt128_all_loop0 { start := 0#usize, «end» := groups } cipher
      blocks
  let i1 ← vrf_primitives.aes.PARALLEL_BLOCKS * groups
  let i2 := Slice.len blocks1
  oracle.encrypt128_all_loop1 { start := i1, «end» := i2 } cipher blocks1

/-- [ascon_vrf::primitives::bits::load]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf_hash.primitives.bits.load_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← 8#usize * i
    let i5 ← i3 <<< i4
    let word1 ← lift (word ||| i5)
    ok (cont (iter1, word1))

/-- [ascon_vrf::primitives::bits::load]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_vrf_hash.primitives.bits.load_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (word : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, word1) => primitives.bits.load_loop.body bytes «at» iter1
      word1)
    (iter, word)

/-- [ascon_vrf::primitives::bits::load]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_vrf_hash.primitives.bits.load
  (bytes : Slice Std.U8) («at» : Std.Usize) (len : Std.Usize) :
  Result Std.U128
  := do
  primitives.bits.load_loop { start := 0#usize, «end» := len } bytes «at»
    0#u128

/-- [ascon_vrf::primitives::block::{ascon_vrf::primitives::backend::chosen::Block}::load]:
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
def _root_.ascon_vrf_hash.primitives.block.Block.load
  (bytes : Slice Std.U8) («at» : Std.Usize) (len : Std.Usize) :
  Result primitives.backend.chosen.Block
  := do
  let i ← primitives.bits.load bytes «at» len
  primitives.backend.chosen.Block.new i

/-- [ascon_vrf::oracle::aes256]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.aes256
  (key : Array Std.U8 32#usize) :
  Result (vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  := do
  let s ← lift (Array.to_slice key)
  let b ← primitives.block.Block.load s 0#usize 16#usize
  let s1 ← lift (Array.to_slice key)
  let b1 ← primitives.block.Block.load s1 16#usize 16#usize
  vrf_primitives.aes.aes256
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock b b1

/-- [ascon_vrf::oracle::encrypt256]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.encrypt256
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  (block : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  vrf_primitives.aes.Aes.encrypt
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock cipher block

/-- [ascon_vrf::oracle::encrypt256_counters]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.encrypt256_counters
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  (first : Std.U128) :
  Result (Array primitives.backend.chosen.Block 8#usize)
  := do
  let b ← primitives.backend.chosen.Block.new first
  vrf_primitives.aes.Aes.encrypt_counters
    primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock cipher b

/-- [ascon_vrf::oracle::keystream]:
    Source: 'designs/d-symmetric/rust/src/oracle.rs' -/
def _root_.ascon_vrf_hash.oracle.keystream
  (cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  (first : Std.U128) (len : Std.Usize) :
  Result (alloc.vec.Vec primitives.backend.chosen.Block)
  := do
  let b ← primitives.block.Block.ZERO
  let blocks ←
    alloc.vec.from_elem primitives.backend.chosen.Block.Insts.CoreCloneClone b
      len
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
  let s1 ←
    vrf_primitives.aes.Aes.fill
      primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock cipher first
      s
  ok (deref_mut_back s1)

end ascon_vrf_hash
