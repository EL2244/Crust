-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRingHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_hash

/-- [ascon_ring_vrf::backend::BATCH]
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.backend.BATCH : Std.Usize := 8#usize

/-- [ascon_ring_vrf::backend::portable::aes128_ctr]: loop body 0:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.backend.portable.aes128_ctr_loop.body
  {N : Std.Usize} (keys1 : Array Std.U128 8#usize)
  (nonces : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U128 N) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U128 N) 8#usize)) (Array (Array Std.U128 N) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize keys1 i
    let a ← vrf_primitives.aes.aes128 vrf_primitives.U128.Insts.Vrf_primitivesAesBlock i1
    let i2 ← Array.index_usize nonces i
    let (a1, index_mut_back) ← Array.index_mut_usize out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let s1 ←
      vrf_primitives.aes.Aes.fill vrf_primitives.U128.Insts.Vrf_primitivesAesBlock a i2 s
    let a2 := to_slice_mut_back s1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [ascon_ring_vrf::backend::portable::aes128_ctr]: loop 0:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.backend.portable.aes128_ctr_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (keys1 : Array Std.U128 8#usize) (nonces : Array Std.U128 8#usize)
  (out : Array (Array Std.U128 N) 8#usize) :
  Result (Array (Array Std.U128 N) 8#usize)
  := do
  loop
    (fun (iter1, out1) => backend.portable.aes128_ctr_loop.body keys1 nonces
      iter1 out1)
    (iter, out)

/-- [ascon_ring_vrf::backend::portable::aes128_ctr]:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
def _root_.ascon_ring_hash.backend.portable.aes128_ctr
  (N : Std.Usize) (keys1 : Array Std.U128 8#usize)
  (nonces : Array Std.U128 8#usize) :
  Result (Array (Array Std.U128 N) 8#usize)
  := do
  let a := Array.repeat N 0#u128
  let out := Array.repeat 8#usize a
  backend.portable.aes128_ctr_loop { start := 0#usize, «end» := backend.BATCH }
    keys1 nonces out

/-- [ascon_ring_vrf::backend::aes128_ctr]:
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
def _root_.ascon_ring_hash.backend.aes128_ctr
  (N : Std.Usize) (keys1 : Array Std.U128 8#usize)
  (nonces : Array Std.U128 8#usize) :
  Result (Array (Array Std.U128 N) 8#usize)
  := do
  backend.portable.aes128_ctr N keys1 nonces

/-- [ascon_ring_vrf::backend::portable::aes256_ctr]:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
def _root_.ascon_ring_hash.backend.portable.aes256_ctr
  (key : Array Std.U128 2#usize) (nonce : Std.U128) (out : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  let i ← Array.index_usize key 0#usize
  let i1 ← Array.index_usize key 1#usize
  let a ← vrf_primitives.aes.aes256 vrf_primitives.U128.Insts.Vrf_primitivesAesBlock i i1
  vrf_primitives.aes.Aes.fill vrf_primitives.U128.Insts.Vrf_primitivesAesBlock a nonce out

/-- [ascon_ring_vrf::backend::aes256_ctr]:
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
def _root_.ascon_ring_hash.backend.aes256_ctr
  (key : Array Std.U128 2#usize) (nonce : Std.U128) (out : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  backend.portable.aes256_ctr key nonce out

/-- [ascon_ring_vrf::backend::portable::keccak_batch]:
    Source: 'designs/d-ring/rust/src/backend/portable.rs' -/
def _root_.ascon_ring_hash.backend.portable.keccak_batch
  (states : vrf_primitives.keccak8.States) :
  Result vrf_primitives.keccak8.States
  := do
  vrf_primitives.keccak8.permute states

/-- [ascon_ring_vrf::backend::{impl vrf_primitives::keccak8::Permute for ascon_ring_vrf::backend::Keccak}::permute]:
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
def _root_.ascon_ring_hash.backend.Keccak.Insts.Vrf_primitivesKeccak8Permute.permute
  (states : vrf_primitives.keccak8.States) :
  Result vrf_primitives.keccak8.States
  := do
  backend.portable.keccak_batch states

/-- Trait implementation: [ascon_ring_vrf::backend::{impl vrf_primitives::keccak8::Permute for ascon_ring_vrf::backend::Keccak}]
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
@[reducible]
def _root_.ascon_ring_hash.backend.Keccak.Insts.Vrf_primitivesKeccak8Permute :
  vrf_primitives.keccak8.Permute backend.Keccak := {
  permute := backend.Keccak.Insts.Vrf_primitivesKeccak8Permute.permute
}

/-- [ascon_ring_vrf::circuit::CONSTRAINTS]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.circuit.CONSTRAINTS : Std.Usize := 2544#usize

/-- [ascon_ring_vrf::oracle::STATEMENT]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.STATEMENT : Std.U8 := 0#u8

/-- [ascon_ring_vrf::oracle::FIRST_MESSAGE]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.FIRST_MESSAGE : Std.U8 := 1#u8

/-- [ascon_ring_vrf::oracle::SECOND_MESSAGE]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.SECOND_MESSAGE : Std.U8 := 2#u8

/-- [ascon_ring_vrf::oracle::THIRD_MESSAGE]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.THIRD_MESSAGE : Std.U8 := 3#u8

/-- [ascon_ring_vrf::oracle::GRINDING]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.GRINDING : Std.U8 := 4#u8

/-- [ascon_ring_vrf::oracle::KEY]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.KEY : Std.U8 := 5#u8

/-- [ascon_ring_vrf::oracle::INPUT]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.INPUT : Std.U8 := 6#u8

/-- [ascon_ring_vrf::oracle::OUTPUT]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.OUTPUT : Std.U8 := 7#u8

/-- [ascon_ring_vrf::oracle::RING]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.RING : Std.U8 := 8#u8

/-- [ascon_ring_vrf::oracle::NODE]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.NODE : Std.U8 := 9#u8

/-- [ascon_ring_vrf::oracle::COMMITMENTS]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.COMMITMENTS : Std.U8 := 10#u8

/-- [ascon_ring_vrf::oracle::LABEL]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.LABEL : Std.U8 := 11#u8

/-- [ascon_ring_vrf::oracle::LINE_MATRIX]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.LINE_MATRIX : Std.U8 := 12#u8

/-- [ascon_ring_vrf::oracle::CONSTRAINT_WEIGHTS]
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.oracle.CONSTRAINT_WEIGHTS : Std.U8 := 13#u8

/-- [ascon_ring_vrf::oracle::finish]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.finish_loop.body
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (output : vrf_primitives.keccak.Stream) (words : Array Std.U64 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Stream × (Array Std.U64 N)) (Array Std.U64 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let (a, output1) ← vrf_primitives.keccak.Stream.read 8#usize output
    let i1 ← lift (core.num.U64.from_le_bytes a)
    let a1 ← Array.update words i i1
    ok (cont (iter1, output1, a1))

/-- [ascon_ring_vrf::oracle::finish]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.finish_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (output : vrf_primitives.keccak.Stream) (words : Array Std.U64 N) :
  Result (Array Std.U64 N)
  := do
  loop
    (fun (iter1, output1, words1) => oracle.finish_loop.body iter1 output1
      words1)
    (iter, output, words)

/-- [ascon_ring_vrf::oracle::finish]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.finish
  (N : Std.Usize) (hash : vrf_primitives.keccak.Xof) :
  Result (Array Std.U64 N)
  := do
  let output ← vrf_primitives.keccak.Xof.finish hash
  let words := Array.repeat N 0#u64
  oracle.finish_loop { start := 0#usize, «end» := N } output words

/-- [ascon_ring_vrf::oracle::start]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.start (domain : Std.U8) : Result vrf_primitives.keccak.Xof := do
  let x ← vrf_primitives.keccak.Xof.shake128
  let s ← lift (Array.to_slice (Array.make 1#usize [ domain ]))
  vrf_primitives.keccak.Xof.with x s

/-- [ascon_ring_vrf::oracle::key_point]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.key_point : Result (Array Std.U64 5#usize) := do
  let x ← oracle.start oracle.KEY
  oracle.finish 5#usize x

/-- [ascon_ring_vrf::oracle::input_point]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.input_point
  (input : Slice Std.U8) : Result (Array Std.U64 5#usize) := do
  let x ← oracle.start oracle.INPUT
  let x1 ← vrf_primitives.keccak.Xof.with x input
  oracle.finish 5#usize x1

/-- [ascon_ring_vrf::oracle::absorb_words]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.absorb_words_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (hash : vrf_primitives.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Xof) vrf_primitives.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hash)
  | some i =>
    let i1 ← Slice.index_usize words i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let hash1 ← vrf_primitives.keccak.Xof.absorb hash s
    ok (cont (iter1, hash1))

/-- [ascon_ring_vrf::oracle::absorb_words]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.absorb_words_loop
  (iter : core.ops.range.Range Std.Usize) (hash : vrf_primitives.keccak.Xof)
  (words : Slice Std.U64) :
  Result vrf_primitives.keccak.Xof
  := do
  loop
    (fun (iter1, hash1) => oracle.absorb_words_loop.body words iter1 hash1)
    (iter, hash)

/-- [ascon_ring_vrf::oracle::absorb_words]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.absorb_words
  (hash : vrf_primitives.keccak.Xof) (words : Slice Std.U64) :
  Result vrf_primitives.keccak.Xof
  := do
  let i := Slice.len words
  oracle.absorb_words_loop { start := 0#usize, «end» := i } hash words

/-- [ascon_ring_vrf::oracle::output]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.output
  (input : Slice Std.U8) (value : Array Std.U64 5#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let hash ← oracle.start oracle.OUTPUT
  let s ← lift (Array.to_slice value)
  let hash1 ← oracle.absorb_words hash s
  let x ← vrf_primitives.keccak.Xof.with hash1 input
  let s1 ← vrf_primitives.keccak.Xof.finish x
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s1
  ok a

/-- [ascon_ring_vrf::oracle::ring]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.ring_loop0_loop0.body
  (keys1 : Slice keys.PublicKey) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some j =>
    let pk ← Slice.index_usize keys1 i
    let i1 ← Array.index_usize pk j
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::oracle::ring]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.ring_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.PublicKey)
  (bytes : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => oracle.ring_loop0_loop0.body keys1 i iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::oracle::ring]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.ring_loop0.body
  (keys1 : Slice keys.PublicKey) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let bytes1 ←
      oracle.ring_loop0_loop0 { start := 0#usize, «end» := 5#usize } keys1
        bytes i
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::oracle::ring]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.ring_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.PublicKey)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => oracle.ring_loop0.body keys1 iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::oracle::ring]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.ring
  (keys1 : Slice keys.PublicKey) : Result (Array Std.U64 4#usize) := do
  let i := Slice.len keys1
  let bytes ←
    oracle.ring_loop0 { start := 0#usize, «end» := i } keys1 (alloc.vec.Vec.new
      Std.U8)
  let x ← oracle.start oracle.RING
  let s := alloc.vec.Vec.deref bytes
  let x1 ← vrf_primitives.keccak.Xof.with x s
  oracle.finish 4#usize x1

/-- [ascon_ring_vrf::params::MAX_OPENED_SEEDS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.params.MAX_OPENED_SEEDS : Std.Usize := 106#usize

/-- [ascon_ring_vrf::params::GRINDING_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.GRINDING_BITS : Std.U32 := 9#u32

/-- [ascon_ring_vrf::params::INDEX_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.INDEX_BITS : Std.Usize := 11#usize

/-- [ascon_ring_vrf::params::GROUPS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.GROUPS : Std.Usize := 11#usize

/-- [ascon_ring_vrf::params::CHALLENGE_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.params.CHALLENGE_BITS : Result Std.Usize :=
  params.GROUPS * params.INDEX_BITS

/-- [ascon_ring_vrf::params::DEGREE]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.DEGREE : Std.Usize := 9#usize

/-- [ascon_ring_vrf::params::RING_SIZE]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.RING_SIZE : Std.Usize := 1024#usize

/-- [ascon_ring_vrf::oracle::start_statement]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.start_statement_loop.body
  (parameters : Array Std.U32 8#usize) (iter : core.ops.range.Range Std.Usize)
  (hash : vrf_primitives.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Xof) vrf_primitives.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hash)
  | some i =>
    let i1 ← Array.index_usize parameters i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let hash1 ← vrf_primitives.keccak.Xof.absorb hash s
    ok (cont (iter1, hash1))

/-- [ascon_ring_vrf::oracle::start_statement]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.start_statement_loop
  (iter : core.ops.range.Range Std.Usize) (parameters : Array Std.U32 8#usize)
  (hash : vrf_primitives.keccak.Xof) :
  Result vrf_primitives.keccak.Xof
  := do
  loop
    (fun (iter1, hash1) => oracle.start_statement_loop.body parameters iter1
      hash1)
    (iter, hash)

/-- [ascon_ring_vrf::oracle::start_statement]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.start_statement
  (suite : params.Suite) : Result vrf_primitives.keccak.Xof := do
  let i ← lift (UScalar.cast .U32 params.RING_SIZE)
  let suite1 := read_discriminant suite
  let i1 ← lift (IScalar.hcast .U32 suite1)
  let i2 ← lift (UScalar.cast .U32 params.DEGREE)
  let i3 ← lift (UScalar.cast .U32 params.GROUPS)
  let i4 ← params.CHALLENGE_BITS
  let i5 ← lift (UScalar.cast .U32 i4)
  let i6 ← lift (UScalar.cast .U32 params.MAX_OPENED_SEEDS)
  let hash ← oracle.start oracle.STATEMENT
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        i, 0#u32, i1, i2, i3, i5, params.GRINDING_BITS, i6
        ]))
  let i7 := Slice.len s
  oracle.start_statement_loop { start := 0#usize, «end» := i7 }
    (Array.make 8#usize [ i, 0#u32, i1, i2, i3, i5, params.GRINDING_BITS, i6 ])
    hash

/-- [ascon_ring_vrf::oracle::statement]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.statement
  (statement : proof.Statement) (value : Array Std.U64 5#usize)
  (salt : Std.U128) :
  Result (Array Std.U64 4#usize)
  := do
  let hash ← oracle.start_statement statement.suite
  let s ← lift (Array.to_slice statement.ring.hash)
  let hash1 ← oracle.absorb_words hash s
  let s1 ← lift (Array.to_slice value)
  let hash2 ← oracle.absorb_words hash1 s1
  let a ← lift (core.num.U128.to_le_bytes salt)
  let s2 ← lift (Array.to_slice a)
  let hash3 ← vrf_primitives.keccak.Xof.absorb hash2 s2
  let i := Slice.len statement.input
  let i1 ← lift (UScalar.cast .U64 i)
  let a1 ← lift (core.num.U64.to_le_bytes i1)
  let s3 ← lift (Array.to_slice a1)
  let hash4 ← vrf_primitives.keccak.Xof.absorb hash3 s3
  let x ← vrf_primitives.keccak.Xof.with hash4 statement.input
  let x1 ← vrf_primitives.keccak.Xof.with x statement.message
  oracle.finish 4#usize x1

/-- [ascon_ring_vrf::oracle::squeeze_blocks]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.squeeze_blocks_loop.body
  (low : Array Std.U64 8#usize) (high : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (blocks : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← Array.index_usize low i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Array.index_usize high i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i4 <<< 64#i32
    let i6 ← lift (i2 ||| i5)
    let a ← Array.update blocks i i6
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::oracle::squeeze_blocks]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.squeeze_blocks_loop
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U64 8#usize)
  (high : Array Std.U64 8#usize) (blocks : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, blocks1) => oracle.squeeze_blocks_loop.body low high iter1
      blocks1)
    (iter, blocks)

/-- [ascon_ring_vrf::oracle::squeeze_blocks]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.squeeze_blocks
  (output : vrf_primitives.keccak8.Stream8) :
  Result ((Array Std.U128 8#usize) × vrf_primitives.keccak8.Stream8)
  := do
  let (low, output1) ←
    vrf_primitives.keccak8.Stream8.squeeze
      backend.Keccak.Insts.Vrf_primitivesKeccak8Permute output
  let (high, output2) ←
    vrf_primitives.keccak8.Stream8.squeeze
      backend.Keccak.Insts.Vrf_primitivesKeccak8Permute output1
  let blocks := Array.repeat 8#usize 0#u128
  let blocks1 ←
    oracle.squeeze_blocks_loop { start := 0#usize, «end» := backend.BATCH } low
      high blocks
  ok (blocks1, output2)

/-- [ascon_ring_vrf::oracle::start_batch]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.start_batch_loop0.body
  (domain : Std.U8) (indices : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some i =>
    let i1 ← Array.index_usize indices i
    let i2 ← i1 <<< 8#i32
    let i3 ← lift (UScalar.cast .U64 domain)
    let i4 ← lift (i2 ||| i3)
    let a ← Array.update first i i4
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::oracle::start_batch]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.start_batch_loop0
  (iter : core.ops.range.Range Std.Usize) (domain : Std.U8)
  (indices : Array Std.U64 8#usize) (first : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, first1) => oracle.start_batch_loop0.body domain indices iter1
      first1)
    (iter, first)

/-- [ascon_ring_vrf::oracle::start_batch]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.start_batch_loop1.body
  (digest : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (batch : vrf_primitives.keccak8.Xof8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak8.Xof8) vrf_primitives.keccak8.Xof8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done batch)
  | some i =>
    let i1 ← Array.index_usize digest i
    let a := Array.repeat 8#usize i1
    let batch1 ←
      vrf_primitives.keccak8.Xof8.absorb
        backend.Keccak.Insts.Vrf_primitivesKeccak8Permute batch a
    ok (cont (iter1, batch1))

/-- [ascon_ring_vrf::oracle::start_batch]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.start_batch_loop1
  (iter : core.ops.range.Range Std.Usize) (digest : Array Std.U64 4#usize)
  (batch : vrf_primitives.keccak8.Xof8) :
  Result vrf_primitives.keccak8.Xof8
  := do
  loop
    (fun (iter1, batch1) => oracle.start_batch_loop1.body digest iter1 batch1)
    (iter, batch)

/-- [ascon_ring_vrf::oracle::start_batch]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.start_batch
  (domain : Std.U8) (indices : Array Std.U64 8#usize)
  (digest : Array Std.U64 4#usize) :
  Result vrf_primitives.keccak8.Xof8
  := do
  let first := Array.repeat 8#usize 0#u64
  let first1 ←
    oracle.start_batch_loop0 { start := 0#usize, «end» := backend.BATCH }
      domain indices first
  let batch ← vrf_primitives.keccak8.Xof8.shake128
  let batch1 ←
    vrf_primitives.keccak8.Xof8.absorb
      backend.Keccak.Insts.Vrf_primitivesKeccak8Permute batch first1
  oracle.start_batch_loop1 { start := 0#usize, «end» := 4#usize } digest batch1

/-- [ascon_ring_vrf::oracle::hash_seeds]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.hash_seeds_loop0.body
  (seeds : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Array Std.U64 8#usize) (high : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) ((Array Std.U64 8#usize) × (Array
    Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Array.index_usize seeds i
    let i2 ← lift (UScalar.cast .U64 i1)
    let a ← Array.update low i i2
    let i3 ← Array.index_usize seeds i
    let i4 ← i3 >>> 64#i32
    let i5 ← lift (UScalar.cast .U64 i4)
    let a1 ← Array.update high i i5
    ok (cont (iter1, a, a1))

/-- [ascon_ring_vrf::oracle::hash_seeds]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.hash_seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (seeds : Array Std.U128 8#usize)
  (low : Array Std.U64 8#usize) (high : Array Std.U64 8#usize) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, low1, high1) => oracle.hash_seeds_loop0.body seeds iter1 low1
      high1)
    (iter, low, high)

/-- [ascon_ring_vrf::oracle::hash_seeds]: loop body 2:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.hash_seeds_loop1_loop0.body
  {N : Std.Usize} (block : Std.Usize) (blocks : Array Std.U128 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (expansions : Array (Array Std.U128 N) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.U128 N) 8#usize)) (Array (Array Std.U128 N) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expansions)
  | some i =>
    let i1 ← Array.index_usize blocks i
    let (a, index_mut_back) ← Array.index_mut_usize expansions i
    let a1 ← Array.update a block i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [ascon_ring_vrf::oracle::hash_seeds]: loop 2:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.hash_seeds_loop1_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (expansions : Array (Array Std.U128 N) 8#usize) (block : Std.Usize)
  (blocks : Array Std.U128 8#usize) :
  Result (Array (Array Std.U128 N) 8#usize)
  := do
  loop
    (fun (iter1, expansions1) => oracle.hash_seeds_loop1_loop0.body block
      blocks iter1 expansions1)
    (iter, expansions)

/-- [ascon_ring_vrf::oracle::hash_seeds]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.hash_seeds_loop1.body
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (output : vrf_primitives.keccak8.Stream8)
  (expansions : Array (Array Std.U128 N) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak8.Stream8 × (Array (Array Std.U128 N) 8#usize)) (Array
    (Array Std.U128 N) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expansions)
  | some block =>
    let (blocks, output1) ← oracle.squeeze_blocks output
    let expansions1 ←
      oracle.hash_seeds_loop1_loop0
        { start := 0#usize, «end» := backend.BATCH } expansions block blocks
    ok (cont (iter1, output1, expansions1))

/-- [ascon_ring_vrf::oracle::hash_seeds]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.hash_seeds_loop1
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (output : vrf_primitives.keccak8.Stream8)
  (expansions : Array (Array Std.U128 N) 8#usize) :
  Result (Array (Array Std.U128 N) 8#usize)
  := do
  loop
    (fun (iter1, output1, expansions1) => oracle.hash_seeds_loop1.body iter1
      output1 expansions1)
    (iter, output, expansions)

/-- [ascon_ring_vrf::oracle::hash_seeds]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.hash_seeds
  (N : Std.Usize) (h0 : Array Std.U64 4#usize)
  (positions : Array Std.U64 8#usize) (seeds : Array Std.U128 8#usize) :
  Result (Array (Array Std.U128 N) 8#usize)
  := do
  let low := Array.repeat 8#usize 0#u64
  let high := Array.repeat 8#usize 0#u64
  let (low1, high1) ←
    oracle.hash_seeds_loop0 { start := 0#usize, «end» := backend.BATCH } seeds
      low high
  let batch ← oracle.start_batch oracle.NODE positions h0
  let batch1 ←
    vrf_primitives.keccak8.Xof8.absorb
      backend.Keccak.Insts.Vrf_primitivesKeccak8Permute batch low1
  let batch2 ←
    vrf_primitives.keccak8.Xof8.absorb
      backend.Keccak.Insts.Vrf_primitivesKeccak8Permute batch1 high1
  let output ← vrf_primitives.keccak8.Xof8.finish batch2
  let a := Array.repeat N 0#u128
  let expansions := Array.repeat 8#usize a
  oracle.hash_seeds_loop1 { start := 0#usize, «end» := N } output expansions

/-- [ascon_ring_vrf::oracle::expand_seeds]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.expand_seeds_loop.body
  (h0 : Array Std.U64 4#usize) (positions : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (nonces : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonces)
  | some i =>
    let i1 ← Array.index_usize h0 0#usize
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Array.index_usize h0 1#usize
    let i4 ← Array.index_usize positions i
    let i5 ← lift (i3 ^^^ i4)
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i6 <<< 64#i32
    let i8 ← lift (i2 ||| i7)
    let a ← Array.update nonces i i8
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::oracle::expand_seeds]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.expand_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (h0 : Array Std.U64 4#usize)
  (positions : Array Std.U64 8#usize) (nonces : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, nonces1) => oracle.expand_seeds_loop.body h0 positions iter1
      nonces1)
    (iter, nonces)

/-- [ascon_ring_vrf::oracle::expand_seeds]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.expand_seeds
  (N : Std.Usize) (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (positions : Array Std.U64 8#usize) (seeds : Array Std.U128 8#usize) :
  Result (Array (Array Std.U128 N) 8#usize)
  := do
  match suite with
  | params.Suite.Aes =>
    let nonces := Array.repeat 8#usize 0#u128
    let nonces1 ←
      oracle.expand_seeds_loop { start := 0#usize, «end» := backend.BATCH } h0
        positions nonces
    backend.aes128_ctr N seeds nonces1
  | params.Suite.Shake => oracle.hash_seeds N h0 positions seeds

/-- [ascon_ring_vrf::oracle::nodes]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.nodes
  (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (positions : Array Std.U64 8#usize) (seeds : Array Std.U128 8#usize) :
  Result (Array (Array Std.U128 2#usize) 8#usize)
  := do
  oracle.expand_seeds 2#usize suite h0 positions seeds

/-- [ascon_ring_vrf::voleith::tree::{impl core::clone::Clone for ascon_ring_vrf::voleith::tree::Leaf}::clone]:
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
def _root_.ascon_ring_hash.voleith.tree.Leaf.Insts.CoreCloneClone.clone
  (self : voleith.tree.Leaf) : Result voleith.tree.Leaf := do
  ok self

/-- Trait implementation: [ascon_ring_vrf::voleith::tree::{impl core::clone::Clone for ascon_ring_vrf::voleith::tree::Leaf}]
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
@[reducible]
def _root_.ascon_ring_hash.voleith.tree.Leaf.Insts.CoreCloneClone : core.clone.Clone voleith.tree.Leaf
  := {
  clone := voleith.tree.Leaf.Insts.CoreCloneClone.clone
}

/-- [ascon_ring_vrf::oracle::words]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.words_loop.body
  {N : Std.Usize} (blocks : Slice Std.U128) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 N))
    (Array Std.U64 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← first + i
    let i2 ← Slice.index_usize blocks i1
    let i3 ← 2#usize * i
    let i4 ← lift (UScalar.cast .U64 i2)
    let words1 ← Array.update words i3 i4
    let i5 ← first + i
    let i6 ← Slice.index_usize blocks i5
    let i7 ← i6 >>> 64#i32
    let i8 ← 2#usize * i
    let i9 ← i8 + 1#usize
    let i10 ← lift (UScalar.cast .U64 i7)
    let a ← Array.update words1 i9 i10
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::oracle::words]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.words_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U128) (first : Std.Usize) (words : Array Std.U64 N) :
  Result (Array Std.U64 N)
  := do
  loop
    (fun (iter1, words1) => oracle.words_loop.body blocks first iter1 words1)
    (iter, words)

/-- [ascon_ring_vrf::oracle::words]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.words
  (N : Std.Usize) (blocks : Slice Std.U128) (first : Std.Usize) :
  Result (Array Std.U64 N)
  := do
  let words := Array.repeat N 0#u64
  let i ← N / 2#usize
  oracle.words_loop { start := 0#usize, «end» := i } blocks first words

/-- [ascon_ring_vrf::oracle::leaves]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.leaves_loop.body
  (blocks : Array (Array Std.U128 13#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array voleith.tree.Leaf 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    voleith.tree.Leaf 8#usize)) (Array voleith.tree.Leaf 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some i =>
    let a ← Array.index_usize blocks i
    let s ← lift (Array.to_slice a)
    let a1 ← oracle.words 4#usize s 0#usize
    let a2 ← Array.index_usize blocks i
    let s1 ← lift (Array.to_slice a2)
    let a3 ← oracle.words 22#usize s1 2#usize
    let a4 ←
      Array.update leaves i ({ commitment := a1, tape := a3 } :
        voleith.tree.Leaf)
    ok (cont (iter1, a4))

/-- [ascon_ring_vrf::oracle::leaves]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.leaves_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Array (Array Std.U128 13#usize) 8#usize)
  (leaves : Array voleith.tree.Leaf 8#usize) :
  Result (Array voleith.tree.Leaf 8#usize)
  := do
  loop
    (fun (iter1, leaves1) => oracle.leaves_loop.body blocks iter1 leaves1)
    (iter, leaves)

/-- [ascon_ring_vrf::oracle::leaves]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.leaves
  (suite : params.Suite) (h0 : Array Std.U64 4#usize)
  (positions : Array Std.U64 8#usize) (seeds : Array Std.U128 8#usize) :
  Result (Array voleith.tree.Leaf 8#usize)
  := do
  let blocks ← oracle.expand_seeds 13#usize suite h0 positions seeds
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 22#usize 0#u64
  let leaves := Array.repeat 8#usize { commitment := a, tape := a1 }
  oracle.leaves_loop { start := 0#usize, «end» := backend.BATCH } blocks leaves

/-- [ascon_ring_vrf::params::PRODUCTS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.PRODUCTS : Std.Usize := 312#usize

/-- [ascon_ring_vrf::params::POLYNOMIAL_MASKS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.params.POLYNOMIAL_MASKS : Result Std.Usize := params.DEGREE - 1#usize

/-- [ascon_ring_vrf::params::LINE_CHECKS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.LINE_CHECKS : Std.Usize := 4#usize

/-- [ascon_ring_vrf::params::MASKS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.params.MASKS : Result Std.Usize := do
  let i ← params.POLYNOMIAL_MASKS
  i + params.LINE_CHECKS

/-- [ascon_ring_vrf::params::WITNESS_WORDS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.WITNESS_WORDS : Std.Usize := 19#usize

/-- [ascon_ring_vrf::oracle::consecutive]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.consecutive_loop.body
  (first : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (indices : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done indices)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← first + i1
    let a ← Array.update indices i i2
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::oracle::consecutive]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.consecutive_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.U64)
  (indices : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, indices1) => oracle.consecutive_loop.body first iter1
      indices1)
    (iter, indices)

/-- [ascon_ring_vrf::oracle::consecutive]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.consecutive (first : Std.U64) : Result (Array Std.U64 8#usize) := do
  let indices := Array.repeat 8#usize 0#u64
  oracle.consecutive_loop { start := 0#usize, «end» := backend.BATCH } first
    indices

/-- [ascon_ring_vrf::oracle::label_batch]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.label_batch_loop0_loop0.body
  (labels : Slice (primitives.bits.Bits 19#usize)) (first : Std.Usize)
  (word : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← first + i
    let b ← Slice.index_usize labels i1
    let i2 ← Array.index_usize b word
    let a ← Array.update words i i2
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::oracle::label_batch]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.label_batch_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (labels : Slice (primitives.bits.Bits 19#usize)) (first : Std.Usize)
  (word : Std.Usize) (words : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, words1) => oracle.label_batch_loop0_loop0.body labels first
      word iter1 words1)
    (iter, words)

/-- [ascon_ring_vrf::oracle::label_batch]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.label_batch_loop0.body
  (labels : Slice (primitives.bits.Bits 19#usize)) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (batch : vrf_primitives.keccak8.Xof8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak8.Xof8) vrf_primitives.keccak8.Xof8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done batch)
  | some word =>
    let words := Array.repeat 8#usize 0#u64
    let words1 ←
      oracle.label_batch_loop0_loop0
        { start := 0#usize, «end» := backend.BATCH } labels first word words
    let batch1 ←
      vrf_primitives.keccak8.Xof8.absorb
        backend.Keccak.Insts.Vrf_primitivesKeccak8Permute batch words1
    ok (cont (iter1, batch1))

/-- [ascon_ring_vrf::oracle::label_batch]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.label_batch_loop0
  (iter : core.ops.range.Range Std.Usize)
  (labels : Slice (primitives.bits.Bits 19#usize)) (first : Std.Usize)
  (batch : vrf_primitives.keccak8.Xof8) :
  Result vrf_primitives.keccak8.Xof8
  := do
  loop
    (fun (iter1, batch1) => oracle.label_batch_loop0.body labels first iter1
      batch1)
    (iter, batch)

/-- [ascon_ring_vrf::oracle::label_batch]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.label_batch
  (h0 : Array Std.U64 4#usize) (labels : Slice (primitives.bits.Bits 19#usize))
  (first : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← lift (UScalar.cast .U64 first)
  let a ← oracle.consecutive i
  let batch ← oracle.start_batch oracle.LABEL a h0
  let batch1 ←
    oracle.label_batch_loop0
      { start := 0#usize, «end» := params.WITNESS_WORDS } labels first batch
  let s ← vrf_primitives.keccak8.Xof8.finish batch1
  let (a1, _) ←
    vrf_primitives.keccak8.Stream8.squeeze
      backend.Keccak.Insts.Vrf_primitivesKeccak8Permute s
  ok a1

/-- [ascon_ring_vrf::oracle::labels]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.labels_loop0_loop0.body
  (batch : Std.Usize) (words : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (hashes : Array Std.U64 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    312#usize)) (Array Std.U64 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hashes)
  | some i =>
    let i1 ← Array.index_usize words i
    let i2 ← params.MASKS
    let i3 ← 1#u64 <<< i2
    let i4 ← backend.BATCH * batch
    let i5 ← i4 + i
    let i6 ← i1 % i3
    let a ← Array.update hashes i5 i6
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::oracle::labels]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.labels_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (hashes : Array Std.U64 312#usize)
  (batch : Std.Usize) (words : Array Std.U64 8#usize) :
  Result (Array Std.U64 312#usize)
  := do
  loop
    (fun (iter1, hashes1) => oracle.labels_loop0_loop0.body batch words iter1
      hashes1)
    (iter, hashes)

/-- [ascon_ring_vrf::oracle::labels]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.labels_loop0.body
  (h0 : Array Std.U64 4#usize) (labels : Slice (primitives.bits.Bits 19#usize))
  (iter : core.ops.range.Range Std.Usize) (hashes : Array Std.U64 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    312#usize)) (Array Std.U64 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hashes)
  | some batch =>
    let i ← backend.BATCH * batch
    let words ← oracle.label_batch h0 labels i
    let hashes1 ←
      oracle.labels_loop0_loop0 { start := 0#usize, «end» := backend.BATCH }
        hashes batch words
    ok (cont (iter1, hashes1))

/-- [ascon_ring_vrf::oracle::labels]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.labels_loop0
  (iter : core.ops.range.Range Std.Usize) (h0 : Array Std.U64 4#usize)
  (labels : Slice (primitives.bits.Bits 19#usize))
  (hashes : Array Std.U64 312#usize) :
  Result (Array Std.U64 312#usize)
  := do
  loop
    (fun (iter1, hashes1) => oracle.labels_loop0.body h0 labels iter1 hashes1)
    (iter, hashes)

/-- [ascon_ring_vrf::oracle::labels]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.labels
  (h0 : Array Std.U64 4#usize) (labels : Slice (primitives.bits.Bits 19#usize))
  :
  Result (Array Std.U64 312#usize)
  := do
  let hashes := Array.repeat 312#usize 0#u64
  let i ← params.PRODUCTS / backend.BATCH
  oracle.labels_loop0 { start := 0#usize, «end» := i } h0 labels hashes

/-- [ascon_ring_vrf::oracle::first_message]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.first_message_loop0.body
  (commitments : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (batch : vrf_primitives.keccak8.Xof8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak8.Xof8) vrf_primitives.keccak8.Xof8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done batch)
  | some i =>
    let i1 ← 2#usize * i
    let a ← Slice.index_usize commitments i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let b ← Slice.index_usize commitments i3
    let i4 ← Array.index_usize a 0#usize
    let i5 ← Array.index_usize a 1#usize
    let i6 ← Array.index_usize a 2#usize
    let i7 ← Array.index_usize a 3#usize
    let i8 ← Array.index_usize b 0#usize
    let i9 ← Array.index_usize b 1#usize
    let i10 ← Array.index_usize b 2#usize
    let i11 ← Array.index_usize b 3#usize
    let batch1 ←
      vrf_primitives.keccak8.Xof8.absorb
        backend.Keccak.Insts.Vrf_primitivesKeccak8Permute batch
        (Array.make 8#usize [ i4, i5, i6, i7, i8, i9, i10, i11 ])
    ok (cont (iter1, batch1))

/-- [ascon_ring_vrf::oracle::first_message]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.first_message_loop0
  (iter : core.ops.range.Range Std.Usize)
  (commitments : Slice (Array Std.U64 4#usize))
  (batch : vrf_primitives.keccak8.Xof8) :
  Result vrf_primitives.keccak8.Xof8
  := do
  loop
    (fun (iter1, batch1) => oracle.first_message_loop0.body commitments iter1
      batch1)
    (iter, batch)

/-- [ascon_ring_vrf::oracle::first_message]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.first_message_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (digests : vrf_primitives.keccak8.Stream8) (hash : vrf_primitives.keccak.Xof)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak8.Stream8 × vrf_primitives.keccak.Xof)
    vrf_primitives.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hash)
  | some _ =>
    let (a, digests1) ←
      vrf_primitives.keccak8.Stream8.squeeze
        backend.Keccak.Insts.Vrf_primitivesKeccak8Permute digests
    let s ← lift (Array.to_slice a)
    let hash1 ← oracle.absorb_words hash s
    ok (cont (iter1, digests1, hash1))

/-- [ascon_ring_vrf::oracle::first_message]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.first_message_loop1
  (iter : core.ops.range.Range Std.Usize)
  (digests : vrf_primitives.keccak8.Stream8) (hash : vrf_primitives.keccak.Xof)
  :
  Result vrf_primitives.keccak.Xof
  := do
  loop
    (fun (iter1, digests1, hash1) => oracle.first_message_loop1.body iter1
      digests1 hash1)
    (iter, digests, hash)

/-- [ascon_ring_vrf::oracle::first_message]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.first_message
  (h0 : Array Std.U64 4#usize) (commitments : Slice (Array Std.U64 4#usize))
  (message : Array Std.U8 2112#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let a ← oracle.consecutive 0#u64
  let batch ← oracle.start_batch oracle.COMMITMENTS a h0
  let i := Slice.len commitments
  let i1 ← i / 2#usize
  let batch1 ←
    oracle.first_message_loop0 { start := 0#usize, «end» := i1 } commitments
      batch
  let digests ← vrf_primitives.keccak8.Xof8.finish batch1
  let hash ← oracle.start oracle.FIRST_MESSAGE
  let s ← lift (Array.to_slice h0)
  let hash1 ← oracle.absorb_words hash s
  let hash2 ←
    oracle.first_message_loop1 { start := 0#usize, «end» := 4#usize } digests
      hash1
  let s1 ← lift (Array.to_slice message)
  let x ← vrf_primitives.keccak.Xof.with hash2 s1
  oracle.finish 4#usize x

/-- [ascon_ring_vrf::params::SELECTOR_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_hash.params.SELECTOR_BITS : Std.Usize := 11#usize

/-- [ascon_ring_vrf::params::WITNESS_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.params.WITNESS_BITS : Result Std.Usize := do
  let i ← 160#usize + 64#usize
  let i1 ← 3#usize * 320#usize
  let i2 ← i + i1
  i2 + params.SELECTOR_BITS

/-- [ascon_ring_vrf::voleith::LINES]
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.voleith.LINES : Result Std.Usize := do
  let i ← params.WITNESS_BITS
  let i1 ← params.MASKS
  i + i1

/-- [ascon_ring_vrf::voleith::COLUMNS]
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.voleith.COLUMNS : Result Std.Usize := do
  let i ← voleith.LINES
  i - params.LINE_CHECKS

/-- [ascon_ring_vrf::voleith::MATRIX_LEN]
    Source: 'designs/d-ring/rust/src/voleith/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_hash.voleith.MATRIX_LEN : Result Std.Usize := do
  let i ← voleith.COLUMNS
  params.LINE_CHECKS * i

/-- [ascon_ring_vrf::oracle::hash_challenge]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.hash_challenge_loop0_loop0.body
  (i : Std.Usize) (words : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some j =>
    let i1 ← 2#usize * j
    let i2 ← Array.index_usize words i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← 2#usize * j
    let i5 ← i4 + 1#usize
    let i6 ← Array.index_usize words i5
    let i7 ← lift (UScalar.cast .U128 i6)
    let i8 ← i7 <<< 64#i32
    let i9 ← 4#usize * i
    let i10 ← i9 + j
    let i11 ← lift (i3 ||| i8)
    let s ← Slice.update blocks i10 i11
    ok (cont (iter1, s))

/-- [ascon_ring_vrf::oracle::hash_challenge]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.hash_challenge_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128)
  (i : Std.Usize) (words : Array Std.U64 8#usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, blocks1) => oracle.hash_challenge_loop0_loop0.body i words
      iter1 blocks1)
    (iter, blocks)

/-- [ascon_ring_vrf::oracle::hash_challenge]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.hash_challenge_loop0.body
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128)
  (output : vrf_primitives.keccak8.Stream8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128) ×
    vrf_primitives.keccak8.Stream8) (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let (words, output1) ←
      vrf_primitives.keccak8.Stream8.squeeze
        backend.Keccak.Insts.Vrf_primitivesKeccak8Permute output
    let blocks1 ←
      oracle.hash_challenge_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        blocks i words
    ok (cont (iter1, blocks1, output1))

/-- [ascon_ring_vrf::oracle::hash_challenge]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.hash_challenge_loop0
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U128)
  (output : vrf_primitives.keccak8.Stream8) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, blocks1, output1) => oracle.hash_challenge_loop0.body iter1
      blocks1 output1)
    (iter, blocks, output)

/-- [ascon_ring_vrf::oracle::hash_challenge]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.hash_challenge
  (domain : Std.U8) (digest : Array Std.U64 4#usize) (blocks : Slice Std.U128)
  :
  Result (Slice Std.U128)
  := do
  let a ← oracle.consecutive 0#u64
  let x ← oracle.start_batch domain a digest
  let output ← vrf_primitives.keccak8.Xof8.finish x
  let i := Slice.len blocks
  let i1 ← i / 4#usize
  oracle.hash_challenge_loop0 { start := 0#usize, «end» := i1 } blocks output

/-- [ascon_ring_vrf::oracle::expand_challenge]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.expand_challenge_loop.body
  (blocks : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (elements : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done elements)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        blocks i
    let elements1 ← alloc.vec.Vec.push elements i1
    ok (cont (iter1, elements1))

/-- [ascon_ring_vrf::oracle::expand_challenge]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.expand_challenge_loop
  (iter : core.ops.range.Range Std.Usize) (blocks : alloc.vec.Vec Std.U128)
  (elements : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, elements1) => oracle.expand_challenge_loop.body blocks iter1
      elements1)
    (iter, elements)

/-- [ascon_ring_vrf::oracle::expand_challenge]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.expand_challenge
  (suite : params.Suite) (domain : Std.U8) (digest : Array Std.U64 4#usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  let blocks ← alloc.vec.from_elem core.clone.CloneU128 0#u128 len
  let blocks1 ←
    match suite with
    | params.Suite.Aes =>
      do
      let i ← Array.index_usize digest 0#usize
      let i1 ← lift (UScalar.cast .U128 i)
      let i2 ← Array.index_usize digest 1#usize
      let i3 ← lift (UScalar.cast .U128 i2)
      let i4 ← i3 <<< 64#i32
      let i5 ← lift (i1 ||| i4)
      let i6 ← Array.index_usize digest 2#usize
      let i7 ← lift (UScalar.cast .U128 i6)
      let i8 ← Array.index_usize digest 3#usize
      let i9 ← lift (UScalar.cast .U128 i8)
      let i10 ← i9 <<< 64#i32
      let i11 ← lift (i7 ||| i10)
      let i12 ← lift (UScalar.cast .U128 domain)
      let i13 ← i12 <<< 56#i32
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
      let s1 ← backend.aes256_ctr (Array.make 2#usize [ i5, i11 ]) i13 s
      ok (deref_mut_back s1)
    | params.Suite.Shake =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
      let s1 ← oracle.hash_challenge domain digest s
      ok (deref_mut_back s1)
  let elements := alloc.vec.Vec.with_capacity primitives.field.Gf128 len
  oracle.expand_challenge_loop { start := 0#usize, «end» := len } blocks1
    elements

/-- [ascon_ring_vrf::oracle::line_matrix]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.line_matrix
  (suite : params.Suite) (h1 : Array Std.U64 4#usize) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  let i ← voleith.MATRIX_LEN
  oracle.expand_challenge suite oracle.LINE_MATRIX h1 i

/-- [ascon_ring_vrf::oracle::hash_message]: loop body 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.hash_message_loop0.body
  (sent : Slice primitives.field.Gf128) (iter : core.ops.range.Range Std.Usize)
  (hash : vrf_primitives.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Xof) vrf_primitives.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hash)
  | some i =>
    let g ← Slice.index_usize sent i
    let a ← lift (core.num.U128.to_le_bytes g)
    let s ← lift (Array.to_slice a)
    let hash1 ← vrf_primitives.keccak.Xof.absorb hash s
    ok (cont (iter1, hash1))

/-- [ascon_ring_vrf::oracle::hash_message]: loop 0:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.hash_message_loop0
  (iter : core.ops.range.Range Std.Usize) (sent : Slice primitives.field.Gf128)
  (hash : vrf_primitives.keccak.Xof) :
  Result vrf_primitives.keccak.Xof
  := do
  loop
    (fun (iter1, hash1) => oracle.hash_message_loop0.body sent iter1 hash1)
    (iter, hash)

/-- [ascon_ring_vrf::oracle::hash_message]: loop body 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_hash.oracle.hash_message_loop1.body
  (implied : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize) (hash : vrf_primitives.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Xof) vrf_primitives.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hash)
  | some i =>
    let g ← Slice.index_usize implied i
    let a ← lift (core.num.U128.to_le_bytes g)
    let s ← lift (Array.to_slice a)
    let hash1 ← vrf_primitives.keccak.Xof.absorb hash s
    ok (cont (iter1, hash1))

/-- [ascon_ring_vrf::oracle::hash_message]: loop 1:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
@[rust_loop]
def _root_.ascon_ring_hash.oracle.hash_message_loop1
  (iter : core.ops.range.Range Std.Usize)
  (implied : Slice primitives.field.Gf128) (hash : vrf_primitives.keccak.Xof) :
  Result vrf_primitives.keccak.Xof
  := do
  loop
    (fun (iter1, hash1) => oracle.hash_message_loop1.body implied iter1 hash1)
    (iter, hash)

/-- [ascon_ring_vrf::oracle::hash_message]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.hash_message
  (domain : Std.U8) (previous : Array Std.U64 4#usize)
  (sent : Slice primitives.field.Gf128)
  (implied : Slice primitives.field.Gf128) :
  Result (Array Std.U64 4#usize)
  := do
  let hash ← oracle.start domain
  let s ← lift (Array.to_slice previous)
  let hash1 ← oracle.absorb_words hash s
  let i := Slice.len sent
  let hash2 ←
    oracle.hash_message_loop0 { start := 0#usize, «end» := i } sent hash1
  let i1 := Slice.len implied
  let hash3 ←
    oracle.hash_message_loop1 { start := 0#usize, «end» := i1 } implied hash2
  oracle.finish 4#usize hash3

/-- [ascon_ring_vrf::oracle::second_message]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.second_message
  (h1 : Array Std.U64 4#usize) (alpha : Array primitives.field.Gf128 4#usize)
  (beta : Array primitives.field.Gf128 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let s ← lift (Array.to_slice alpha)
  let s1 ← lift (Array.to_slice beta)
  oracle.hash_message oracle.SECOND_MESSAGE h1 s s1

/-- [ascon_ring_vrf::oracle::constraint_weights]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.constraint_weights
  (suite : params.Suite) (h2 : Array Std.U64 4#usize) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  oracle.expand_challenge suite oracle.CONSTRAINT_WEIGHTS h2
    circuit.CONSTRAINTS

/-- [ascon_ring_vrf::oracle::third_message]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.third_message
  (h2 : Array Std.U64 4#usize)
  (polynomial : Array primitives.field.Gf128 8#usize)
  (constant : primitives.field.Gf128) :
  Result (Array Std.U64 4#usize)
  := do
  let s ← lift (Array.to_slice polynomial)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ constant ]))
  oracle.hash_message oracle.THIRD_MESSAGE h2 s s1

/-- [ascon_ring_vrf::oracle::grinding]:
    Source: 'designs/d-ring/rust/src/oracle.rs' -/
def _root_.ascon_ring_hash.oracle.grinding
  (h3 : Array Std.U64 4#usize) (first : Std.U64) :
  Result ((Array Std.U128 8#usize) × (Array Std.U64 8#usize))
  := do
  let a ← oracle.consecutive first
  let x ← oracle.start_batch oracle.GRINDING a h3
  let output ← vrf_primitives.keccak8.Xof8.finish x
  let (bits, output1) ← oracle.squeeze_blocks output
  let (a1, _) ←
    vrf_primitives.keccak8.Stream8.squeeze
      backend.Keccak.Insts.Vrf_primitivesKeccak8Permute output1
  ok (bits, a1)

end ascon_ring_hash
