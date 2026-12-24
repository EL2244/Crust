-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.VoleGadgetMod
import VrfRust.Rotatable.Funs.VoleParams
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::proof::{impl core::clone::Clone for rotatable_vrf::vole::proof::Shape}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.Insts.CoreCloneClone.clone
  (self : vole.proof.Shape) : Result vole.proof.Shape := do
  ok self

/-- [rotatable_vrf::vole::proof::{impl core::clone::Clone for rotatable_vrf::vole::proof::Proof}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Proof.Insts.CoreCloneClone.clone
  (self : vole.proof.Proof) : Result vole.proof.Proof := do
  let s ← vole.proof.Shape.Insts.CoreCloneClone.clone self.shape
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64)
      self.corrections
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64)
      self.garbled
  let v2 ←
    alloc.vec.CloneVec.clone arch.poly.Gf128.Insts.CoreCloneClone
      self.line_slopes
  let v3 ←
    alloc.vec.CloneVec.clone arch.poly.Gf128.Insts.CoreCloneClone self.messages
  let v4 ←
    alloc.vec.CloneVec.clone arch.poly.Gf128.Insts.CoreCloneClone
      self.coefficients
  let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU128 self.seeds
  let v6 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.hidden_commitments
  let i ← lift (core.clone.impls.CloneU128.clone self.challenge)
  let i1 ← lift (core.clone.impls.CloneU128.clone self.salt)
  let i2 ← lift (core.clone.impls.CloneU32.clone self.counter)
  ok
    {
      shape := s,
      corrections := v,
      garbled := v1,
      line_slopes := v2,
      messages := v3,
      coefficients := v4,
      seeds := v5,
      hidden_commitments := v6,
      challenge := i,
      salt := i1,
      counter := i2
    }

/-- [rotatable_vrf::vole::proof::read_digests]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.read_digests_loop.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (digests : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digests)
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← start + i1
    let a ← bits.take 32#usize bytes i2
    let digests1 ← alloc.vec.Vec.push digests a
    ok (cont (iter1, digests1))

/-- [rotatable_vrf::vole::proof::read_digests]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.read_digests_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (digests : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, digests1) => vole.proof.read_digests_loop.body bytes start
      iter1 digests1)
    (iter, digests)

/-- [rotatable_vrf::vole::proof::read_digests]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.read_digests
  (bytes : Slice Std.U8) (start : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  let digests := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) count
  vole.proof.read_digests_loop { start := 0#usize, «end» := count } bytes start
    digests

/-- [rotatable_vrf::vole::proof::read_numbers]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.read_numbers_loop.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (numbers : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some i =>
    let i1 ← 16#usize * i
    let i2 ← start + i1
    let i3 ← bits.load_number bytes i2
    let numbers1 ← alloc.vec.Vec.push numbers i3
    ok (cont (iter1, numbers1))

/-- [rotatable_vrf::vole::proof::read_numbers]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.read_numbers_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (numbers : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, numbers1) => vole.proof.read_numbers_loop.body bytes start
      iter1 numbers1)
    (iter, numbers)

/-- [rotatable_vrf::vole::proof::read_numbers]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.read_numbers
  (bytes : Slice Std.U8) (start : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  let numbers := alloc.vec.Vec.with_capacity Std.U128 count
  vole.proof.read_numbers_loop { start := 0#usize, «end» := count } bytes start
    numbers

/-- [rotatable_vrf::vole::proof::read_elements]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.read_elements_loop.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (elements : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done elements)
  | some i =>
    let i1 ← 16#usize * i
    let i2 ← start + i1
    let i3 ← bits.load_number bytes i2
    let g ← arch.poly.Gf128.new i3
    let elements1 ← alloc.vec.Vec.push elements g
    ok (cont (iter1, elements1))

/-- [rotatable_vrf::vole::proof::read_elements]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.read_elements_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (elements : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, elements1) => vole.proof.read_elements_loop.body bytes start
      iter1 elements1)
    (iter, elements)

/-- [rotatable_vrf::vole::proof::read_elements]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.read_elements
  (bytes : Slice Std.U8) (start : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let elements := alloc.vec.Vec.with_capacity arch.poly.Gf128 count
  vole.proof.read_elements_loop { start := 0#usize, «end» := count } bytes
    start elements

/-- [rotatable_vrf::vole::proof::read_strings]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.read_strings_loop.body
  (bytes : Slice Std.U8) (start : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (strings : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done strings)
  | some i =>
    let i1 ← i * len
    let i2 ← start + i1
    let v ← bits.read bytes i2 len
    let strings1 ← alloc.vec.Vec.push strings v
    ok (cont (iter1, strings1))

/-- [rotatable_vrf::vole::proof::read_strings]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.read_strings_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (len : Std.Usize)
  (strings : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, strings1) => vole.proof.read_strings_loop.body bytes start len
      iter1 strings1)
    (iter, strings)

/-- [rotatable_vrf::vole::proof::read_strings]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.read_strings
  (bytes : Slice Std.U8) (start : Std.Usize) (len : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let strings := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) count
  vole.proof.read_strings_loop { start := 0#usize, «end» := count } bytes start
    len strings

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Shape}::masks]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.masks (self : vole.proof.Shape) : Result Std.Usize := do
  let i ← vole.params.BLINDERS + self.pads
  i + vole.params.CHECKS

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Shape}::string_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.string_bytes
  (self : vole.proof.Shape) : Result Std.Usize := do
  let i ← self.witness_bits / 8#usize
  let i1 ← i * vole.params.GROUPS
  let i2 ← vole.proof.Shape.masks self
  let i3 ← vole.gadget.PRODUCTS / 8#usize
  let i4 ← i2 * i3
  i1 + i4

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Shape}::proof_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.proof_bytes
  (self : vole.proof.Shape) : Result Std.Usize := do
  let i ← vole.params.CHECKS + self.pads
  let i1 ← i + vole.params.DEGREE
  let i2 ← i1 - 1#usize
  let i3 ← i2 + vole.params.MAX_OPENED_SEEDS
  let numbers ← i3 + 2#usize
  let i4 ← vole.proof.Shape.string_bytes self
  let i5 ← 16#usize * numbers
  let i6 ← i4 + i5
  let i7 ← 32#usize * vole.params.GROUPS
  let i8 ← i6 + i7
  i8 + 4#usize

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Proof.from_bytes
  (shape : vole.proof.Shape) (bytes : Slice Std.U8) :
  Result (core.result.Result vole.proof.Proof error.Error)
  := do
  let i := Slice.len bytes
  let i1 ← vole.proof.Shape.proof_bytes shape
  if i != i1
  then ok (core.result.Result.Err error.Error.BadLength)
  else
    let masks ← vole.proof.Shape.masks shape
    let slopes ← vole.proof.Shape.string_bytes shape
    let i2 ← 16#usize * vole.params.CHECKS
    let messages ← slopes + i2
    let i3 ← 16#usize * shape.pads
    let coefficients ← messages + i3
    let i4 ← vole.params.DEGREE - 1#usize
    let i5 ← 16#usize * i4
    let seeds ← coefficients + i5
    let i6 ← 16#usize * vole.params.MAX_OPENED_SEEDS
    let commitments ← seeds + i6
    let i7 ← 32#usize * vole.params.GROUPS
    let challenge ← commitments + i7
    let v ←
      vole.proof.read_strings bytes 0#usize shape.witness_bits
        vole.params.GROUPS
    let i8 ← shape.witness_bits * vole.params.GROUPS
    let v1 ← vole.proof.read_strings bytes i8 masks vole.gadget.PRODUCTS
    let v2 ← vole.proof.read_elements bytes slopes vole.params.CHECKS
    let v3 ← vole.proof.read_elements bytes messages shape.pads
    let i9 ← vole.params.DEGREE - 1#usize
    let v4 ← vole.proof.read_elements bytes coefficients i9
    let v5 ← vole.proof.read_numbers bytes seeds vole.params.MAX_OPENED_SEEDS
    let v6 ← vole.proof.read_digests bytes commitments vole.params.GROUPS
    let i10 ← bits.load_number bytes challenge
    let i11 ← challenge + 16#usize
    let i12 ← bits.load_number bytes i11
    let i13 ← challenge + 32#usize
    let a ← bits.take 4#usize bytes i13
    let i14 ← lift (core.num.U32.from_le_bytes a)
    ok (core.result.Result.Ok
      {
        shape,
        corrections := v,
        garbled := v1,
        line_slopes := v2,
        messages := v3,
        coefficients := v4,
        seeds := v5,
        hidden_commitments := v6,
        challenge := i10,
        salt := i12,
        counter := i14
      })

/-- [rotatable_vrf::vole::proof::write_elements]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.write_elements_loop.body
  (elements : Slice arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let g ← Slice.index_usize elements i
    let i1 ← arch.poly.Gf128.bits g
    let a ← lift (core.num.U128.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rotatable_vrf::vole::proof::write_elements]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.write_elements_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (elements : Slice arch.poly.Gf128) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => vole.proof.write_elements_loop.body elements iter1
      out1)
    (iter, out)

/-- [rotatable_vrf::vole::proof::write_elements]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.write_elements
  (out : alloc.vec.Vec Std.U8) (elements : Slice arch.poly.Gf128) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len elements
  vole.proof.write_elements_loop { start := 0#usize, «end» := i } out elements

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop0.body
  (self : vole.proof.Proof) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (packed : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut packed)
    let i1 ← i * self.shape.witness_bits
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← bits.put_all s i1 s1 self.shape.witness_bits
    let packed1 := deref_mut_back s2
    ok (cont (iter1, packed1))

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop0
  (self : vole.proof.Proof) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (packed : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, packed1) => vole.proof.Proof.to_bytes_loop0.body self v iter1
      packed1)
    (iter, packed)

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop1.body
  (self : vole.proof.Proof) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (masks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (packed : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed)
  | some i =>
    let i1 ← self.shape.witness_bits * vole.params.GROUPS
    let i2 ← i * masks
    let start ← i1 + i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut packed)
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← bits.put_all s start s1 masks
    let packed1 := deref_mut_back s2
    ok (cont (iter1, packed1))

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop1
  (self : vole.proof.Proof) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (masks : Std.Usize)
  (packed : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, packed1) => vole.proof.Proof.to_bytes_loop1.body self v masks
      iter1 packed1)
    (iter, packed)

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop2.body
  (v : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let a ← lift (core.num.U128.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => vole.proof.Proof.to_bytes_loop2.body v iter1 out1)
    (iter, out)

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop body 3:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop3.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]: loop 3:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => vole.proof.Proof.to_bytes_loop3.body v iter1 out1)
    (iter, out)

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Proof}::to_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Proof.to_bytes
  (self : vole.proof.Proof) : Result (alloc.vec.Vec Std.U8) := do
  let masks ← vole.proof.Shape.masks self.shape
  let i ← self.shape.witness_bits * vole.params.GROUPS
  let i1 ← masks * vole.gadget.PRODUCTS
  let i2 ← i + i1
  let packed ← bits.zeros i2
  let packed1 ←
    vole.proof.Proof.to_bytes_loop0 self
      { start := 0#usize, «end» := vole.params.GROUPS } self.corrections packed
  let packed2 ←
    vole.proof.Proof.to_bytes_loop1 self
      { start := 0#usize, «end» := vole.gadget.PRODUCTS } self.garbled masks
      packed1
  let i3 ← vole.proof.Shape.proof_bytes self.shape
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let s := alloc.vec.Vec.deref packed2
  let i4 ← vole.proof.Shape.string_bytes self.shape
  let out1 ← bits.write out s i4
  let s1 := alloc.vec.Vec.deref self.line_slopes
  let out2 ← vole.proof.write_elements out1 s1
  let s2 := alloc.vec.Vec.deref self.messages
  let out3 ← vole.proof.write_elements out2 s2
  let s3 := alloc.vec.Vec.deref self.coefficients
  let out4 ← vole.proof.write_elements out3 s3
  let i5 := alloc.vec.Vec.len self.seeds
  let out5 ←
    vole.proof.Proof.to_bytes_loop2 { start := 0#usize, «end» := i5 }
      self.seeds out4
  let i6 := alloc.vec.Vec.len self.hidden_commitments
  let out6 ←
    vole.proof.Proof.to_bytes_loop3 { start := 0#usize, «end» := i6 }
      self.hidden_commitments out5
  let a ← lift (core.num.U128.to_le_bytes self.challenge)
  let s4 ← lift (Array.to_slice a)
  let out7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s4
  let a1 ← lift (core.num.U128.to_le_bytes self.salt)
  let s5 ← lift (Array.to_slice a1)
  let out8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out7 s5
  let a2 ← lift (core.num.U32.to_le_bytes self.counter)
  let s6 ← lift (Array.to_slice a2)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out8 s6

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Shape}::first_pad]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.first_pad
  (self : vole.proof.Shape) : Result Std.Usize := do
  self.witness_bits + vole.params.BLINDERS

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Shape}::layout]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.layout
  (self : vole.proof.Shape) :
  Result (Array (Array Std.Usize 2#usize) 9#usize)
  := do
  let i ← vole.proof.Shape.masks self
  let i1 ← vole.params.DEGREE - 1#usize
  ok
    (Array.make 9#usize [
      Array.make 2#usize [ self.witness_bits, vole.params.GROUPS ],
      Array.make 2#usize [ i, vole.gadget.PRODUCTS ],
      Array.make 2#usize [ 128#usize, vole.params.CHECKS ],
      Array.make 2#usize [ 128#usize, self.pads ],
      Array.make 2#usize [ 128#usize, i1 ],
      Array.make 2#usize [ 128#usize, vole.params.MAX_OPENED_SEEDS ],
      Array.make 2#usize [ 256#usize, vole.params.GROUPS ],
      Array.make 2#usize [ 128#usize, 2#usize ],
      Array.make 2#usize [ 32#usize, 1#usize ]
      ])

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Shape}::tape_offset]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.tape_offset
  (self : vole.proof.Shape) (mask : Std.Usize) : Result Std.Usize := do
  let i ← mask * vole.params.GROUP_BITS
  self.witness_bits + i

/-- [rotatable_vrf::vole::proof::{rotatable_vrf::vole::proof::Shape}::tape_bits]:
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
def _root_.rotatable_vrf.vole.proof.Shape.tape_bits
  (self : vole.proof.Shape) : Result Std.Usize := do
  let i ← vole.proof.Shape.masks self
  vole.proof.Shape.tape_offset self i

end rotatable_vrf
