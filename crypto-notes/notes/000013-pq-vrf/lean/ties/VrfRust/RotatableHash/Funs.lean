-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.RotatableHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_hash

/-- [rotatable_vrf::hash::DIGITS]
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.rotatable_hash.hash.DIGITS : Std.Usize := 9#usize

/-- [rotatable_vrf::hash::write_limb]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.write_limb_loop.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (digits : Slice Std.U8) (limb : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.U64) (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some i =>
    let i1 ← limb % 10#u64
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← 48#u8 + i2
    let i4 ← «at» + hash.DIGITS
    let i5 ← i4 - 1#usize
    let i6 ← i5 - i
    let s ← Slice.update digits i6 i3
    let limb1 ← limb / 10#u64
    ok (cont (iter1, s, limb1))

/-- [rotatable_vrf::hash::write_limb]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.write_limb_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.U8)
  («at» : Std.Usize) (limb : Std.U64) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, digits1, limb1) => hash.write_limb_loop.body «at» iter1
      digits1 limb1)
    (iter, digits, limb)

/-- [rotatable_vrf::hash::write_limb]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[reducible]
def _root_.rotatable_hash.hash.write_limb
  (digits : Slice Std.U8) («at» : Std.Usize) (limb : Std.U64) :
  Result (Slice Std.U8)
  := do
  hash.write_limb_loop { start := 0#usize, «end» := hash.DIGITS } digits «at»
    limb

/-- [rotatable_vrf::hash::BASE]
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.rotatable_hash.hash.BASE : Std.U64 := 1000000000#u64

/-- [rotatable_vrf::hash::shift_in]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.shift_in_loop0.body
  (iter : core.ops.range.Range Std.Usize) (limbs : alloc.vec.Vec Std.U64)
  (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.U64) ((alloc.vec.Vec Std.U64) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (limbs, carry))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) limbs
        i
    let i2 ← i1 <<< 32#i32
    let carry1 ← carry + i2
    let limb ← carry1 % hash.BASE
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        limbs i
    let carry2 ← carry1 / hash.BASE
    let limbs1 := index_mut_back limb
    ok (cont (iter1, limbs1, carry2))

/-- [rotatable_vrf::hash::shift_in]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.shift_in_loop0
  (iter : core.ops.range.Range Std.Usize) (limbs : alloc.vec.Vec Std.U64)
  (carry : Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × Std.U64)
  := do
  loop
    (fun (iter1, limbs1, carry1) => hash.shift_in_loop0.body iter1 limbs1
      carry1)
    (iter, limbs, carry)

/-- [rotatable_vrf::hash::shift_in]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.shift_in_loop1.body
  (limbs : alloc.vec.Vec Std.U64) (carry : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec Std.U64) × Std.U64) (alloc.vec.Vec
    Std.U64))
  := do
  if carry > 0#u64
  then
    let i ← carry % hash.BASE
    let limbs1 ← alloc.vec.Vec.push limbs i
    let carry1 ← carry / hash.BASE
    ok (cont (limbs1, carry1))
  else ok (done limbs)

/-- [rotatable_vrf::hash::shift_in]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.shift_in_loop1
  (limbs : alloc.vec.Vec Std.U64) (carry : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (limbs1, carry1) => hash.shift_in_loop1.body limbs1 carry1)
    (limbs, carry)

/-- [rotatable_vrf::hash::shift_in]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.shift_in
  (limbs : alloc.vec.Vec Std.U64) (carry : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := alloc.vec.Vec.len limbs
  let (limbs1, carry1) ←
    hash.shift_in_loop0 { start := 0#usize, «end» := i } limbs carry
  hash.shift_in_loop1 limbs1 carry1

/-- [rotatable_vrf::hash::to_limbs]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.to_limbs_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (limbs : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let i1 := Slice.len words
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let word ← Slice.index_usize words i3
    let i4 ← word >>> 32#i32
    let limbs1 ← hash.shift_in limbs i4
    let i5 ← lift (word &&& 4294967295#u64)
    let limbs2 ← hash.shift_in limbs1 i5
    ok (cont (iter1, limbs2))

/-- [rotatable_vrf::hash::to_limbs]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.to_limbs_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (limbs : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, limbs1) => hash.to_limbs_loop.body words iter1 limbs1)
    (iter, limbs)

/-- [rotatable_vrf::hash::to_limbs]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.to_limbs
  (words : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len words
  let i1 ← 3#usize * i
  let limbs := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := Slice.len words
  hash.to_limbs_loop { start := 0#usize, «end» := i2 } words limbs

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::put]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.put
  (self : hash.Text) (text : Slice Std.U8) : Result hash.Text := do
  let x ← vrf_primitives.keccak.Xof.absorb self.xof text
  ok { xof := x }

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::decimal]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.decimal_loop0.body
  (limbs : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (digits : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut digits)
    let i1 := alloc.vec.Vec.len limbs
    let i2 ← i1 - i
    let i3 ← hash.DIGITS * i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) limbs
        i
    let s1 ← hash.write_limb s i3 i4
    let digits1 := deref_mut_back s1
    ok (cont (iter1, digits1))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::decimal]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.decimal_loop0
  (iter : core.ops.range.Range Std.Usize) (limbs : alloc.vec.Vec Std.U64)
  (digits : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, digits1) => hash.Text.decimal_loop0.body limbs iter1 digits1)
    (iter, digits)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::decimal]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.decimal_loop1.body
  (digits : alloc.vec.Vec Std.U8) (start : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← start + 1#usize
  let i1 := alloc.vec.Vec.len digits
  if i < i1
  then
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) digits
        start
    if i2 = 48#u8
    then let start1 ← start + 1#usize
         ok (cont start1)
    else ok (done start)
  else ok (done start)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::decimal]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.decimal_loop1
  (digits : alloc.vec.Vec Std.U8) (start : Std.Usize) : Result Std.Usize := do
  loop
    (fun start1 => hash.Text.decimal_loop1.body digits start1)
    start

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::decimal]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.decimal
  (self : hash.Text) (words : Slice Std.U64) : Result hash.Text := do
  let limbs ← hash.to_limbs words
  let i := alloc.vec.Vec.len limbs
  let i1 ← i + 1#usize
  let i2 ← hash.DIGITS * i1
  let digits ← alloc.vec.from_elem core.clone.CloneU8 48#u8 i2
  let i3 := alloc.vec.Vec.len limbs
  let digits1 ←
    hash.Text.decimal_loop0 { start := 0#usize, «end» := i3 } limbs digits
  let start ← hash.Text.decimal_loop1 digits1 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      digits1 { start }
  hash.Text.put self s

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::number]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.number
  (self : hash.Text) (number : Std.U128) : Result hash.Text := do
  let i ← lift (UScalar.cast .U64 number)
  let i1 ← number >>> 64#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  let s ← lift (Array.to_slice (Array.make 2#usize [ i, i2 ]))
  hash.Text.decimal self s

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::public_key]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.public_key
  (self : hash.Text) (seed : Std.U128) (image : Array Std.U64 5#usize) :
  Result hash.Text
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 40#u8 ]))
  let self1 ← hash.Text.put self s
  let self2 ← hash.Text.number self1 seed
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let self3 ← hash.Text.put self2 s1
  let s2 ← lift (Array.to_slice image)
  let self4 ← hash.Text.decimal self3 s2
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ 41#u8 ]))
  hash.Text.put self4 s3

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::finish]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.finish
  (self : hash.Text) : Result vrf_primitives.keccak.Stream := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 41#u8 ]))
  let x ← vrf_primitives.keccak.Xof.with self.xof s
  vrf_primitives.keccak.Xof.finish x

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::new]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.new (start : Slice Std.U8) : Result hash.Text := do
  let x ← vrf_primitives.keccak.Xof.shake256
  let xof ← vrf_primitives.keccak.Xof.with x start
  ok { xof }

/-- [rotatable_vrf::hash::read_lanes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.read_lanes_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (stream : vrf_primitives.keccak.Stream) (lanes : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Stream × (Array Std.U64 5#usize)) (Array Std.U64
    5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let (a, stream1) ← vrf_primitives.keccak.Stream.read 8#usize stream
    let i1 ← lift (core.num.U64.from_le_bytes a)
    let a1 ← Array.update lanes i i1
    ok (cont (iter1, stream1, a1))

/-- [rotatable_vrf::hash::read_lanes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.read_lanes_loop
  (iter : core.ops.range.Range Std.Usize)
  (stream : vrf_primitives.keccak.Stream) (lanes : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, stream1, lanes1) => hash.read_lanes_loop.body iter1 stream1
      lanes1)
    (iter, stream, lanes)

/-- [rotatable_vrf::hash::read_lanes]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.read_lanes
  (stream : vrf_primitives.keccak.Stream) :
  Result (Array Std.U64 5#usize)
  := do
  let lanes := Array.repeat 5#usize 0#u64
  hash.read_lanes_loop { start := 0#usize, «end» := 5#usize } stream lanes

/-- [rotatable_vrf::hash::alpha]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.alpha
  (seed : Std.U128) (image : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        40#u8, 39#u8, 97#u8, 108#u8, 112#u8, 104#u8, 97#u8, 39#u8, 44#u8, 32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.public_key text seed image
  let s1 ← hash.Text.finish text1
  hash.read_lanes s1

/-- [rotatable_vrf::hash::beta]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.beta
  (seed : Std.U128) (image : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        40#u8, 39#u8, 98#u8, 101#u8, 116#u8, 97#u8, 39#u8, 44#u8, 32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.public_key text seed image
  let s1 ← hash.Text.finish text1
  hash.read_lanes s1

/-- [rotatable_vrf::hash::hex]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.hex (digit : Std.U8) : Result Std.U8 := do
  if digit < 10#u8
  then 48#u8 + digit
  else let i ← digit - 10#u8
       97#u8 + i

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::escape]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.escape
  (self : hash.Text) (byte : Std.U8) (quote : Std.U8) : Result hash.Text := do
  if byte = quote
  then
    let s ← lift (Array.to_slice (Array.make 2#usize [ 92#u8, byte ]))
    hash.Text.put self s
  else
    if byte = 92#u8
    then
      let s ← lift (Array.to_slice (Array.make 2#usize [ 92#u8, byte ]))
      hash.Text.put self s
    else
      if byte = 9#u8
      then
        let s ← lift (Array.to_slice (Array.make 2#usize [ 92#u8, 116#u8 ]))
        hash.Text.put self s
      else
        if byte = 10#u8
        then
          let s ← lift (Array.to_slice (Array.make 2#usize [ 92#u8, 110#u8 ]))
          hash.Text.put self s
        else
          if byte = 13#u8
          then
            let s ←
              lift (Array.to_slice (Array.make 2#usize [ 92#u8, 114#u8 ]))
            hash.Text.put self s
          else
            if byte < 32#u8
            then
              let i ← byte >>> 4#i32
              let i1 ← hash.hex i
              let i2 ← lift (byte &&& 15#u8)
              let i3 ← hash.hex i2
              let s ←
                lift (Array.to_slice
                  (Array.make 4#usize [ 92#u8, 120#u8, i1, i3 ]))
              hash.Text.put self s
            else
              if byte >= 127#u8
              then
                let i ← byte >>> 4#i32
                let i1 ← hash.hex i
                let i2 ← lift (byte &&& 15#u8)
                let i3 ← hash.hex i2
                let s ←
                  lift (Array.to_slice
                    (Array.make 4#usize [ 92#u8, 120#u8, i1, i3 ]))
                hash.Text.put self s
              else
                let s ← lift (Array.to_slice (Array.make 1#usize [ byte ]))
                hash.Text.put self s

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::byte_string]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.byte_string_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (single : Bool) (double : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) (Bool ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (single, double))
  | some i =>
    let i1 ← Slice.index_usize bytes i
    let i2 ← Slice.index_usize bytes i
    ok (cont (iter1, single || (i1 = 39#u8), double || (i2 = 34#u8)))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::byte_string]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.byte_string_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (single : Bool) (double : Bool) :
  Result (Bool × Bool)
  := do
  loop
    (fun (iter1, single1, double1) => hash.Text.byte_string_loop0.body bytes
      iter1 single1 double1)
    (iter, single, double)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::byte_string]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.byte_string_loop1.body
  (bytes : Slice Std.U8) (quote : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize bytes i
    let self1 ← hash.Text.escape self i1 quote
    ok (cont (iter1, self1))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::byte_string]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.byte_string_loop1
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text)
  (bytes : Slice Std.U8) (quote : Std.U8) :
  Result hash.Text
  := do
  loop
    (fun (iter1, self1) => hash.Text.byte_string_loop1.body bytes quote iter1
      self1)
    (iter, self)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::byte_string]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.byte_string
  (self : hash.Text) (bytes : Slice Std.U8) : Result hash.Text := do
  let i := Slice.len bytes
  let (single, double) ←
    hash.Text.byte_string_loop0 { start := 0#usize, «end» := i } bytes false
      false
  let quote ←
    if single
    then if double
         then ok 39#u8
         else ok 34#u8
    else ok 39#u8
  let s ← lift (Array.to_slice (Array.make 2#usize [ 98#u8, quote ]))
  let self1 ← hash.Text.put self s
  let i1 := Slice.len bytes
  let self2 ←
    hash.Text.byte_string_loop1 { start := 0#usize, «end» := i1 } self1 bytes
      quote
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ quote ]))
  hash.Text.put self2 s1

/-- [rotatable_vrf::hash::input]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.input (input : Slice Std.U8) : Result (Array Std.U64 5#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        40#u8, 39#u8, 100#u8, 105#u8, 114#u8, 101#u8, 99#u8, 116#u8, 111#u8,
        114#u8, 121#u8, 39#u8, 44#u8, 32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.byte_string text input
  let s1 ← hash.Text.finish text1
  hash.read_lanes s1

/-- [rotatable_vrf::hash::seed_point]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.seed_point (seed : Std.U128) : Result (Array Std.U64 5#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 40#u8, 39#u8, 75#u8, 39#u8, 44#u8, 32#u8 ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.number text seed
  let s1 ← hash.Text.finish text1
  hash.read_lanes s1

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::place]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.place
  (self : hash.Text) (salt : Std.U128) (position : Std.Usize) :
  Result hash.Text
  := do
  let self1 ← hash.Text.number self salt
  let s ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let self2 ← hash.Text.put self1 s
  let i ← lift (UScalar.cast .U128 position)
  let self3 ← hash.Text.number self2 i
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  hash.Text.put self3 s1

/-- [rotatable_vrf::hash::read_number]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.read_number
  (stream : vrf_primitives.keccak.Stream) :
  Result (Std.U128 × vrf_primitives.keccak.Stream)
  := do
  let (a, stream1) ← vrf_primitives.keccak.Stream.read 16#usize stream
  let i ← lift (core.num.U128.from_le_bytes a)
  ok (i, stream1)

/-- [rotatable_vrf::hash::tree]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.tree
  (salt : Std.U128) (node : Std.Usize) (seed : Std.U128) :
  Result (Array Std.U128 2#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        40#u8, 39#u8, 116#u8, 114#u8, 101#u8, 101#u8, 39#u8, 44#u8, 32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.place text salt node
  let text2 ← hash.Text.number text1 seed
  let stream ← hash.Text.finish text2
  let (left, stream1) ← hash.read_number stream
  let (right, _) ← hash.read_number stream1
  ok (Array.make 2#usize [ left, right ])

/-- [rotatable_vrf::hash::read_words]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.read_words_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (stream : vrf_primitives.keccak.Stream) (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Stream × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some _ =>
    let (a, stream1) ← vrf_primitives.keccak.Stream.read 8#usize stream
    let i ← lift (core.num.U64.from_le_bytes a)
    let words1 ← alloc.vec.Vec.push words i
    ok (cont (iter1, stream1, words1))

/-- [rotatable_vrf::hash::read_words]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.read_words_loop
  (iter : core.ops.range.Range Std.Usize)
  (stream : vrf_primitives.keccak.Stream) (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, stream1, words1) => hash.read_words_loop.body iter1 stream1
      words1)
    (iter, stream, words)

/-- [rotatable_vrf::hash::read_words]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.read_words
  (stream : vrf_primitives.keccak.Stream) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let words := alloc.vec.Vec.with_capacity Std.U64 count
  hash.read_words_loop { start := 0#usize, «end» := count } stream words

/-- [rotatable_vrf::hash::leaf]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.leaf
  (salt : Std.U128) (node : Std.Usize) (seed : Std.U128) (words : Std.Usize) :
  Result ((Array Std.U8 32#usize) × (alloc.vec.Vec Std.U64))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        40#u8, 39#u8, 108#u8, 101#u8, 97#u8, 102#u8, 39#u8, 44#u8, 32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.place text salt node
  let text2 ← hash.Text.number text1 seed
  let stream ← hash.Text.finish text2
  let (commitment, stream1) ← vrf_primitives.keccak.Stream.read 32#usize stream
  let v ← hash.read_words stream1 words
  ok (commitment, v)

/-- [rotatable_vrf::hash::label]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.label
  (salt : Std.U128) (product : Std.Usize) (label : Slice Std.U64)
  (words : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        40#u8, 39#u8, 108#u8, 97#u8, 98#u8, 101#u8, 108#u8, 39#u8, 44#u8, 32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.place text salt product
  let text2 ← hash.Text.decimal text1 label
  let s1 ← hash.Text.finish text2
  hash.read_words s1 words

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::separate]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.separate
  (self : hash.Text) (i : Std.Usize) : Result hash.Text := do
  if i > 0#usize
  then
    let s ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
    hash.Text.put self s
  else ok self

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::strings]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.strings_loop.body
  (strings : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← hash.Text.separate self i
    let v ← Slice.index_usize strings i
    let s := alloc.vec.Vec.deref v
    let self2 ← hash.Text.decimal self1 s
    ok (cont (iter1, self2))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::strings]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.strings_loop
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text)
  (strings : Slice (alloc.vec.Vec Std.U64)) :
  Result hash.Text
  := do
  loop
    (fun (iter1, self1) => hash.Text.strings_loop.body strings iter1 self1)
    (iter, self)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::strings]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.strings
  (self : hash.Text) (strings : Slice (alloc.vec.Vec Std.U64)) :
  Result hash.Text
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 44#u8, 32#u8, 91#u8 ]))
  let self1 ← hash.Text.put self s
  let i := Slice.len strings
  let self2 ←
    hash.Text.strings_loop { start := 0#usize, «end» := i } self1 strings
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 93#u8 ]))
  hash.Text.put self2 s1

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::digest]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.digest_loop.body
  (digest : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← Array.index_usize digest i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let i7 ← Array.index_usize words i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update words i6 i8
    ok (cont (iter1, a))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::digest]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.digest_loop
  (iter : core.ops.range.Range Std.Usize) (digest : Array Std.U8 32#usize)
  (words : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, words1) => hash.Text.digest_loop.body digest iter1 words1)
    (iter, words)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::digest]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.digest
  (self : hash.Text) (digest : Array Std.U8 32#usize) : Result hash.Text := do
  let words := Array.repeat 4#usize 0#u64
  let words1 ←
    hash.Text.digest_loop { start := 0#usize, «end» := 32#usize } digest words
  let s ← lift (Array.to_slice words1)
  hash.Text.decimal self s

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::first]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.first_loop0.body
  (a : Array (Array Std.Usize 2#usize) 9#usize)
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← hash.Text.separate self i
    let s ← lift (Array.to_slice (Array.make 1#usize [ 40#u8 ]))
    let self2 ← hash.Text.put self1 s
    let a1 ← Array.index_usize a i
    let i1 ← Array.index_usize a1 0#usize
    let i2 ← lift (UScalar.cast .U128 i1)
    let self3 ← hash.Text.number self2 i2
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
    let self4 ← hash.Text.put self3 s1
    let a2 ← Array.index_usize a i
    let i3 ← Array.index_usize a2 1#usize
    let i4 ← lift (UScalar.cast .U128 i3)
    let self5 ← hash.Text.number self4 i4
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ 41#u8 ]))
    let self6 ← hash.Text.put self5 s2
    ok (cont (iter1, self6))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::first]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.first_loop0
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text)
  (a : Array (Array Std.Usize 2#usize) 9#usize) :
  Result hash.Text
  := do
  loop
    (fun (iter1, self1) => hash.Text.first_loop0.body a iter1 self1)
    (iter, self)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::first]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.first_loop1.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← hash.Text.separate self i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let self2 ← hash.Text.digest self1 a
    ok (cont (iter1, self2))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::first]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.first_loop1
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result hash.Text
  := do
  loop
    (fun (iter1, self1) => hash.Text.first_loop1.body v iter1 self1)
    (iter, self)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::first]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.first
  (self : hash.Text) (first : vole.proof.First) : Result hash.Text := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let self1 ← hash.Text.put self s
  let self2 ← hash.Text.number self1 first.salt
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ 44#u8, 32#u8, 91#u8 ]))
  let self3 ← hash.Text.put self2 s1
  let self4 ←
    hash.Text.first_loop0 { start := 0#usize, «end» := 9#usize } self3
      first.layout
  let s2 ←
    lift (Array.to_slice (Array.make 4#usize [ 93#u8, 44#u8, 32#u8, 91#u8 ]))
  let self5 ← hash.Text.put self4 s2
  let i := alloc.vec.Vec.len first.commitments
  let self6 ←
    hash.Text.first_loop1 { start := 0#usize, «end» := i } self5
      first.commitments
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ 93#u8 ]))
  let self7 ← hash.Text.put self6 s3
  let s4 := alloc.vec.Vec.deref first.corrections
  let self8 ← hash.Text.strings self7 s4
  let s5 := alloc.vec.Vec.deref first.garbled
  hash.Text.strings self8 s5

/-- [rotatable_vrf::hash::first_of_key]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.first_of_key
  (seed : Std.U128) (image : Array Std.U64 5#usize) (first : vole.proof.First)
  :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ 40#u8, 49#u8, 44#u8, 32#u8 ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.public_key text seed image
  let text2 ← hash.Text.first text1 first
  let s1 ← hash.Text.finish text2
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s1
  ok a

/-- [rotatable_vrf::hash::first_of_lookup]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.first_of_lookup_loop.body
  (pairs : Slice (Array (Array Std.U64 5#usize) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (text : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done text)
  | some i =>
    let text1 ← hash.Text.separate text i
    let s ← lift (Array.to_slice (Array.make 1#usize [ 40#u8 ]))
    let text2 ← hash.Text.put text1 s
    let a ← Slice.index_usize pairs i
    let a1 ← Array.index_usize a 0#usize
    let s1 ← lift (Array.to_slice a1)
    let text3 ← hash.Text.decimal text2 s1
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
    let text4 ← hash.Text.put text3 s2
    let a2 ← Slice.index_usize pairs i
    let a3 ← Array.index_usize a2 1#usize
    let s3 ← lift (Array.to_slice a3)
    let text5 ← hash.Text.decimal text4 s3
    let s4 ← lift (Array.to_slice (Array.make 1#usize [ 41#u8 ]))
    let text6 ← hash.Text.put text5 s4
    ok (cont (iter1, text6))

/-- [rotatable_vrf::hash::first_of_lookup]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.first_of_lookup_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array (Array Std.U64 5#usize) 2#usize)) (text : hash.Text) :
  Result hash.Text
  := do
  loop
    (fun (iter1, text1) => hash.first_of_lookup_loop.body pairs iter1 text1)
    (iter, text)

/-- [rotatable_vrf::hash::first_of_lookup]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.first_of_lookup
  (seed : Std.U128) (image : Array Std.U64 5#usize)
  (pairs : Slice (Array (Array Std.U64 5#usize) 2#usize))
  (first : vole.proof.First) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 40#u8, 49#u8, 44#u8, 32#u8, 40#u8 ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.public_key text seed image
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ 44#u8, 32#u8, 91#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let i := Slice.len pairs
  let text3 ←
    hash.first_of_lookup_loop { start := 0#usize, «end» := i } pairs text2
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ 93#u8, 41#u8 ]))
  let text4 ← hash.Text.put text3 s2
  let text5 ← hash.Text.first text4 first
  let s3 ← hash.Text.finish text5
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s3
  ok a

/-- [rotatable_vrf::hash::first_of_shard]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.first_of_shard
  (seeds : Array Std.U128 2#usize)
  (images : Array (Array Std.U64 5#usize) 2#usize)
  (circuit : Array Std.U8 32#usize) (rows : Array Std.U8 32#usize)
  (first : vole.proof.First) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 40#u8, 49#u8, 44#u8, 32#u8, 40#u8, 91#u8 ]))
  let text ← hash.Text.new s
  let i ← Array.index_usize seeds 0#usize
  let a ← Array.index_usize images 0#usize
  let text1 ← hash.Text.public_key text i a
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let i1 ← Array.index_usize seeds 1#usize
  let a1 ← Array.index_usize images 1#usize
  let text3 ← hash.Text.public_key text2 i1 a1
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ 93#u8, 44#u8, 32#u8 ]))
  let text4 ← hash.Text.put text3 s2
  let text5 ← hash.Text.digest text4 circuit
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text6 ← hash.Text.put text5 s3
  let s4 ← lift (Array.to_slice rows)
  let text7 ← hash.Text.byte_string text6 s4
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ 41#u8 ]))
  let text8 ← hash.Text.put text7 s5
  let text9 ← hash.Text.first text8 first
  let s6 ← hash.Text.finish text9
  let (a2, _) ← vrf_primitives.keccak.Stream.read 32#usize s6
  ok a2

/-- [rotatable_vrf::hash::line]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.line
  (first : Array Std.U8 32#usize) (row : Std.Usize) (column : Std.Usize) :
  Result Std.U128
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 40#u8, 39#u8, 82#u8, 39#u8, 44#u8, 32#u8 ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.digest text first
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let i ← lift (UScalar.cast .U128 row)
  let text3 ← hash.Text.number text2 i
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text4 ← hash.Text.put text3 s2
  let i1 ← lift (UScalar.cast .U128 column)
  let text5 ← hash.Text.number text4 i1
  let s3 ← hash.Text.finish text5
  let (i2, _) ← hash.read_number s3
  ok i2

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::spread]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.spread_loop0_loop0.body
  (elements : Slice Std.U128) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some bit =>
    let i1 ← Slice.index_usize elements i
    let i2 ← i1 >>> bit
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (i3 &&& 1#u64)
    let i5 ← bit % 8#usize
    let i6 ← 8#usize * i5
    let i7 ← i4 <<< i6
    let i8 ← bit / 8#usize
    let i9 ← Array.index_usize words i8
    let i10 ← lift (i9 ||| i7)
    let a ← Array.update words i8 i10
    ok (cont (iter1, a))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::spread]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.spread_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (elements : Slice Std.U128)
  (i : Std.Usize) (words : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, words1) => hash.Text.spread_loop0_loop0.body elements i iter1
      words1)
    (iter, words)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::spread]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.spread_loop0.body
  (elements : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (self : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← hash.Text.separate self i
    let words := Array.repeat 16#usize 0#u64
    let words1 ←
      hash.Text.spread_loop0_loop0 { start := 0#usize, «end» := 128#usize }
        elements i words
    let s ← lift (Array.to_slice words1)
    let self2 ← hash.Text.decimal self1 s
    ok (cont (iter1, self2))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::spread]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text)
  (elements : Slice Std.U128) :
  Result hash.Text
  := do
  loop
    (fun (iter1, self1) => hash.Text.spread_loop0.body elements iter1 self1)
    (iter, self)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::spread]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.spread
  (self : hash.Text) (elements : Slice Std.U128) : Result hash.Text := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 91#u8 ]))
  let self1 ← hash.Text.put self s
  let i := Slice.len elements
  let self2 ←
    hash.Text.spread_loop0 { start := 0#usize, «end» := i } self1 elements
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 93#u8 ]))
  hash.Text.put self2 s1

/-- [rotatable_vrf::hash::second]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.second
  (first : Array Std.U8 32#usize) (slopes : Slice Std.U128)
  (intercepts : Slice Std.U128) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ 40#u8, 50#u8, 44#u8, 32#u8 ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.digest text first
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let text3 ← hash.Text.spread text2 slopes
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text4 ← hash.Text.put text3 s2
  let text5 ← hash.Text.spread text4 intercepts
  let s3 ← hash.Text.finish text5
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s3
  ok a

/-- [rotatable_vrf::hash::inner]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.inner_loop.body
  (messages : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (text : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done text)
  | some i =>
    let text1 ← hash.Text.separate text i
    let i1 ← Slice.index_usize messages i
    let text2 ← hash.Text.number text1 i1
    ok (cont (iter1, text2))

/-- [rotatable_vrf::hash::inner]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.inner_loop
  (iter : core.ops.range.Range Std.Usize) (messages : Slice Std.U128)
  (text : hash.Text) :
  Result hash.Text
  := do
  loop
    (fun (iter1, text1) => hash.inner_loop.body messages iter1 text1)
    (iter, text)

/-- [rotatable_vrf::hash::inner]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.inner
  (transcript : Array Std.U8 32#usize) (messages : Slice Std.U128) :
  Result (Std.U128 × (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        40#u8, 39#u8, 105#u8, 110#u8, 110#u8, 101#u8, 114#u8, 39#u8, 44#u8,
        32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.digest text transcript
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ 44#u8, 32#u8, 40#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let i := Slice.len messages
  let text3 ← hash.inner_loop { start := 0#usize, «end» := i } messages text2
  let i1 := Slice.len messages
  let text4 ←
    if i1 = 1#usize
    then
      do
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ 44#u8 ]))
      hash.Text.put text3 s2
    else ok text3
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ 41#u8 ]))
  let text5 ← hash.Text.put text4 s2
  let stream ← hash.Text.finish text5
  let (challenge, stream1) ← hash.read_number stream
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize stream1
  ok (challenge, a)

/-- [rotatable_vrf::hash::weight]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.weight
  (transcript : Array Std.U8 32#usize) (index : Std.Usize) :
  Result Std.U128
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        40#u8, 39#u8, 99#u8, 104#u8, 105#u8, 39#u8, 44#u8, 32#u8
        ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.digest text transcript
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let i ← lift (UScalar.cast .U128 index)
  let text3 ← hash.Text.number text2 i
  let s2 ← hash.Text.finish text3
  let (i1, _) ← hash.read_number s2
  ok i1

/-- [rotatable_vrf::hash::third]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.third
  (transcript : Array Std.U8 32#usize) (polynomial : Slice Std.U128) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ 40#u8, 51#u8, 44#u8, 32#u8 ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.digest text transcript
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let text3 ← hash.Text.spread text2 polynomial
  let s2 ← hash.Text.finish text3
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s2
  ok a

/-- [rotatable_vrf::hash::last]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.last
  (third : Array Std.U8 32#usize) (counter : Std.U32) :
  Result (Array Std.U128 2#usize)
  := do
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ 40#u8, 52#u8, 44#u8, 32#u8 ]))
  let text ← hash.Text.new s
  let text1 ← hash.Text.digest text third
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 44#u8, 32#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let i ← lift (UScalar.cast .U128 counter)
  let text3 ← hash.Text.number text2 i
  let stream ← hash.Text.finish text3
  let (challenge, stream1) ← hash.read_number stream
  let (work, _) ← hash.read_number stream1
  ok (Array.make 2#usize [ challenge, work ])

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::small_numbers]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.Text.small_numbers_loop.body
  (numbers : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← hash.Text.separate self i
    let i1 ← Slice.index_usize numbers i
    let i2 ← lift (UScalar.cast .U64 i1)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
    let self2 ← hash.Text.decimal self1 s
    ok (cont (iter1, self2))

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::small_numbers]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.Text.small_numbers_loop
  (iter : core.ops.range.Range Std.Usize) (self : hash.Text)
  (numbers : Slice Std.U32) :
  Result hash.Text
  := do
  loop
    (fun (iter1, self1) => hash.Text.small_numbers_loop.body numbers iter1
      self1)
    (iter, self)

/-- [rotatable_vrf::hash::{rotatable_vrf::hash::Text}::small_numbers]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.Text.small_numbers
  (self : hash.Text) (numbers : Slice Std.U32) : Result hash.Text := do
  let i := Slice.len numbers
  hash.Text.small_numbers_loop { start := 0#usize, «end» := i } self numbers

/-- [rotatable_vrf::hash::circuit]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.circuit_loop.body
  (nodes : Slice (Array Std.U32 4#usize))
  (iter : core.ops.range.Range Std.Usize) (text : hash.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Text) hash.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done text)
  | some i =>
    let text1 ← hash.Text.separate text i
    let s ← lift (Array.to_slice (Array.make 1#usize [ 40#u8 ]))
    let text2 ← hash.Text.put text1 s
    let a ← Slice.index_usize nodes i
    let s1 ← lift (Array.to_slice a)
    let text3 ← hash.Text.small_numbers text2 s1
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ 41#u8 ]))
    let text4 ← hash.Text.put text3 s2
    ok (cont (iter1, text4))

/-- [rotatable_vrf::hash::circuit]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.circuit_loop
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U32 4#usize)) (text : hash.Text) :
  Result hash.Text
  := do
  loop
    (fun (iter1, text1) => hash.circuit_loop.body nodes iter1 text1)
    (iter, text)

/-- [rotatable_vrf::hash::circuit]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.circuit
  (nodes : Slice (Array Std.U32 4#usize)) (outputs : Slice Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 40#u8, 91#u8 ]))
  let text ← hash.Text.new s
  let i := Slice.len nodes
  let text1 ← hash.circuit_loop { start := 0#usize, «end» := i } nodes text
  let s1 ←
    lift (Array.to_slice (Array.make 4#usize [ 93#u8, 44#u8, 32#u8, 91#u8 ]))
  let text2 ← hash.Text.put text1 s1
  let text3 ← hash.Text.small_numbers text2 outputs
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ 93#u8 ]))
  let text4 ← hash.Text.put text3 s2
  let s3 ← hash.Text.finish text4
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s3
  ok a

/-- [rotatable_vrf::hash::rows]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.rows_loop0_loop0.body
  (rows : Slice (Array Std.U64 10#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 80#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    80#usize)) (Array Std.U8 80#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some j =>
    let i1 ← j / 8#usize
    let a ← Slice.index_usize rows i
    let i2 ← Array.index_usize a i1
    let i3 ← j % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let a1 ← Array.update bytes j i6
    ok (cont (iter1, a1))

/-- [rotatable_vrf::hash::rows]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array Std.U64 10#usize)) (i : Std.Usize)
  (bytes : Array Std.U8 80#usize) :
  Result (Array Std.U8 80#usize)
  := do
  loop
    (fun (iter1, bytes1) => hash.rows_loop0_loop0.body rows i iter1 bytes1)
    (iter, bytes)

/-- [rotatable_vrf::hash::rows]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop_body]
def _root_.rotatable_hash.hash.rows_loop0.body
  (rows : Slice (Array Std.U64 10#usize))
  (iter : core.ops.range.Range Std.Usize) (xof : vrf_primitives.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vrf_primitives.keccak.Xof) vrf_primitives.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xof)
  | some i =>
    let bytes := Array.repeat 80#usize 0#u8
    let bytes1 ←
      hash.rows_loop0_loop0 { start := 0#usize, «end» := 80#usize } rows i
        bytes
    let s ← lift (Array.to_slice bytes1)
    let xof1 ← vrf_primitives.keccak.Xof.absorb xof s
    ok (cont (iter1, xof1))

/-- [rotatable_vrf::hash::rows]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
@[rust_loop]
def _root_.rotatable_hash.hash.rows_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array Std.U64 10#usize)) (xof : vrf_primitives.keccak.Xof) :
  Result vrf_primitives.keccak.Xof
  := do
  loop
    (fun (iter1, xof1) => hash.rows_loop0.body rows iter1 xof1)
    (iter, xof)

/-- [rotatable_vrf::hash::rows]:
    Source: 'designs/d-sys-transparency/rust/src/hash.rs' -/
def _root_.rotatable_hash.hash.rows
  (rows : Slice (Array Std.U64 10#usize)) :
  Result (Array Std.U8 32#usize)
  := do
  let xof ← vrf_primitives.keccak.Xof.shake128
  let i := Slice.len rows
  let xof1 ← hash.rows_loop0 { start := 0#usize, «end» := i } rows xof
  let s ← vrf_primitives.keccak.Xof.finish xof1
  let (a, _) ← vrf_primitives.keccak.Stream.read 32#usize s
  ok a

end rotatable_hash
