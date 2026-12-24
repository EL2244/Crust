-- Written by lean/ties/translate.py from the crate vrf-primitives. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Primitives.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace vrf_primitives

/-- [vrf_primitives::keccak::RC]
    Source: 'code/primitives/src/keccak.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.keccak.RC : Array Std.U64 24#usize :=
  Array.make 24#usize [
    1#u64, 32898#u64, 9223372036854808714#u64, 9223372039002292224#u64,
    32907#u64, 2147483649#u64, 9223372039002292353#u64,
    9223372036854808585#u64, 138#u64, 136#u64, 2147516425#u64, 2147483658#u64,
    2147516555#u64, 9223372036854775947#u64, 9223372036854808713#u64,
    9223372036854808579#u64, 9223372036854808578#u64, 9223372036854775936#u64,
    32778#u64, 9223372039002259466#u64, 9223372039002292353#u64,
    9223372036854808704#u64, 2147483649#u64, 9223372039002292232#u64
    ]

/-- [vrf_primitives::keccak::RHO]
    Source: 'code/primitives/src/keccak.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.keccak.RHO : Array Std.U32 25#usize :=
  Array.make 25#usize [
    0#u32, 1#u32, 62#u32, 28#u32, 27#u32, 36#u32, 44#u32, 6#u32, 55#u32,
    20#u32, 3#u32, 10#u32, 43#u32, 25#u32, 39#u32, 41#u32, 45#u32, 15#u32,
    21#u32, 8#u32, 18#u32, 2#u32, 61#u32, 56#u32, 14#u32
    ]

/-- [vrf_primitives::keccak::keccak_row]: loop body 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak.keccak_row_loop0.body
  (a : Array Std.U64 25#usize) (d : Array Std.U64 5#usize) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some x =>
    let i ← 3#usize * y
    let i1 ← x + i
    let «from» ← i1 % 5#usize
    let i2 ← 5#usize * x
    let i3 ← «from» + i2
    let i4 ← Array.index_usize a i3
    let i5 ← Array.index_usize d «from»
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← 5#usize * x
    let i8 ← «from» + i7
    let i9 ← Array.index_usize keccak.RHO i8
    let i10 ← lift (core.num.U64.rotate_left i6 i9)
    let a1 ← Array.update b x i10
    ok (cont (iter1, a1))

/-- [vrf_primitives::keccak::keccak_row]: loop 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak.keccak_row_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (d : Array Std.U64 5#usize) (y : Std.Usize) (b : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, b1) => keccak.keccak_row_loop0.body a d y iter1 b1)
    (iter, b)

/-- [vrf_primitives::keccak::keccak_row]: loop body 1:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak.keccak_row_loop1.body
  (y : Std.Usize) (b : Array Std.U64 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Array.index_usize b x
    let i1 ← x + 1#usize
    let i2 ← i1 % 5#usize
    let i3 ← Array.index_usize b i2
    let i4 ← lift (~~~ i3)
    let i5 ← x + 2#usize
    let i6 ← i5 % 5#usize
    let i7 ← Array.index_usize b i6
    let i8 ← lift (i4 &&& i7)
    let i9 ← 5#usize * y
    let i10 ← x + i9
    let i11 ← lift (i ^^^ i8)
    let a ← Array.update out i10 i11
    ok (cont (iter1, a))

/-- [vrf_primitives::keccak::keccak_row]: loop 1:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak.keccak_row_loop1
  (iter : core.ops.range.Range Std.Usize) (y : Std.Usize)
  (out : Array Std.U64 25#usize) (b : Array Std.U64 5#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, out1) => keccak.keccak_row_loop1.body y b iter1 out1)
    (iter, out)

/-- [vrf_primitives::keccak::keccak_row]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.keccak_row
  (a : Array Std.U64 25#usize) (d : Array Std.U64 5#usize) (y : Std.Usize)
  (out : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  let b := Array.repeat 5#usize 0#u64
  let b1 ←
    keccak.keccak_row_loop0 { start := 0#usize, «end» := 5#usize } a d y b
  keccak.keccak_row_loop1 { start := 0#usize, «end» := 5#usize } y out b1

/-- [vrf_primitives::keccak::keccak_round]: loop body 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak.keccak_round_loop0.body
  (a : Array Std.U64 25#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some x =>
    let i ← Array.index_usize a x
    let i1 ← x + 5#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (i ^^^ i2)
    let i4 ← x + 10#usize
    let i5 ← Array.index_usize a i4
    let i6 ← lift (i3 ^^^ i5)
    let i7 ← x + 15#usize
    let i8 ← Array.index_usize a i7
    let i9 ← lift (i6 ^^^ i8)
    let i10 ← x + 20#usize
    let i11 ← Array.index_usize a i10
    let i12 ← lift (i9 ^^^ i11)
    let a1 ← Array.update c x i12
    ok (cont (iter1, a1))

/-- [vrf_primitives::keccak::keccak_round]: loop 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak.keccak_round_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (c : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, c1) => keccak.keccak_round_loop0.body a iter1 c1)
    (iter, c)

/-- [vrf_primitives::keccak::keccak_round]: loop body 1:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak.keccak_round_loop1.body
  (c : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (d : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some x =>
    let i ← x + 4#usize
    let i1 ← i % 5#usize
    let i2 ← Array.index_usize c i1
    let i3 ← x + 1#usize
    let i4 ← i3 % 5#usize
    let i5 ← Array.index_usize c i4
    let i6 ← lift (core.num.U64.rotate_left i5 1#u32)
    let i7 ← lift (i2 ^^^ i6)
    let a ← Array.update d x i7
    ok (cont (iter1, a))

/-- [vrf_primitives::keccak::keccak_round]: loop 1:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak.keccak_round_loop1
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U64 5#usize)
  (d : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, d1) => keccak.keccak_round_loop1.body c iter1 d1)
    (iter, d)

/-- [vrf_primitives::keccak::keccak_round]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.keccak_round
  (a : Array Std.U64 25#usize) (rc : Std.U64) (out : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  let c := Array.repeat 5#usize 0#u64
  let c1 ← keccak.keccak_round_loop0 { start := 0#usize, «end» := 5#usize } a c
  let d := Array.repeat 5#usize 0#u64
  let d1 ←
    keccak.keccak_round_loop1 { start := 0#usize, «end» := 5#usize } c1 d
  let out1 ← keccak.keccak_row a d1 0#usize out
  let out2 ← keccak.keccak_row a d1 1#usize out1
  let out3 ← keccak.keccak_row a d1 2#usize out2
  let out4 ← keccak.keccak_row a d1 3#usize out3
  let out5 ← keccak.keccak_row a d1 4#usize out4
  let i ← Array.index_usize out5 0#usize
  let i1 ← lift (i ^^^ rc)
  Array.update out5 0#usize i1

/-- [vrf_primitives::keccak::keccak_f]: loop body 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak.keccak_f_loop.body
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (e : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize) × (Array Std.U64 25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize keccak.RC i1
    let e1 ← keccak.keccak_round a i2 e
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize keccak.RC i4
    let a1 ← keccak.keccak_round e1 i5 a
    ok (cont (iter1, a1, e1))

/-- [vrf_primitives::keccak::keccak_f]: loop 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak.keccak_f_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (e : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, a1, e1) => keccak.keccak_f_loop.body iter1 a1 e1)
    (iter, a, e)

/-- [vrf_primitives::keccak::keccak_f]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.keccak_f
  (a : Array Std.U64 25#usize) : Result (Array Std.U64 25#usize) := do
  let e := Array.repeat 25#usize 0#u64
  keccak.keccak_f_loop { start := 0#usize, «end» := 12#usize } a e

/-- [vrf_primitives::keccak::load]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.load (data : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let i ← «at» + 8#usize
  let b ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) data { start := «at», «end» := i }
  let i1 ← Slice.index_usize b 0#usize
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← Slice.index_usize b 1#usize
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← i4 <<< 8#i32
  let i6 ← lift (i2 ||| i5)
  let i7 ← Slice.index_usize b 2#usize
  let i8 ← lift (UScalar.cast .U64 i7)
  let i9 ← i8 <<< 16#i32
  let i10 ← lift (i6 ||| i9)
  let i11 ← Slice.index_usize b 3#usize
  let i12 ← lift (UScalar.cast .U64 i11)
  let i13 ← i12 <<< 24#i32
  let i14 ← lift (i10 ||| i13)
  let i15 ← Slice.index_usize b 4#usize
  let i16 ← lift (UScalar.cast .U64 i15)
  let i17 ← i16 <<< 32#i32
  let i18 ← lift (i14 ||| i17)
  let i19 ← Slice.index_usize b 5#usize
  let i20 ← lift (UScalar.cast .U64 i19)
  let i21 ← i20 <<< 40#i32
  let i22 ← lift (i18 ||| i21)
  let i23 ← Slice.index_usize b 6#usize
  let i24 ← lift (UScalar.cast .U64 i23)
  let i25 ← i24 <<< 48#i32
  let i26 ← lift (i22 ||| i25)
  let i27 ← Slice.index_usize b 7#usize
  let i28 ← lift (UScalar.cast .U64 i27)
  let i29 ← i28 <<< 56#i32
  ok (i26 ||| i29)

/-- [vrf_primitives::keccak::store]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.store
  (out : Slice Std.U8) («at» : Std.Usize) (lane : Std.U64) :
  Result (Slice Std.U8)
  := do
  let i ← «at» + 8#usize
  let (b, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
      { start := «at», «end» := i }
  let i1 ← lift (UScalar.cast .U8 lane)
  let b1 ← Slice.update b 0#usize i1
  let i2 ← lane >>> 8#i32
  let i3 ← lift (UScalar.cast .U8 i2)
  let b2 ← Slice.update b1 1#usize i3
  let i4 ← lane >>> 16#i32
  let i5 ← lift (UScalar.cast .U8 i4)
  let b3 ← Slice.update b2 2#usize i5
  let i6 ← lane >>> 24#i32
  let i7 ← lift (UScalar.cast .U8 i6)
  let b4 ← Slice.update b3 3#usize i7
  let i8 ← lane >>> 32#i32
  let i9 ← lift (UScalar.cast .U8 i8)
  let b5 ← Slice.update b4 4#usize i9
  let i10 ← lane >>> 40#i32
  let i11 ← lift (UScalar.cast .U8 i10)
  let b6 ← Slice.update b5 5#usize i11
  let i12 ← lane >>> 48#i32
  let i13 ← lift (UScalar.cast .U8 i12)
  let b7 ← Slice.update b6 6#usize i13
  let i14 ← lane >>> 56#i32
  let i15 ← lift (UScalar.cast .U8 i14)
  let b8 ← Slice.update b7 7#usize i15
  ok (index_mut_back b8)

/-- [vrf_primitives::keccak::{impl core::clone::Clone for vrf_primitives::keccak::Xof}::clone]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Xof.Insts.CoreCloneClone.clone
  (self : keccak.Xof) : Result keccak.Xof := do
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.state
  let i ← lift (core.clone.impls.CloneUsize.clone self.rate)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.pos)
  ok { state := a, rate := i, pos := i1 }

/-- Trait implementation: [vrf_primitives::keccak::{impl core::clone::Clone for vrf_primitives::keccak::Xof}]
    Source: 'code/primitives/src/keccak.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak.Xof.Insts.CoreCloneClone : core.clone.Clone keccak.Xof := {
  clone := keccak.Xof.Insts.CoreCloneClone.clone
}

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::shake128]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Xof.shake128 : Result keccak.Xof := do
  let a := Array.repeat 25#usize 0#u64
  ok { state := a, rate := 168#usize, pos := 0#usize }

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::shake256]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Xof.shake256 : Result keccak.Xof := do
  let a := Array.repeat 25#usize 0#u64
  ok { state := a, rate := 136#usize, pos := 0#usize }

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::xor]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Xof.xor
  (self : keccak.Xof) («at» : Std.Usize) (byte : Std.U8) :
  Result keccak.Xof
  := do
  let i ← lift (UScalar.cast .U64 byte)
  let i1 ← «at» % 8#usize
  let i2 ← 8#usize * i1
  let i3 ← i <<< i2
  let i4 ← «at» / 8#usize
  let i5 ← Array.index_usize self.state i4
  let i6 ← lift (i5 ^^^ i3)
  let a ← Array.update self.state i4 i6
  ok { self with state := a }

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::absorb]: loop body 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak.Xof.absorb_loop.body
  (data : Slice Std.U8) (self : keccak.Xof) («at» : Std.Usize) :
  Result (ControlFlow (keccak.Xof × Std.Usize) keccak.Xof)
  := do
  let i := Slice.len data
  if «at» < i
  then
    let i1 ← self.pos % 8#usize
    let (a, i2, i3, at1) ←
      if i1 = 0#usize
      then
        do
        let i4 := Slice.len data
        let i5 ← i4 - «at»
        if i5 >= 8#usize
        then
          let i6 ← keccak.load data «at»
          let i7 ← self.pos / 8#usize
          let i8 ← Array.index_usize self.state i7
          let i9 ← lift (i8 ^^^ i6)
          let a1 ← Array.update self.state i7 i9
          let at2 ← «at» + 8#usize
          let i10 ← self.pos + 8#usize
          ok (a1, self.rate, i10, at2)
        else
          let i6 ← Slice.index_usize data «at»
          let self1 ← keccak.Xof.xor self self.pos i6
          let at2 ← «at» + 1#usize
          let i7 ← self1.pos + 1#usize
          ok (self1.state, self1.rate, i7, at2)
      else
        do
        let i4 ← Slice.index_usize data «at»
        let self1 ← keccak.Xof.xor self self.pos i4
        let at2 ← «at» + 1#usize
        let i5 ← self1.pos + 1#usize
        ok (self1.state, self1.rate, i5, at2)
    if i3 = i2
    then
      let a1 ← keccak.keccak_f a
      ok (cont ({ state := a1, rate := i2, pos := 0#usize }, at1))
    else ok (cont ({ state := a, rate := i2, pos := i3 }, at1))
  else ok (done self)

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::absorb]: loop 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak.Xof.absorb_loop
  (self : keccak.Xof) (data : Slice Std.U8) («at» : Std.Usize) :
  Result keccak.Xof
  := do
  loop
    (fun (self1, at1) => keccak.Xof.absorb_loop.body data self1 at1)
    (self, «at»)

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::absorb]:
    Source: 'code/primitives/src/keccak.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak.Xof.absorb
  (self : keccak.Xof) (data : Slice Std.U8) : Result keccak.Xof := do
  keccak.Xof.absorb_loop self data 0#usize

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::with]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Xof.with
  (self : keccak.Xof) (data : Slice Std.U8) : Result keccak.Xof := do
  keccak.Xof.absorb self data

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Xof}::finish]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Xof.finish (self : keccak.Xof) : Result keccak.Stream := do
  let self1 ← keccak.Xof.xor self self.pos 31#u8
  let i ← self1.rate - 1#usize
  let self2 ← keccak.Xof.xor self1 i 128#u8
  let a ← keccak.keccak_f self2.state
  ok { state := a, rate := self2.rate, pos := 0#usize }

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Stream}::byte]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Stream.byte
  (self : keccak.Stream) : Result (Std.U8 × keccak.Stream) := do
  let (a, i) ←
    if self.pos = self.rate
    then do
         let a1 ← keccak.keccak_f self.state
         ok (a1, 0#usize)
    else ok (self.state, self.pos)
  let i1 ← i / 8#usize
  let i2 ← Array.index_usize a i1
  let i3 ← i % 8#usize
  let i4 ← 8#usize * i3
  let i5 ← i2 >>> i4
  let byte ← lift (UScalar.cast .U8 i5)
  let i6 ← i + 1#usize
  ok (byte, { self with state := a, pos := i6 })

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Stream}::squeeze]: loop body 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop_body]
def _root_.vrf_primitives.keccak.Stream.squeeze_loop.body
  (self : keccak.Stream) (out : Slice Std.U8) («at» : Std.Usize) :
  Result (ControlFlow (keccak.Stream × (Slice Std.U8) × Std.Usize)
    (keccak.Stream × (Slice Std.U8)))
  := do
  let i := Slice.len out
  if «at» < i
  then
    let (a, i1) ←
      if self.pos = self.rate
      then do
           let a1 ← keccak.keccak_f self.state
           ok (a1, 0#usize)
      else ok (self.state, self.pos)
    let i2 ← i1 % 8#usize
    if i2 = 0#usize
    then
      let i3 := Slice.len out
      let i4 ← i3 - «at»
      if i4 >= 8#usize
      then
        let i5 ← i1 / 8#usize
        let i6 ← Array.index_usize a i5
        let out1 ← keccak.store out «at» i6
        let at1 ← «at» + 8#usize
        let i7 ← i1 + 8#usize
        ok (cont ({ self with state := a, pos := i7 }, out1, at1))
      else
        let i5 ← i1 / 8#usize
        let i6 ← Array.index_usize a i5
        let i7 ← i1 % 8#usize
        let i8 ← 8#usize * i7
        let i9 ← i6 >>> i8
        let i10 ← lift (UScalar.cast .U8 i9)
        let s ← Slice.update out «at» i10
        let at1 ← «at» + 1#usize
        let i11 ← i1 + 1#usize
        ok (cont ({ self with state := a, pos := i11 }, s, at1))
    else
      let i3 ← i1 / 8#usize
      let i4 ← Array.index_usize a i3
      let i5 ← i1 % 8#usize
      let i6 ← 8#usize * i5
      let i7 ← i4 >>> i6
      let i8 ← lift (UScalar.cast .U8 i7)
      let s ← Slice.update out «at» i8
      let at1 ← «at» + 1#usize
      let i9 ← i1 + 1#usize
      ok (cont ({ self with state := a, pos := i9 }, s, at1))
  else ok (done (self, out))

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Stream}::squeeze]: loop 0:
    Source: 'code/primitives/src/keccak.rs' -/
@[rust_loop]
def _root_.vrf_primitives.keccak.Stream.squeeze_loop
  (self : keccak.Stream) (out : Slice Std.U8) («at» : Std.Usize) :
  Result (keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (self1, out1, at1) => keccak.Stream.squeeze_loop.body self1 out1 at1)
    (self, out, «at»)

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Stream}::squeeze]:
    Source: 'code/primitives/src/keccak.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak.Stream.squeeze
  (self : keccak.Stream) (out : Slice Std.U8) :
  Result (keccak.Stream × (Slice Std.U8))
  := do
  keccak.Stream.squeeze_loop self out 0#usize

/-- [vrf_primitives::keccak::{vrf_primitives::keccak::Stream}::read]:
    Source: 'code/primitives/src/keccak.rs' -/
def _root_.vrf_primitives.keccak.Stream.read
  (N : Std.Usize) (self : keccak.Stream) :
  Result ((Array Std.U8 N) × keccak.Stream)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (self1, s1) ← keccak.Stream.squeeze self s
  let out1 := to_slice_mut_back s1
  ok (out1, self1)

end vrf_primitives
