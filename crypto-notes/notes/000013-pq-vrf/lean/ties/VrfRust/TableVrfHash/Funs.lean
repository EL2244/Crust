-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrfHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf_hash

/-- [table_vrf::hash::SALT]
    Source: 'designs/d-hash/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.hash.SALT : Std.U32 := 1#u32

/-- [table_vrf::hash::SECRET]
    Source: 'designs/d-hash/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.hash.SECRET : Std.U32 := 2#u32

/-- [table_vrf::hash::STEP]
    Source: 'designs/d-hash/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.hash.STEP : Std.U32 := 3#u32

/-- [table_vrf::hash::LEAF]
    Source: 'designs/d-hash/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.hash.LEAF : Std.U32 := 4#u32

/-- [table_vrf::hash::PARENT]
    Source: 'designs/d-hash/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.hash.PARENT : Std.U32 := 5#u32

/-- [table_vrf::hash::OUTPUT]
    Source: 'designs/d-hash/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.hash.OUTPUT : Std.U32 := 6#u32

/-- [table_vrf::hash::DRAW_BYTES]
    Source: 'designs/d-hash/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.hash.DRAW_BYTES : Std.U64 := 84#u64

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::push]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.Sha256.push
  {W : Type} (WordInst : sha256.Word W) (self : sha256.Sha256 W) (word : W) :
  Result (sha256.Sha256 W)
  := do
  let i ← self.words_absorbed % 16#u64
  let filled ← lift (UScalar.cast .Usize i)
  let (_, index_mut_back) ← Array.index_mut_usize self.block filled
  let i1 ← self.words_absorbed + 1#u64
  if filled = 15#usize
  then
    let a := index_mut_back word
    let a1 ← WordInst.compress self.state a
    ok { state := a1, block := a, words_absorbed := i1 }
  else
    let a := index_mut_back word
    ok { self with block := a, words_absorbed := i1 }

/-- [table_vrf::sha256::INITIAL_STATE]
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf_hash.sha256.INITIAL_STATE : Array Std.U32 8#usize :=
  Array.make 8#usize [
    1779033703#u32, 3144134277#u32, 1013904242#u32, 2773480762#u32,
    1359893119#u32, 2600822924#u32, 528734635#u32, 1541459225#u32
    ]

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::new]: loop body 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.Sha256.new_loop.body
  {W : Type} (WordInst : sha256.Word W) (iter : core.ops.range.Range Std.Usize)
  (state : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 8#usize))
    (Array W 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let i1 ← Array.index_usize sha256.INITIAL_STATE i
    let t ← WordInst.splat i1
    let a ← Array.update state i t
    ok (cont (iter1, a))

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::new]: loop 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.Sha256.new_loop
  {W : Type} (WordInst : sha256.Word W) (iter : core.ops.range.Range Std.Usize)
  (state : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, state1) => sha256.Sha256.new_loop.body WordInst iter1 state1)
    (iter, state)

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::new]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.Sha256.new
  {W : Type} (WordInst : sha256.Word W) : Result (sha256.Sha256 W) := do
  let zero ← WordInst.splat 0#u32
  let state := Array.repeat 8#usize zero
  let state1 ←
    sha256.Sha256.new_loop WordInst { start := 0#usize, «end» := 8#usize }
      state
  let a := Array.repeat 16#usize zero
  ok { state := state1, block := a, words_absorbed := 0#u64 }

/-- [table_vrf::hash::begin]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.begin
  {W : Type} (sha256WordInst : sha256.Word W) (label : Std.U32) :
  Result (sha256.Sha256 W)
  := do
  let hasher ← sha256.Sha256.new sha256WordInst
  let t ← sha256WordInst.splat label
  sha256.Sha256.push sha256WordInst hasher t

/-- [table_vrf::hash::first_half]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.first_half
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (words : Array W 8#usize) :
  Result (Array W 4#usize)
  := do
  let t ← Array.index_usize words 0#usize
  let t1 ← Array.index_usize words 1#usize
  let t2 ← Array.index_usize words 2#usize
  let t3 ← Array.index_usize words 3#usize
  ok (Array.make 4#usize [ t, t1, t2, t3 ])

/-- [table_vrf::sha256::split_u64]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.split_u64 (value : Std.U64) : Result (Array Std.U32 2#usize) := do
  let i ← value >>> 32#i32
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← lift (UScalar.cast .U32 value)
  ok (Array.make 2#usize [ i1, i2 ])

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::absorb_shared]: loop body 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.Sha256.absorb_shared_loop.body
  {W : Type} (WordInst : sha256.Word W) (words : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : sha256.Sha256 W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (sha256.Sha256 W))
    (sha256.Sha256 W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize words i
    let t ← WordInst.splat i1
    let self1 ← sha256.Sha256.push WordInst self t
    ok (cont (iter1, self1))

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::absorb_shared]: loop 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.Sha256.absorb_shared_loop
  {W : Type} (WordInst : sha256.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : sha256.Sha256 W) (words : Slice Std.U32) :
  Result (sha256.Sha256 W)
  := do
  loop
    (fun (iter1, self1) => sha256.Sha256.absorb_shared_loop.body WordInst words
      iter1 self1)
    (iter, self)

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::absorb_shared]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.Sha256.absorb_shared
  {W : Type} (WordInst : sha256.Word W) (self : sha256.Sha256 W)
  (words : Slice Std.U32) :
  Result (sha256.Sha256 W)
  := do
  let i := Slice.len words
  sha256.Sha256.absorb_shared_loop WordInst { start := 0#usize, «end» := i }
    self words

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::close]: loop body 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.Sha256.close_loop.body
  {W : Type} (WordInst : sha256.Word W) (iter : core.ops.range.Range Std.U64)
  (self : sha256.Sha256 W) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × (sha256.Sha256 W))
    (sha256.Sha256 W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done self)
  | some _ =>
    let t ← WordInst.splat 0#u32
    let self1 ← sha256.Sha256.push WordInst self t
    ok (cont (iter1, self1))

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::close]: loop 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.Sha256.close_loop
  {W : Type} (WordInst : sha256.Word W) (iter : core.ops.range.Range Std.U64)
  (self : sha256.Sha256 W) :
  Result (sha256.Sha256 W)
  := do
  loop
    (fun (iter1, self1) => sha256.Sha256.close_loop.body WordInst iter1 self1)
    (iter, self)

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::close]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.Sha256.close
  {W : Type} (WordInst : sha256.Word W) (self : sha256.Sha256 W)
  (bits : Std.U64) :
  Result (Array W 8#usize)
  := do
  let i ← self.words_absorbed % 16#u64
  let i1 ← 30#u64 - i
  let zeros ← i1 % 16#u64
  let self1 ←
    sha256.Sha256.close_loop WordInst { start := 0#u64, «end» := zeros } self
  let a ← sha256.split_u64 bits
  let s ← lift (Array.to_slice a)
  let self2 ← sha256.Sha256.absorb_shared WordInst self1 s
  ok self2.state

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::finish]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.Sha256.finish
  {W : Type} (WordInst : sha256.Word W) (self : sha256.Sha256 W) :
  Result (Array W 8#usize)
  := do
  let bits ← lift (core.num.U64.wrapping_mul self.words_absorbed 32#u64)
  let t ← WordInst.splat 2147483648#u32
  let self1 ← sha256.Sha256.push WordInst self t
  sha256.Sha256.close WordInst self1 bits

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::absorb]: loop body 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.Sha256.absorb_loop.body
  {W : Type} (WordInst : sha256.Word W) (words : Slice W)
  (iter : core.ops.range.Range Std.Usize) (self : sha256.Sha256 W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (sha256.Sha256 W))
    (sha256.Sha256 W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let t ← Slice.index_usize words i
    let self1 ← sha256.Sha256.push WordInst self t
    ok (cont (iter1, self1))

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::absorb]: loop 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.Sha256.absorb_loop
  {W : Type} (WordInst : sha256.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : sha256.Sha256 W) (words : Slice W) :
  Result (sha256.Sha256 W)
  := do
  loop
    (fun (iter1, self1) => sha256.Sha256.absorb_loop.body WordInst words iter1
      self1)
    (iter, self)

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::absorb]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.Sha256.absorb
  {W : Type} (WordInst : sha256.Word W) (self : sha256.Sha256 W)
  (words : Slice W) :
  Result (sha256.Sha256 W)
  := do
  let i := Slice.len words
  sha256.Sha256.absorb_loop WordInst { start := 0#usize, «end» := i } self
    words

/-- [table_vrf::sha256::compress::ROUND_CONSTANTS]
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf_hash.sha256.compress.ROUND_CONSTANTS : Array Std.U32 64#usize :=
  Array.make 64#usize [
    1116352408#u32, 1899447441#u32, 3049323471#u32, 3921009573#u32,
    961987163#u32, 1508970993#u32, 2453635748#u32, 2870763221#u32,
    3624381080#u32, 310598401#u32, 607225278#u32, 1426881987#u32,
    1925078388#u32, 2162078206#u32, 2614888103#u32, 3248222580#u32,
    3835390401#u32, 4022224774#u32, 264347078#u32, 604807628#u32,
    770255983#u32, 1249150122#u32, 1555081692#u32, 1996064986#u32,
    2554220882#u32, 2821834349#u32, 2952996808#u32, 3210313671#u32,
    3336571891#u32, 3584528711#u32, 113926993#u32, 338241895#u32,
    666307205#u32, 773529912#u32, 1294757372#u32, 1396182291#u32,
    1695183700#u32, 1986661051#u32, 2177026350#u32, 2456956037#u32,
    2730485921#u32, 2820302411#u32, 3259730800#u32, 3345764771#u32,
    3516065817#u32, 3600352804#u32, 4094571909#u32, 275423344#u32,
    430227734#u32, 506948616#u32, 659060556#u32, 883997877#u32, 958139571#u32,
    1322822218#u32, 1537002063#u32, 1747873779#u32, 1955562222#u32,
    2024104815#u32, 2227730452#u32, 2361852424#u32, 2428436474#u32,
    2756734187#u32, 3204031479#u32, 3329325298#u32
    ]

/-- [table_vrf::sha256::compress::round]:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
def _root_.table_vrf_hash.sha256.compress.round
  («variables» : Array Std.U32 8#usize) (w : Array Std.U32 16#usize)
  (t : Std.Usize) :
  Result ((Array Std.U32 8#usize) × (Array Std.U32 16#usize))
  := do
  let w1 ←
    if t >= 16#usize
    then
      do
      let i ← t - 15#usize
      let i1 ← i % 16#usize
      let x ← Array.index_usize w i1
      let i2 ← t - 2#usize
      let i3 ← i2 % 16#usize
      let y ← Array.index_usize w i3
      let i4 ← lift (core.num.U32.rotate_right x 7#u32)
      let i5 ← lift (core.num.U32.rotate_right x 18#u32)
      let i6 ← lift (i4 ^^^ i5)
      let i7 ← x >>> 3#i32
      let sigma0 ← lift (i6 ^^^ i7)
      let i8 ← lift (core.num.U32.rotate_right y 17#u32)
      let i9 ← lift (core.num.U32.rotate_right y 19#u32)
      let i10 ← lift (i8 ^^^ i9)
      let i11 ← y >>> 10#i32
      let sigma1 ← lift (i10 ^^^ i11)
      let i12 ← t % 16#usize
      let i13 ← Array.index_usize w i12
      let i14 ← lift (core.num.U32.wrapping_add i13 sigma0)
      let i15 ← t - 7#usize
      let i16 ← i15 % 16#usize
      let i17 ← Array.index_usize w i16
      let i18 ← lift (core.num.U32.wrapping_add i14 i17)
      let i19 ← lift (core.num.U32.wrapping_add i18 sigma1)
      let i20 ← t % 16#usize
      Array.update w i20 i19
    else ok w
  let a ← Array.index_usize «variables» 0#usize
  let b ← Array.index_usize «variables» 1#usize
  let c ← Array.index_usize «variables» 2#usize
  let d ← Array.index_usize «variables» 3#usize
  let e ← Array.index_usize «variables» 4#usize
  let f ← Array.index_usize «variables» 5#usize
  let g ← Array.index_usize «variables» 6#usize
  let h ← Array.index_usize «variables» 7#usize
  let i ← lift (f ^^^ g)
  let i1 ← lift (e &&& i)
  let choice ← lift (g ^^^ i1)
  let i2 ← lift (a ^^^ b)
  let i3 ← lift (b ^^^ c)
  let i4 ← lift (i2 &&& i3)
  let majority ← lift (b ^^^ i4)
  let i5 ← lift (core.num.U32.rotate_right a 2#u32)
  let i6 ← lift (core.num.U32.rotate_right a 13#u32)
  let i7 ← lift (i5 ^^^ i6)
  let i8 ← lift (core.num.U32.rotate_right a 22#u32)
  let sum0 ← lift (i7 ^^^ i8)
  let i9 ← lift (core.num.U32.rotate_right e 6#u32)
  let i10 ← lift (core.num.U32.rotate_right e 11#u32)
  let i11 ← lift (i9 ^^^ i10)
  let i12 ← lift (core.num.U32.rotate_right e 25#u32)
  let sum1 ← lift (i11 ^^^ i12)
  let i13 ← Array.index_usize sha256.compress.ROUND_CONSTANTS t
  let i14 ← lift (core.num.U32.wrapping_add h i13)
  let i15 ← t % 16#usize
  let i16 ← Array.index_usize w1 i15
  let i17 ← lift (core.num.U32.wrapping_add i14 i16)
  let i18 ← lift (core.num.U32.wrapping_add i17 choice)
  let t1 ← lift (core.num.U32.wrapping_add i18 sum1)
  let t2 ← lift (core.num.U32.wrapping_add sum0 majority)
  let i19 ← lift (core.num.U32.wrapping_add t1 t2)
  let i20 ← lift (core.num.U32.wrapping_add d t1)
  ok (Array.make 8#usize [ i19, a, b, c, i20, e, f, g ], w1)

/-- [table_vrf::sha256::compress::single]: loop body 0:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.compress.single_loop.body
  («variables» : Array Std.U32 8#usize) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let i1 ← Array.index_usize state i
    let i2 ← Array.index_usize «variables» i
    let i3 ← lift (core.num.U32.wrapping_add i1 i2)
    let a ← Array.update state i i3
    ok (cont (iter1, a))

/-- [table_vrf::sha256::compress::single]: loop 0:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.compress.single_loop
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U32 8#usize)
  («variables» : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, state1) => sha256.compress.single_loop.body «variables» iter1
      state1)
    (iter, state)

/-- [table_vrf::sha256::compress::single]:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
def _root_.table_vrf_hash.sha256.compress.single
  (state : Array Std.U32 8#usize) (block : Array Std.U32 16#usize) :
  Result (Array Std.U32 8#usize)
  := do
  let (state1, block1) ← sha256.compress.round state block 0#usize
  let (state2, block2) ← sha256.compress.round state1 block1 1#usize
  let (state3, block3) ← sha256.compress.round state2 block2 2#usize
  let (state4, block4) ← sha256.compress.round state3 block3 3#usize
  let (state5, block5) ← sha256.compress.round state4 block4 4#usize
  let (state6, block6) ← sha256.compress.round state5 block5 5#usize
  let (state7, block7) ← sha256.compress.round state6 block6 6#usize
  let (state8, block8) ← sha256.compress.round state7 block7 7#usize
  let (state9, block9) ← sha256.compress.round state8 block8 8#usize
  let (state10, block10) ← sha256.compress.round state9 block9 9#usize
  let (state11, block11) ← sha256.compress.round state10 block10 10#usize
  let (state12, block12) ← sha256.compress.round state11 block11 11#usize
  let (state13, block13) ← sha256.compress.round state12 block12 12#usize
  let (state14, block14) ← sha256.compress.round state13 block13 13#usize
  let (state15, block15) ← sha256.compress.round state14 block14 14#usize
  let (state16, block16) ← sha256.compress.round state15 block15 15#usize
  let (state17, block17) ← sha256.compress.round state16 block16 16#usize
  let (state18, block18) ← sha256.compress.round state17 block17 17#usize
  let (state19, block19) ← sha256.compress.round state18 block18 18#usize
  let (state20, block20) ← sha256.compress.round state19 block19 19#usize
  let (state21, block21) ← sha256.compress.round state20 block20 20#usize
  let (state22, block22) ← sha256.compress.round state21 block21 21#usize
  let (state23, block23) ← sha256.compress.round state22 block22 22#usize
  let (state24, block24) ← sha256.compress.round state23 block23 23#usize
  let (state25, block25) ← sha256.compress.round state24 block24 24#usize
  let (state26, block26) ← sha256.compress.round state25 block25 25#usize
  let (state27, block27) ← sha256.compress.round state26 block26 26#usize
  let (state28, block28) ← sha256.compress.round state27 block27 27#usize
  let (state29, block29) ← sha256.compress.round state28 block28 28#usize
  let (state30, block30) ← sha256.compress.round state29 block29 29#usize
  let (state31, block31) ← sha256.compress.round state30 block30 30#usize
  let (state32, block32) ← sha256.compress.round state31 block31 31#usize
  let (state33, block33) ← sha256.compress.round state32 block32 32#usize
  let (state34, block34) ← sha256.compress.round state33 block33 33#usize
  let (state35, block35) ← sha256.compress.round state34 block34 34#usize
  let (state36, block36) ← sha256.compress.round state35 block35 35#usize
  let (state37, block37) ← sha256.compress.round state36 block36 36#usize
  let (state38, block38) ← sha256.compress.round state37 block37 37#usize
  let (state39, block39) ← sha256.compress.round state38 block38 38#usize
  let (state40, block40) ← sha256.compress.round state39 block39 39#usize
  let (state41, block41) ← sha256.compress.round state40 block40 40#usize
  let (state42, block42) ← sha256.compress.round state41 block41 41#usize
  let (state43, block43) ← sha256.compress.round state42 block42 42#usize
  let (state44, block44) ← sha256.compress.round state43 block43 43#usize
  let (state45, block45) ← sha256.compress.round state44 block44 44#usize
  let (state46, block46) ← sha256.compress.round state45 block45 45#usize
  let (state47, block47) ← sha256.compress.round state46 block46 46#usize
  let (state48, block48) ← sha256.compress.round state47 block47 47#usize
  let (state49, block49) ← sha256.compress.round state48 block48 48#usize
  let (state50, block50) ← sha256.compress.round state49 block49 49#usize
  let (state51, block51) ← sha256.compress.round state50 block50 50#usize
  let (state52, block52) ← sha256.compress.round state51 block51 51#usize
  let (state53, block53) ← sha256.compress.round state52 block52 52#usize
  let (state54, block54) ← sha256.compress.round state53 block53 53#usize
  let (state55, block55) ← sha256.compress.round state54 block54 54#usize
  let (state56, block56) ← sha256.compress.round state55 block55 55#usize
  let (state57, block57) ← sha256.compress.round state56 block56 56#usize
  let (state58, block58) ← sha256.compress.round state57 block57 57#usize
  let (state59, block59) ← sha256.compress.round state58 block58 58#usize
  let (state60, block60) ← sha256.compress.round state59 block59 59#usize
  let (state61, block61) ← sha256.compress.round state60 block60 60#usize
  let (state62, block62) ← sha256.compress.round state61 block61 61#usize
  let (state63, block63) ← sha256.compress.round state62 block62 62#usize
  let (state64, _) ← sha256.compress.round state63 block63 63#usize
  sha256.compress.single_loop { start := 0#usize, «end» := 8#usize } state
    state64

/-- [table_vrf::sha256::{impl table_vrf::sha256::Word for u32}::compress]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.U32.Insts.Table_vrfSha256Word.compress
  (state : Array Std.U32 8#usize) (block : Array Std.U32 16#usize) :
  Result (Array Std.U32 8#usize)
  := do
  sha256.compress.single state block

/-- [table_vrf::sha256::{impl table_vrf::sha256::Word for u32}::splat]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.U32.Insts.Table_vrfSha256Word.splat (word : Std.U32) : Result Std.U32 := do
  ok word

/-- Trait implementation: [table_vrf::sha256::{impl table_vrf::sha256::Word for u32}]
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[reducible]
def _root_.table_vrf_hash.U32.Insts.Table_vrfSha256Word : sha256.Word Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  splat := U32.Insts.Table_vrfSha256Word.splat
  compress := U32.Insts.Table_vrfSha256Word.compress
}

/-- [table_vrf::hash::salt]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.salt (seed : node.Node Std.U32) : Result (Array Std.U32 4#usize) := do
  let hasher ← hash.begin U32.Insts.Table_vrfSha256Word hash.SALT
  let s ← lift (Array.to_slice seed)
  let hasher1 ← sha256.Sha256.absorb U32.Insts.Table_vrfSha256Word hasher s
  let a ← sha256.Sha256.finish U32.Insts.Table_vrfSha256Word hasher1
  hash.first_half core.marker.CopyU32 a

/-- [table_vrf::hash::any_chain_end]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.any_chain_end
  {W : Type} (sha256WordInst : sha256.Word W) (seed : node.Node Std.U32)
  (chain : W) :
  Result (node.Node W)
  := do
  let hasher ← hash.begin sha256WordInst hash.SECRET
  let s ← lift (Array.to_slice seed)
  let hasher1 ← sha256.Sha256.absorb_shared sha256WordInst hasher s
  let hasher2 ← sha256.Sha256.push sha256WordInst hasher1 chain
  let a ← sha256.Sha256.finish sha256WordInst hasher2
  ok a

/-- [table_vrf::hash::chain_end]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.chain_end
  (seed : node.Node Std.U32) (chain : Std.U32) :
  Result (node.Node Std.U32)
  := do
  hash.any_chain_end U32.Insts.Table_vrfSha256Word seed chain

/-- [table_vrf::node::LANES]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[global_simps, irreducible] def _root_.table_vrf_hash.node.LANES : Std.Usize := 16#usize

/-- [table_vrf::sha256::compress::lanes]: loop body 1:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0_loop0.body
  (state : Array node.Lanes 8#usize) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (lane_state : Array Std.U32 8#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane_state)
  | some i =>
    let l ← Array.index_usize state i
    let i1 ← Array.index_usize l lane
    let a ← Array.update lane_state i i1
    ok (cont (iter1, a))

/-- [table_vrf::sha256::compress::lanes]: loop 1:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (state : Array node.Lanes 8#usize)
  (lane : Std.Usize) (lane_state : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, lane_state1) => sha256.compress.lanes_loop0_loop0.body state
      lane iter1 lane_state1)
    (iter, lane_state)

/-- [table_vrf::sha256::compress::lanes]: loop body 2:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0_loop1.body
  (block : Array node.Lanes 16#usize) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (lane_block : Array Std.U32 16#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane_block)
  | some i =>
    let l ← Array.index_usize block i
    let i1 ← Array.index_usize l lane
    let a ← Array.update lane_block i i1
    ok (cont (iter1, a))

/-- [table_vrf::sha256::compress::lanes]: loop 2:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (block : Array node.Lanes 16#usize)
  (lane : Std.Usize) (lane_block : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, lane_block1) => sha256.compress.lanes_loop0_loop1.body block
      lane iter1 lane_block1)
    (iter, lane_block)

/-- [table_vrf::sha256::compress::lanes]: loop body 3:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0_loop2.body
  (lane : Std.Usize) (lane_state : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (state : Array node.Lanes 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array node.Lanes
    8#usize)) (Array node.Lanes 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let i1 ← Array.index_usize lane_state i
    let (l, index_mut_back) ← Array.index_mut_usize state i
    let a ← Array.update l lane i1
    let a1 := index_mut_back a
    ok (cont (iter1, a1))

/-- [table_vrf::sha256::compress::lanes]: loop 3:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (state : Array node.Lanes 8#usize)
  (lane : Std.Usize) (lane_state : Array Std.U32 8#usize) :
  Result (Array node.Lanes 8#usize)
  := do
  loop
    (fun (iter1, state1) => sha256.compress.lanes_loop0_loop2.body lane
      lane_state iter1 state1)
    (iter, state)

/-- [table_vrf::sha256::compress::lanes]: loop body 0:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0.body
  (block : Array node.Lanes 16#usize) (iter : core.ops.range.Range Std.Usize)
  (state : Array node.Lanes 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array node.Lanes
    8#usize)) (Array node.Lanes 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some lane =>
    let lane_state := Array.repeat 8#usize 0#u32
    let lane_block := Array.repeat 16#usize 0#u32
    let lane_state1 ←
      sha256.compress.lanes_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        state lane lane_state
    let lane_block1 ←
      sha256.compress.lanes_loop0_loop1 { start := 0#usize, «end» := 16#usize }
        block lane lane_block
    let lane_state2 ← sha256.compress.single lane_state1 lane_block1
    let state1 ←
      sha256.compress.lanes_loop0_loop2 { start := 0#usize, «end» := 8#usize }
        state lane lane_state2
    ok (cont (iter1, state1))

/-- [table_vrf::sha256::compress::lanes]: loop 0:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.compress.lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (state : Array node.Lanes 8#usize)
  (block : Array node.Lanes 16#usize) :
  Result (Array node.Lanes 8#usize)
  := do
  loop
    (fun (iter1, state1) => sha256.compress.lanes_loop0.body block iter1
      state1)
    (iter, state)

/-- [table_vrf::sha256::compress::lanes]:
    Source: 'designs/d-hash/rust/src/sha256/compress.rs' -/
@[reducible]
def _root_.table_vrf_hash.sha256.compress.lanes
  (state : Array node.Lanes 8#usize) (block : Array node.Lanes 16#usize) :
  Result (Array node.Lanes 8#usize)
  := do
  sha256.compress.lanes_loop0 { start := 0#usize, «end» := node.LANES } state
    block

/-- [table_vrf::sha256::{impl table_vrf::sha256::Word for table_vrf::node::Lanes}::compress]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.node.Lanes.Insts.Table_vrfSha256Word.compress
  (state : Array node.Lanes 8#usize) (block : Array node.Lanes 16#usize) :
  Result (Array node.Lanes 8#usize)
  := do
  sha256.compress.lanes state block

/-- [table_vrf::sha256::{impl table_vrf::sha256::Word for table_vrf::node::Lanes}::splat]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.node.Lanes.Insts.Table_vrfSha256Word.splat
  (word : Std.U32) : Result node.Lanes := do
  let a := Array.repeat 16#usize word
  ok a

/-- [table_vrf::node::{impl core::clone::Clone for table_vrf::node::Lanes}::clone]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf_hash.node.Lanes.Insts.CoreCloneClone.clone
  (self : node.Lanes) : Result node.Lanes := do
  ok self

/-- Trait implementation: [table_vrf::node::{impl core::clone::Clone for table_vrf::node::Lanes}]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf_hash.node.Lanes.Insts.CoreCloneClone : core.clone.Clone node.Lanes := {
  clone := node.Lanes.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::node::{impl core::marker::Copy for table_vrf::node::Lanes}]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf_hash.node.Lanes.Insts.CoreMarkerCopy : core.marker.Copy node.Lanes := {
  cloneInst := node.Lanes.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::sha256::{impl table_vrf::sha256::Word for table_vrf::node::Lanes}]
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[reducible]
def _root_.table_vrf_hash.node.Lanes.Insts.Table_vrfSha256Word : sha256.Word node.Lanes := {
  coremarkerCopyInst := node.Lanes.Insts.CoreMarkerCopy
  splat := node.Lanes.Insts.Table_vrfSha256Word.splat
  compress := node.Lanes.Insts.Table_vrfSha256Word.compress
}

/-- [table_vrf::hash::chain_end_lanes]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.chain_end_lanes
  (seed : node.Node Std.U32) (chains1 : node.Lanes) :
  Result (node.Node node.Lanes)
  := do
  hash.any_chain_end node.Lanes.Insts.Table_vrfSha256Word seed chains1

/-- [table_vrf::hash::table_secret]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.table_secret
  (seed : node.Node Std.U32) (slot : Std.U32) :
  Result (Array Std.U32 4#usize)
  := do
  let n ← hash.any_chain_end U32.Insts.Table_vrfSha256Word seed slot
  hash.first_half core.marker.CopyU32 n

/-- [table_vrf::hash::table_secret_lanes]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.table_secret_lanes
  (seed : node.Node Std.U32) (slots : node.Lanes) :
  Result (Array node.Lanes 4#usize)
  := do
  let n ← hash.any_chain_end node.Lanes.Insts.Table_vrfSha256Word seed slots
  hash.first_half node.Lanes.Insts.CoreMarkerCopy n

/-- [table_vrf::hash::any_step]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.any_step
  {W : Type} (sha256WordInst : sha256.Word W) (secret : node.Node W) :
  Result (node.Node W)
  := do
  let hasher ← hash.begin sha256WordInst hash.STEP
  let s ← lift (Array.to_slice secret)
  let hasher1 ← sha256.Sha256.absorb sha256WordInst hasher s
  let a ← sha256.Sha256.finish sha256WordInst hasher1
  ok a

/-- [table_vrf::hash::step]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.step (secret : node.Node Std.U32) : Result (node.Node Std.U32) := do
  hash.any_step U32.Insts.Table_vrfSha256Word secret

/-- [table_vrf::hash::step_lanes]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.step_lanes
  (secrets : node.Node node.Lanes) : Result (node.Node node.Lanes) := do
  hash.any_step node.Lanes.Insts.Table_vrfSha256Word secrets

/-- [table_vrf::hash::any_leaf]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.any_leaf
  {W : Type} (sha256WordInst : sha256.Word W) (salt : Array Std.U32 4#usize)
  (slot : W) (secret : Array W 4#usize) :
  Result (node.Node W)
  := do
  let hasher ← hash.begin sha256WordInst hash.LEAF
  let s ← lift (Array.to_slice salt)
  let hasher1 ← sha256.Sha256.absorb_shared sha256WordInst hasher s
  let hasher2 ← sha256.Sha256.push sha256WordInst hasher1 slot
  let s1 ← lift (Array.to_slice secret)
  let hasher3 ← sha256.Sha256.absorb sha256WordInst hasher2 s1
  let a ← sha256.Sha256.finish sha256WordInst hasher3
  ok a

/-- [table_vrf::hash::leaf]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.leaf
  (salt : Array Std.U32 4#usize) (slot : Std.U32)
  (secret : Array Std.U32 4#usize) :
  Result (node.Node Std.U32)
  := do
  hash.any_leaf U32.Insts.Table_vrfSha256Word salt slot secret

/-- [table_vrf::hash::leaf_lanes]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.leaf_lanes
  (salt : Array Std.U32 4#usize) (slots : node.Lanes)
  (secrets : Array node.Lanes 4#usize) :
  Result (node.Node node.Lanes)
  := do
  hash.any_leaf node.Lanes.Insts.Table_vrfSha256Word salt slots secrets

/-- [table_vrf::hash::any_parent]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.any_parent
  {W : Type} (sha256WordInst : sha256.Word W) (left : node.Node W)
  (right : node.Node W) :
  Result (node.Node W)
  := do
  let hasher ← hash.begin sha256WordInst hash.PARENT
  let s ← lift (Array.to_slice left)
  let hasher1 ← sha256.Sha256.absorb sha256WordInst hasher s
  let s1 ← lift (Array.to_slice right)
  let hasher2 ← sha256.Sha256.absorb sha256WordInst hasher1 s1
  let a ← sha256.Sha256.finish sha256WordInst hasher2
  ok a

/-- [table_vrf::hash::parent]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.parent
  (left : node.Node Std.U32) (right : node.Node Std.U32) :
  Result (node.Node Std.U32)
  := do
  hash.any_parent U32.Insts.Table_vrfSha256Word left right

/-- [table_vrf::hash::parent_lanes]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.parent_lanes
  (left : node.Node node.Lanes) (right : node.Node node.Lanes) :
  Result (node.Node node.Lanes)
  := do
  hash.any_parent node.Lanes.Insts.Table_vrfSha256Word left right

/-- [table_vrf::node::read_word]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf_hash.node.read_word
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i ← Slice.index_usize bytes «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize bytes i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize bytes i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize bytes i5
  ok (core.num.U32.from_be_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::finish_with]: loop body 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.Sha256.finish_with_loop0.body
  {W : Type} (WordInst : sha256.Word W) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : sha256.Sha256 W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (sha256.Sha256 W))
    (sha256.Sha256 W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← 4#usize * i
    let i2 ← node.read_word bytes i1
    let t ← WordInst.splat i2
    let self1 ← sha256.Sha256.push WordInst self t
    ok (cont (iter1, self1))

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::finish_with]: loop 0:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.Sha256.finish_with_loop0
  {W : Type} (WordInst : sha256.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : sha256.Sha256 W) (bytes : Slice Std.U8) :
  Result (sha256.Sha256 W)
  := do
  loop
    (fun (iter1, self1) => sha256.Sha256.finish_with_loop0.body WordInst bytes
      iter1 self1)
    (iter, self)

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::finish_with]: loop body 1:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop_body]
def _root_.table_vrf_hash.sha256.Sha256.finish_with_loop1.body
  (bytes : Slice Std.U8) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : Array Std.U8 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    4#usize)) (Array Std.U8 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let i1 ← 4#usize * words
    let i2 ← i1 + i
    let i3 ← Slice.index_usize bytes i2
    let a ← Array.update last i i3
    ok (cont (iter1, a))

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::finish_with]: loop 1:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
@[rust_loop]
def _root_.table_vrf_hash.sha256.Sha256.finish_with_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (words : Std.Usize) (last : Array Std.U8 4#usize) :
  Result (Array Std.U8 4#usize)
  := do
  loop
    (fun (iter1, last1) => sha256.Sha256.finish_with_loop1.body bytes words
      iter1 last1)
    (iter, last)

/-- [table_vrf::sha256::{table_vrf::sha256::Sha256<W>}::finish_with]:
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
def _root_.table_vrf_hash.sha256.Sha256.finish_with
  {W : Type} (WordInst : sha256.Word W) (self : sha256.Sha256 W)
  (bytes : Slice Std.U8) :
  Result (Array W 8#usize)
  := do
  let i ← lift (core.num.U64.wrapping_mul self.words_absorbed 32#u64)
  let i1 := Slice.len bytes
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← lift (core.num.U64.wrapping_mul i2 8#u64)
  let bits ← lift (core.num.U64.wrapping_add i i3)
  let i4 := Slice.len bytes
  let words ← i4 / 4#usize
  let i5 := Slice.len bytes
  let tail ← i5 % 4#usize
  let self1 ←
    sha256.Sha256.finish_with_loop0 WordInst
      { start := 0#usize, «end» := words } self bytes
  let last := Array.repeat 4#usize 0#u8
  let last1 ←
    sha256.Sha256.finish_with_loop1 { start := 0#usize, «end» := tail } bytes
      words last
  let last2 ← Array.update last1 tail 128#u8
  let i6 ← lift (core.num.U32.from_be_bytes last2)
  let t ← WordInst.splat i6
  let self2 ← sha256.Sha256.push WordInst self1 t
  sha256.Sha256.close WordInst self2 bits

/-- [table_vrf::hash::table_output]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.table_output
  (salt : Array Std.U32 4#usize) (root : node.Node Std.U32) (slot : Std.U32)
  (secret : Array Std.U32 4#usize) (message : Slice Std.U8) :
  Result (node.Node Std.U32)
  := do
  let hasher ← hash.begin U32.Insts.Table_vrfSha256Word hash.OUTPUT
  let s ← lift (Array.to_slice salt)
  let hasher1 ← sha256.Sha256.absorb U32.Insts.Table_vrfSha256Word hasher s
  let s1 ← lift (Array.to_slice root)
  let hasher2 ← sha256.Sha256.absorb U32.Insts.Table_vrfSha256Word hasher1 s1
  let hasher3 ← sha256.Sha256.push U32.Insts.Table_vrfSha256Word hasher2 slot
  let hasher4 ← sha256.Sha256.push U32.Insts.Table_vrfSha256Word hasher3 1#u32
  let s2 ← lift (Array.to_slice secret)
  let hasher5 ← sha256.Sha256.absorb U32.Insts.Table_vrfSha256Word hasher4 s2
  let i := Slice.len message
  let i1 ← lift (UScalar.cast .U64 i)
  let a ← sha256.split_u64 i1
  let s3 ← lift (Array.to_slice a)
  let hasher6 ← sha256.Sha256.absorb U32.Insts.Table_vrfSha256Word hasher5 s3
  let a1 ←
    sha256.Sha256.finish_with U32.Insts.Table_vrfSha256Word hasher6 message
  ok a1

/-- [table_vrf::hash::begin_chain_output]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.begin_chain_output
  {W : Type} (sha256WordInst : sha256.Word W) (root : node.Node Std.U32)
  (chain : Std.U32) (step : W) (secret : node.Node W) (length : Std.U64) :
  Result (sha256.Sha256 W)
  := do
  let hasher ← hash.begin sha256WordInst hash.OUTPUT
  let s ← lift (Array.to_slice root)
  let hasher1 ← sha256.Sha256.absorb_shared sha256WordInst hasher s
  let t ← sha256WordInst.splat chain
  let hasher2 ← sha256.Sha256.push sha256WordInst hasher1 t
  let hasher3 ← sha256.Sha256.push sha256WordInst hasher2 step
  let s1 ← lift (Array.to_slice secret)
  let hasher4 ← sha256.Sha256.absorb sha256WordInst hasher3 s1
  let a ← sha256.split_u64 length
  let s2 ← lift (Array.to_slice a)
  sha256.Sha256.absorb_shared sha256WordInst hasher4 s2

/-- [table_vrf::hash::chain_output]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.chain_output
  (root : node.Node Std.U32) (chain : Std.U32) (step : Std.U32)
  (secret : node.Node Std.U32) (message : Slice Std.U8) :
  Result (node.Node Std.U32)
  := do
  let i := Slice.len message
  let i1 ← lift (UScalar.cast .U64 i)
  let hasher ←
    hash.begin_chain_output U32.Insts.Table_vrfSha256Word root chain step
      secret i1
  let a ←
    sha256.Sha256.finish_with U32.Insts.Table_vrfSha256Word hasher message
  ok a

/-- [table_vrf::hash::any_draws]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.any_draws
  {W : Type} (sha256WordInst : sha256.Word W) (root : node.Node Std.U32)
  (account : node.Node Std.U32) (chain : Std.U32) (step : W)
  (secret : node.Node W) :
  Result (sha256.Sha256 W)
  := do
  let hasher ←
    hash.begin_chain_output sha256WordInst root chain step secret
      hash.DRAW_BYTES
  let s ← lift (Array.to_slice account)
  let hasher1 ← sha256.Sha256.absorb_shared sha256WordInst hasher s
  let a := Array.repeat 3#usize 0#u32
  let s1 ← lift (Array.to_slice a)
  sha256.Sha256.absorb_shared sha256WordInst hasher1 s1

/-- [table_vrf::hash::draws]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.draws
  (root : node.Node Std.U32) (account : node.Node Std.U32) (chain : Std.U32)
  (step : Std.U32) (secret : node.Node Std.U32) :
  Result (sha256.Sha256 Std.U32)
  := do
  hash.any_draws U32.Insts.Table_vrfSha256Word root account chain step secret

/-- [table_vrf::hash::draws_lanes]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.draws_lanes
  (root : node.Node Std.U32) (account : node.Node Std.U32) (chain : Std.U32)
  (steps : node.Lanes) (secrets : node.Node node.Lanes) :
  Result (sha256.Sha256 node.Lanes)
  := do
  hash.any_draws node.Lanes.Insts.Table_vrfSha256Word root account chain steps
    secrets

/-- [table_vrf::hash::any_draw]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.any_draw
  {W : Type} (sha256WordInst : sha256.Word W) (draws : sha256.Sha256 W)
  (value : Bool) (epoch : W) (beacon : node.Node W) :
  Result (node.Node W)
  := do
  let i ← lift (UScalar.cast_fromBool .U32 value)
  let t ← sha256WordInst.splat i
  let draws1 ← sha256.Sha256.push sha256WordInst draws t
  let draws2 ← sha256.Sha256.push sha256WordInst draws1 epoch
  let s ← lift (Array.to_slice beacon)
  let draws3 ← sha256.Sha256.absorb sha256WordInst draws2 s
  let a ← sha256.Sha256.finish sha256WordInst draws3
  ok a

/-- [table_vrf::hash::gap_draw]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.gap_draw
  (draws : sha256.Sha256 Std.U32) (epoch : Std.U32)
  (beacon : node.Node Std.U32) :
  Result (node.Node Std.U32)
  := do
  hash.any_draw U32.Insts.Table_vrfSha256Word draws false epoch beacon

/-- [table_vrf::hash::gap_draw_lanes]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.gap_draw_lanes
  (draws : sha256.Sha256 node.Lanes) (epochs : node.Lanes)
  (beacons : node.Node node.Lanes) :
  Result (node.Node node.Lanes)
  := do
  hash.any_draw node.Lanes.Insts.Table_vrfSha256Word draws false epochs beacons

/-- [table_vrf::hash::value_draw]:
    Source: 'designs/d-hash/rust/src/hash.rs' -/
def _root_.table_vrf_hash.hash.value_draw
  (draws : sha256.Sha256 Std.U32) (epoch : Std.U32)
  (beacon : node.Node Std.U32) :
  Result (node.Node Std.U32)
  := do
  hash.any_draw U32.Insts.Table_vrfSha256Word draws true epoch beacon

end table_vrf_hash
