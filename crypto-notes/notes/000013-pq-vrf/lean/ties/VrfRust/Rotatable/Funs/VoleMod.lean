-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.VoleChannel
import VrfRust.Rotatable.Funs.VoleExpansion
import VrfRust.Rotatable.Funs.VoleGadgetMod
import VrfRust.Rotatable.Funs.VoleGadgetTables
import VrfRust.Rotatable.Funs.VoleParams
import VrfRust.Rotatable.Funs.VoleProof
import VrfRust.Rotatable.Funs.VoleRing
import VrfRust.Rotatable.Funs.VoleTree
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::is_usable]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.is_usable (challenge : Std.U128) : Result Bool := do
  let i ← 1#u128 <<< vole.params.DELTA_BITS
  let i1 ← challenge % i
  if i1 != 0#u128
  then
    let v ← vole.tree.copath challenge
    let i2 := alloc.vec.Vec.len v
    ok (i2 <= vole.params.MAX_OPENED_SEEDS)
  else ok false

/-- [rotatable_vrf::vole::has_work]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.has_work (work : Std.U128) : Result Bool := do
  let i ← 1#u128 <<< vole.params.GRINDING_BITS
  let i1 ← work % i
  ok (i1 = 0#u128)

/-- [rotatable_vrf::vole::search]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.search_loop.body
  (third : Array Std.U8 32#usize) (counter : Std.U64) :
  Result (ControlFlow Std.U64 (Option (Std.U32 × Std.U128)))
  := do
  let i ← 1#u64 <<< 32#i32
  if counter < i
  then
    let i1 ← lift (UScalar.cast .U32 counter)
    let last ← hash.last third i1
    let i2 ← Array.index_usize last 1#usize
    let b ← vole.has_work i2
    if b
    then
      let i3 ← Array.index_usize last 0#usize
      let b1 ← vole.is_usable i3
      if b1
      then
        let i4 ← lift (UScalar.cast .U32 counter)
        let i5 ← Array.index_usize last 0#usize
        ok (done (some (i4, i5)))
      else let counter1 ← counter + 1#u64
           ok (cont counter1)
    else let counter1 ← counter + 1#u64
         ok (cont counter1)
  else ok (done none)

/-- [rotatable_vrf::vole::search]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.search_loop
  (third : Array Std.U8 32#usize) (counter : Std.U64) :
  Result (Option (Std.U32 × Std.U128))
  := do
  loop
    (fun counter1 => vole.search_loop.body third counter1)
    counter

/-- [rotatable_vrf::vole::search]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[reducible]
def _root_.rotatable_vrf.vole.search
  (third : Array Std.U8 32#usize) : Result (Option (Std.U32 × Std.U128)) := do
  vole.search_loop third 0#u64

/-- [rotatable_vrf::vole::batch]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.batch_loop0.body
  {R : Type} (ringRingInst : vole.ring.Ring R) (witness : Slice R)
  (iter : core.ops.range.Range Std.Usize) (constraints : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constraints)
  | some i =>
    let t ← Slice.index_usize witness i
    let t1 ← Slice.index_usize witness i
    let t2 ← ringRingInst.times t t1
    let t3 ← Slice.index_usize witness i
    let t4 ← ringRingInst.plus t2 t3
    let constraints1 ← alloc.vec.Vec.push constraints t4
    ok (cont (iter1, constraints1))

/-- [rotatable_vrf::vole::batch]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.batch_loop0
  {R : Type} (ringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (witness : Slice R)
  (constraints : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, constraints1) => vole.batch_loop0.body ringRingInst witness
      iter1 constraints1)
    (iter, constraints)

/-- [rotatable_vrf::vole::batch]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.batch_loop1.body
  {R : Type} (ringRingInst : vole.ring.Ring R)
  (transcript : Array Std.U8 32#usize) (constraints : alloc.vec.Vec R)
  (iter : core.ops.range.Range Std.Usize) (sum : R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × R) R)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← hash.weight transcript i
    let weight ← arch.poly.Gf128.new i1
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice R) constraints
        i
    let t1 ← ringRingInst.scale t weight
    let sum1 ← ringRingInst.plus sum t1
    ok (cont (iter1, sum1))

/-- [rotatable_vrf::vole::batch]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.batch_loop1
  {R : Type} (ringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (transcript : Array Std.U8 32#usize)
  (constraints : alloc.vec.Vec R) (sum : R) :
  Result R
  := do
  loop
    (fun (iter1, sum1) => vole.batch_loop1.body ringRingInst transcript
      constraints iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::vole::batch]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.batch
  {R : Type} {T : Type} (ringRingInst : vole.ring.Ring R) (RelationInst :
  vole.Relation T R) (relation : T) (second : Array Std.U8 32#usize)
  (messages : Slice arch.poly.Gf128) (committed : Slice R) :
  Result ((Array Std.U8 32#usize) × R)
  := do
  let shape ← RelationInst.shape relation
  let witness ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) committed { «end» := shape.witness_bits }
  let start ← vole.proof.Shape.first_pad shape
  let i ← start + shape.pads
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice R)
      committed { start, «end» := i }
  let pads ←
    alloc.slice.Slice.to_vec ringRingInst.coremarkerCopyInst.cloneInst s
  let v ←
    alloc.slice.Slice.to_vec arch.poly.Gf128.Insts.CoreCloneClone messages
  let receiver ← vole.channel.Receiver.new ringRingInst second v pads
  let (constraints, receiver1) ←
    RelationInst.constraints relation witness receiver
  let i1 := Slice.len witness
  let constraints1 ←
    vole.batch_loop0 ringRingInst { start := 0#usize, «end» := i1 } witness
      constraints
  let g ← field.gf128.Gf128.zero
  let sum ← ringRingInst.constant g
  let i2 := alloc.vec.Vec.len constraints1
  let sum1 ←
    vole.batch_loop1 ringRingInst { start := 0#usize, «end» := i2 }
      receiver1.transcript constraints1 sum
  ok (receiver1.transcript, sum1)

/-- [rotatable_vrf::vole::numbers]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.numbers_loop.body
  (elements : Slice arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some i =>
    let g ← Slice.index_usize elements i
    let i1 ← arch.poly.Gf128.bits g
    let numbers1 ← alloc.vec.Vec.push numbers i1
    ok (cont (iter1, numbers1))

/-- [rotatable_vrf::vole::numbers]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (elements : Slice arch.poly.Gf128)
  (numbers : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, numbers1) => vole.numbers_loop.body elements iter1 numbers1)
    (iter, numbers)

/-- [rotatable_vrf::vole::numbers]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.numbers
  (elements : Slice arch.poly.Gf128) : Result (alloc.vec.Vec Std.U128) := do
  let i := Slice.len elements
  let numbers := alloc.vec.Vec.with_capacity Std.U128 i
  let i1 := Slice.len elements
  vole.numbers_loop { start := 0#usize, «end» := i1 } elements numbers

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.finish_loop0.body
  (v : alloc.vec.Vec arch.poly.Gf128) (v1 : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (lines : alloc.vec.Vec vole.ring.Polynomial) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    vole.ring.Polynomial)) (alloc.vec.Vec vole.ring.Polynomial))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lines)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v i
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v1 i
    let p ← vole.ring.Polynomial.committed g g1
    let lines1 ← alloc.vec.Vec.push lines p
    ok (cont (iter1, lines1))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec arch.poly.Gf128)
  (v1 : alloc.vec.Vec arch.poly.Gf128)
  (lines : alloc.vec.Vec vole.ring.Polynomial) :
  Result (alloc.vec.Vec vole.ring.Polynomial)
  := do
  loop
    (fun (iter1, lines1) => vole.Prover.finish_loop0.body v v1 iter1 lines1)
    (iter, lines)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.finish_loop1.body
  (batched : vole.ring.Polynomial) (iter : core.ops.range.Range Std.Usize)
  (polynomial : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done polynomial)
  | some power =>
    let i ← vole.params.DEGREE - power
    let g ← Array.index_usize batched.coefficients i
    let polynomial1 ← alloc.vec.Vec.push polynomial g
    ok (cont (iter1, polynomial1))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (batched : vole.ring.Polynomial)
  (polynomial : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, polynomial1) => vole.Prover.finish_loop1.body batched iter1
      polynomial1)
    (iter, polynomial)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.finish_loop2.body
  (v : alloc.vec.Vec arch.poly.Gf128) (v1 : alloc.vec.Vec arch.poly.Gf128)
  (shape : vole.proof.Shape) (iter : core.ops.range.Range Std.Usize)
  (polynomial : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (vole.proof.Shape × (alloc.vec.Vec arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shape, polynomial))
  | some power =>
    let blinder ← shape.witness_bits + power
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) polynomial power
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v1 blinder
    let g2 ← arch.poly.Gf128.add g g1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) polynomial power
    let polynomial1 := index_mut_back g2
    let i ← power + 1#usize
    let g3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) polynomial1 i
    let g4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v blinder
    let g5 ← arch.poly.Gf128.add g3 g4
    let i1 ← power + 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) polynomial1 i1
    let polynomial2 := index_mut_back1 g5
    ok (cont (iter1, polynomial2))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.finish_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec arch.poly.Gf128)
  (v1 : alloc.vec.Vec arch.poly.Gf128) (shape : vole.proof.Shape)
  (polynomial : alloc.vec.Vec arch.poly.Gf128) :
  Result (vole.proof.Shape × (alloc.vec.Vec arch.poly.Gf128))
  := do
  loop
    (fun (iter1, polynomial1) => vole.Prover.finish_loop2.body v v1 shape iter1
      polynomial1)
    (iter, polynomial)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop body 3:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.finish_loop3.body
  (v : alloc.vec.Vec (Option Std.U128)) (copath : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        copath i
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.U128)) v i1
    match o1 with
    | none => ok (cont (iter1, seeds))
    | some seed =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.U128) seeds i
      let seeds1 := index_mut_back seed
      ok (cont (iter1, seeds1))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop 3:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.finish_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec (Option Std.U128))
  (copath : alloc.vec.Vec Std.Usize) (seeds : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, seeds1) => vole.Prover.finish_loop3.body v copath iter1
      seeds1)
    (iter, seeds)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop body 4:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.finish_loop4.body
  (f : vole.proof.First) (challenge : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (hidden_commitments : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (vole.proof.First × (alloc.vec.Vec (Array Std.U8
    32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, hidden_commitments))
  | some group =>
    let i ← group * vole.params.GROUP_SIZE
    let i1 ← vole.tree.hidden_index challenge group
    let index ← i + i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) f.commitments index
    let hidden_commitments1 ← alloc.vec.Vec.push hidden_commitments a
    ok (cont (iter1, hidden_commitments1))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]: loop 4:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.finish_loop4
  (iter : core.ops.range.Range Std.Usize) (f : vole.proof.First)
  (challenge : Std.U128)
  (hidden_commitments : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (vole.proof.First × (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, hidden_commitments1) => vole.Prover.finish_loop4.body f
      challenge iter1 hidden_commitments1)
    (iter, hidden_commitments)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::finish]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.Prover.finish
  {T : Type} (RelationTPolynomialInst : vole.Relation T vole.ring.Polynomial)
  (self : vole.Prover) (relation : T)
  (messages : alloc.vec.Vec arch.poly.Gf128) :
  Result (core.result.Result vole.proof.Proof error.Error)
  := do
  let shape ← RelationTPolynomialInst.shape relation
  let i := alloc.vec.Vec.len self.values
  let lines ←
    vole.Prover.finish_loop0 { start := 0#usize, «end» := i } self.values
      self.tags (alloc.vec.Vec.new vole.ring.Polynomial)
  let s := alloc.vec.Vec.deref messages
  let s1 := alloc.vec.Vec.deref lines
  let (transcript, batched) ←
    vole.batch vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing
      RelationTPolynomialInst relation self.second s s1
  let polynomial ←
    vole.Prover.finish_loop1 { start := 0#usize, «end» := vole.params.DEGREE }
      batched (alloc.vec.Vec.new arch.poly.Gf128)
  let (shape1, polynomial1) ←
    vole.Prover.finish_loop2
      { start := 0#usize, «end» := vole.params.BLINDERS } self.values 
      self.tags shape polynomial
  let s2 := alloc.vec.Vec.deref polynomial1
  let v ← vole.numbers s2
  let s3 := alloc.vec.Vec.deref v
  let third ← hash.third transcript s3
  let o ← vole.search third
  match o with
  | none => ok (core.result.Result.Err error.Error.NoChallenge)
  | some p =>
    let (counter, challenge) := p
    let copath ← vole.tree.copath challenge
    let seeds ←
      alloc.vec.from_elem core.clone.CloneU128 0#u128
        vole.params.MAX_OPENED_SEEDS
    let i1 := alloc.vec.Vec.len copath
    let seeds1 ←
      vole.Prover.finish_loop3 { start := 0#usize, «end» := i1 } self.tree
        copath seeds
    let (f, hidden_commitments) ←
      vole.Prover.finish_loop4
        { start := 0#usize, «end» := vole.params.GROUPS } self.first challenge
        (alloc.vec.Vec.new (Array Std.U8 32#usize))
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        arch.poly.Gf128) polynomial1 { start := 1#usize }
    let v1 ← alloc.slice.Slice.to_vec arch.poly.Gf128.Insts.CoreCloneClone s4
    ok (core.result.Result.Ok
      {
        shape := shape1,
        corrections := f.corrections,
        garbled := f.garbled,
        line_slopes := self.line_slopes,
        messages,
        coefficients := v1,
        seeds := seeds1,
        hidden_commitments,
        challenge,
        salt := self.salt,
        counter
      })

/-- [rotatable_vrf::vole::second_hash]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.second_hash
  (first : Array Std.U8 32#usize) (slopes : Slice arch.poly.Gf128)
  (intercepts : Slice arch.poly.Gf128) :
  Result (Array Std.U8 32#usize)
  := do
  let v ← vole.numbers slopes
  let s := alloc.vec.Vec.deref v
  let v1 ← vole.numbers intercepts
  let s1 := alloc.vec.Vec.deref v1
  hash.second first s s1

/-- [rotatable_vrf::vole::line_check]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.line_check_loop0_loop0.body
  (first : Array Std.U8 32#usize) (column : Slice arch.poly.Gf128)
  (row : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← hash.line first row i
    let entry ← arch.poly.Gf128.new i1
    let g ← Slice.index_usize column i
    let g1 ← arch.poly.Gf128.mul entry g
    let sum1 ← arch.poly.Gf128.add sum g1
    ok (cont (iter1, sum1))

/-- [rotatable_vrf::vole::line_check]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.line_check_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.U8 32#usize)
  (column : Slice arch.poly.Gf128) (row : Std.Usize) (sum : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, sum1) => vole.line_check_loop0_loop0.body first column row
      iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::vole::line_check]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.line_check_loop0.body
  (first : Array Std.U8 32#usize) (column : Slice arch.poly.Gf128)
  (checked : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some row =>
    let i ← checked + row
    let sum ← Slice.index_usize column i
    let sum1 ←
      vole.line_check_loop0_loop0 { start := 0#usize, «end» := checked } first
        column row sum
    let sums1 ← alloc.vec.Vec.push sums sum1
    ok (cont (iter1, sums1))

/-- [rotatable_vrf::vole::line_check]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.line_check_loop0
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.U8 32#usize)
  (column : Slice arch.poly.Gf128) (checked : Std.Usize)
  (sums : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, sums1) => vole.line_check_loop0.body first column checked
      iter1 sums1)
    (iter, sums)

/-- [rotatable_vrf::vole::line_check]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.line_check
  (first : Array Std.U8 32#usize) (column : Slice arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let i := Slice.len column
  let checked ← i - vole.params.CHECKS
  vole.line_check_loop0 { start := 0#usize, «end» := vole.params.CHECKS } first
    column checked (alloc.vec.Vec.new arch.poly.Gf128)

/-- [rotatable_vrf::vole::add_form]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.add_form_loop.body
  (form : Std.U128) (masks : Slice arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (string : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done string)
  | some i =>
    let g ← Slice.index_usize masks i
    let i1 ← arch.poly.Gf128.bits g
    let b ← bits.Bit.dot form i1
    let string1 ← bits.put string i b
    ok (cont (iter1, string1))

/-- [rotatable_vrf::vole::add_form]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.add_form_loop
  (iter : core.ops.range.Range Std.Usize) (string : Slice Std.U64)
  (form : Std.U128) (masks : Slice arch.poly.Gf128) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, string1) => vole.add_form_loop.body form masks iter1 string1)
    (iter, string)

/-- [rotatable_vrf::vole::add_form]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.add_form
  (string : Slice Std.U64) (form : Std.U128) (masks : Slice arch.poly.Gf128) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len masks
  vole.add_form_loop { start := 0#usize, «end» := i } string form masks

/-- [rotatable_vrf::vole::hash_label]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.hash_label
  (shape : vole.proof.Shape) (salt : Std.U128) (product : Std.Usize)
  (label : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← vole.proof.Shape.masks shape
  let i1 ← bits.words i
  let words ← hash.label salt product label i1
  let s := alloc.vec.Vec.deref words
  let i2 ← vole.proof.Shape.masks shape
  bits.cut s i2

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.new_loop0.body
  (witness : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let b ← bits.Bit.of witness i
    let g ← field.gf128.Gf128.from_bit b
    let values1 ← alloc.vec.Vec.push values g
    ok (cont (iter1, values1))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.new_loop0
  (iter : core.ops.range.Range Std.Usize) (witness : Slice Std.U64)
  (values : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, values1) => vole.Prover.new_loop0.body witness iter1 values1)
    (iter, values)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::new]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.new_loop1.body
  (coins : Slice Std.U128) (expansion : vole.expansion.Expansion)
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← 2#usize + i
    let i2 ← Slice.index_usize coins i1
    let g ← vole.expansion.Expansion.mask expansion i i2
    let values1 ← alloc.vec.Vec.push values g
    ok (cont (iter1, values1))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::new]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.new_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : Slice Std.U128)
  (expansion : vole.expansion.Expansion)
  (values : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, values1) => vole.Prover.new_loop1.body coins expansion iter1
      values1)
    (iter, values)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::new]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.Prover.new_loop2.body
  (witness : Slice Std.U64) (i : Std.Usize) (i1 : Std.Usize) (salt : Std.U128)
  (expansion : vole.expansion.Expansion) (masks : Slice arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (garbled : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shares, garbled))
  | some product =>
    let i2 ← Array.index_usize vole.gadget.tables.DELTA_FORMS product
    let label ← vole.expansion.Expansion.label expansion i2
    let s := alloc.vec.Vec.deref label
    let if_zero ←
      vole.hash_label { witness_bits := i, pads := i1 } salt product s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut label)
    let s2 ← bits.add s1 witness
    let label1 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref label1
    let sum ← vole.hash_label { witness_bits := i, pads := i1 } salt product s3
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum)
    let s5 := alloc.vec.Vec.deref if_zero
    let s6 ← bits.add s4 s5
    let sum1 := deref_mut_back1 s6
    let (s7, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sum1)
    let i3 ← Array.index_usize vole.gadget.tables.MASK_FORMS product
    let s8 ← vole.add_form s7 i3 masks
    let sum2 := deref_mut_back2 s8
    let garbled1 ← alloc.vec.Vec.push garbled sum2
    let shares1 ← alloc.vec.Vec.push shares if_zero
    ok (cont (iter1, shares1, garbled1))

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::new]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.Prover.new_loop2
  (iter : core.ops.range.Range Std.Usize) (witness : Slice Std.U64)
  (i : Std.Usize) (i1 : Std.Usize) (salt : Std.U128)
  (expansion : vole.expansion.Expansion) (masks : Slice arch.poly.Gf128)
  (shares : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (garbled : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, shares1, garbled1) => vole.Prover.new_loop2.body witness i i1
      salt expansion masks iter1 shares1 garbled1)
    (iter, shares, garbled)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::new]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.Prover.new
  {T : Type} (RelationTPolynomialInst : vole.Relation T vole.ring.Polynomial)
  (relation : T) (witness : Slice Std.U64) (coins : Slice Std.U128) :
  Result vole.Prover
  := do
  let shape ← RelationTPolynomialInst.shape relation
  let salt ← Slice.index_usize coins 0#usize
  let s ← lift (Array.to_slice (Array.make 1#usize [ 1#usize ]))
  let i ← Slice.index_usize coins 1#usize
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let tree ← vole.tree.grow salt s s1
  let s2 := alloc.vec.Vec.deref tree
  let expansion ← vole.expansion.Expansion.new shape salt s2 0#u128
  let values ←
    vole.Prover.new_loop0 { start := 0#usize, «end» := shape.witness_bits }
      witness (alloc.vec.Vec.new arch.poly.Gf128)
  let i1 ← vole.proof.Shape.masks shape
  let values1 ←
    vole.Prover.new_loop1 { start := 0#usize, «end» := i1 } coins expansion
      values
  let masks ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      arch.poly.Gf128) values1 { start := shape.witness_bits }
  let (shares, garbled) ←
    vole.Prover.new_loop2 { start := 0#usize, «end» := vole.gadget.PRODUCTS }
      witness shape.witness_bits shape.pads salt expansion masks
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)) (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U64))
  let s3 := alloc.vec.Vec.deref shares
  let tags ← vole.expansion.Expansion.tags expansion s3
  let a ← vole.proof.Shape.layout shape
  let v ← vole.expansion.Expansion.corrections expansion witness
  let digest ←
    RelationTPolynomialInst.first_hash relation
      {
        salt,
        layout := a,
        commitments := expansion.commitments,
        corrections := v,
        garbled
      }
  let s4 := alloc.vec.Vec.deref values1
  let line_slopes ← vole.line_check digest s4
  let s5 := alloc.vec.Vec.deref line_slopes
  let s6 := alloc.vec.Vec.deref tags
  let v1 ← vole.line_check digest s6
  let s7 := alloc.vec.Vec.deref v1
  let second ← vole.second_hash digest s5 s7
  ok
    {
      salt,
      tree,
      first :=
        {
          salt,
          layout := a,
          commitments := expansion.commitments,
          corrections := v,
          garbled
        },
      values := values1,
      tags,
      line_slopes,
      second
    }

/-- [rotatable_vrf::vole::prove]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.prove
  {T : Type} (RelationTPolynomialInst : vole.Relation T vole.ring.Polynomial)
  (relation : T) (witness : Slice Std.U64) (coins : Slice Std.U128) :
  Result (core.result.Result vole.proof.Proof error.Error)
  := do
  let p ← vole.Prover.new RelationTPolynomialInst relation witness coins
  vole.Prover.finish RelationTPolynomialInst p relation (alloc.vec.Vec.new
    arch.poly.Gf128)

/-- [rotatable_vrf::vole::coin_count]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.coin_count (shape : vole.proof.Shape) : Result Std.Usize := do
  let i ← vole.proof.Shape.masks shape
  2#usize + i

/-- [rotatable_vrf::vole::all_zero]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.all_zero_loop.body
  (numbers : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (union : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done union)
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let union1 ← lift (union ||| i1)
    ok (cont (iter1, union1))

/-- [rotatable_vrf::vole::all_zero]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.all_zero_loop
  (iter : core.ops.range.Range Std.Usize) (numbers : Slice Std.U128)
  (union : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, union1) => vole.all_zero_loop.body numbers iter1 union1)
    (iter, union)

/-- [rotatable_vrf::vole::all_zero]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.all_zero (numbers : Slice Std.U128) : Result Bool := do
  let i := Slice.len numbers
  let union ←
    vole.all_zero_loop { start := 0#usize, «end» := i } numbers 0#u128
  ok (union = 0#u128)

/-- [rotatable_vrf::vole::verify]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.verify_loop0.body
  (proof : vole.proof.Proof) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (expansion : vole.expansion.Expansion)
  (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some product =>
    let form ← Array.index_usize vole.gadget.tables.DELTA_FORMS product
    let v1 ← vole.expansion.Expansion.label expansion form
    let s := alloc.vec.Vec.deref v1
    let share ← vole.hash_label proof.shape proof.salt product s
    let b ← bits.Bit.dot form proof.challenge
    let b1 ← bits.Bit.is_set b
    let share1 ←
      if b1
      then
        do
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut share)
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U64)) v product
        let s2 := alloc.vec.Vec.deref v2
        let s3 ← bits.add s1 s2
        ok (deref_mut_back s3)
      else ok share
    let shares1 ← alloc.vec.Vec.push shares share1
    ok (cont (iter1, shares1))

/-- [rotatable_vrf::vole::verify]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.verify_loop0
  (proof : vole.proof.Proof) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (expansion : vole.expansion.Expansion)
  (shares : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, shares1) => vole.verify_loop0.body proof v expansion iter1
      shares1)
    (iter, shares)

/-- [rotatable_vrf::vole::verify]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.verify_loop1.body
  (v : alloc.vec.Vec arch.poly.Gf128) (delta : arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (intercepts : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done intercepts)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) intercepts i
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v i
    let g2 ← arch.poly.Gf128.mul g1 delta
    let g3 ← arch.poly.Gf128.add g g2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) intercepts i
    let intercepts1 := index_mut_back g3
    ok (cont (iter1, intercepts1))

/-- [rotatable_vrf::vole::verify]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.verify_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec arch.poly.Gf128)
  (delta : arch.poly.Gf128) (intercepts : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, intercepts1) => vole.verify_loop1.body v delta iter1
      intercepts1)
    (iter, intercepts)

/-- [rotatable_vrf::vole::verify]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.verify_loop2.body
  (tags : alloc.vec.Vec arch.poly.Gf128) (z : arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (committed : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done committed)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) tags i
    let g1 ← arch.poly.Gf128.mul g z
    let committed1 ← alloc.vec.Vec.push committed g1
    ok (cont (iter1, committed1))

/-- [rotatable_vrf::vole::verify]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.verify_loop2
  (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec arch.poly.Gf128) (z : arch.poly.Gf128)
  (committed : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, committed1) => vole.verify_loop2.body tags z iter1 committed1)
    (iter, committed)

/-- [rotatable_vrf::vole::verify]: loop body 3:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.verify_loop3.body
  (proof : vole.proof.Proof) (v : alloc.vec.Vec arch.poly.Gf128)
  (delta : arch.poly.Gf128) (tags : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (constant : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constant)
  | some i =>
    let i1 ← vole.params.BLINDERS - 1#usize
    let power ← i1 - i
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v power
    let sum ← arch.poly.Gf128.add constant g
    let g1 ← arch.poly.Gf128.mul sum delta
    let i2 ← proof.shape.witness_bits + power
    let g2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) tags i2
    let constant1 ← arch.poly.Gf128.add g1 g2
    ok (cont (iter1, constant1))

/-- [rotatable_vrf::vole::verify]: loop 3:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.verify_loop3
  (proof : vole.proof.Proof) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec arch.poly.Gf128) (delta : arch.poly.Gf128)
  (tags : alloc.vec.Vec arch.poly.Gf128) (constant : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, constant1) => vole.verify_loop3.body proof v delta tags iter1
      constant1)
    (iter, constant)

/-- [rotatable_vrf::vole::verify]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.verify
  {T : Type} (RelationTGf128Inst : vole.Relation T arch.poly.Gf128)
  (relation : T) (proof : vole.proof.Proof) :
  Result (core.result.Result Unit error.Error)
  := do
  let expected ← RelationTGf128Inst.shape relation
  if proof.shape.witness_bits != expected.witness_bits
  then ok (core.result.Result.Err error.Error.InvalidProof)
  else
    if proof.shape.pads != expected.pads
    then ok (core.result.Result.Err error.Error.InvalidProof)
    else
      let copath ← vole.tree.copath proof.challenge
      let i := alloc.vec.Vec.len copath
      if i > vole.params.MAX_OPENED_SEEDS
      then ok (core.result.Result.Err error.Error.InvalidProof)
      else
        let i1 := alloc.vec.Vec.len copath
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U128) proof.seeds { start := i1 }
        let b ← vole.all_zero s
        if b
        then
          let delta ← vole.gadget.lift proof.challenge
          let b1 ← field.gf128.Gf128.is_zero delta
          if b1
          then ok (core.result.Result.Err error.Error.InvalidProof)
          else
            let s1 := alloc.vec.Vec.deref copath
            let s2 := alloc.vec.Vec.deref proof.seeds
            let tree ← vole.tree.grow proof.salt s1 s2
            let s3 := alloc.vec.Vec.deref tree
            let expansion ←
              vole.expansion.Expansion.new proof.shape proof.salt s3
                proof.challenge
            let s4 := alloc.vec.Vec.deref proof.hidden_commitments
            let s5 := alloc.vec.Vec.deref proof.corrections
            let expansion1 ←
              vole.expansion.Expansion.correct expansion proof.challenge s4 s5
            let shares ←
              vole.verify_loop0 proof
                { start := 0#usize, «end» := vole.gadget.PRODUCTS }
                proof.garbled expansion1 (alloc.vec.Vec.new (alloc.vec.Vec
                Std.U64))
            let s6 := alloc.vec.Vec.deref shares
            let tags ← vole.expansion.Expansion.tags expansion1 s6
            let a ← vole.proof.Shape.layout proof.shape
            let v ←
              alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
                core.clone.CloneU64) proof.corrections
            let v1 ←
              alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
                core.clone.CloneU64) proof.garbled
            let first ←
              RelationTGf128Inst.first_hash relation
                {
                  salt := proof.salt,
                  layout := a,
                  commitments := expansion1.commitments,
                  corrections := v,
                  garbled := v1
                }
            let s7 := alloc.vec.Vec.deref tags
            let intercepts ← vole.line_check first s7
            let intercepts1 ←
              vole.verify_loop1
                { start := 0#usize, «end» := vole.params.CHECKS }
                proof.line_slopes delta intercepts
            let s8 := alloc.vec.Vec.deref proof.line_slopes
            let s9 := alloc.vec.Vec.deref intercepts1
            let second ← vole.second_hash first s8 s9
            let z ← field.gf128.Gf128.invert delta
            let i2 := alloc.vec.Vec.len tags
            let committed ←
              vole.verify_loop2 { start := 0#usize, «end» := i2 } tags z
                (alloc.vec.Vec.new arch.poly.Gf128)
            let s10 := alloc.vec.Vec.deref proof.messages
            let s11 := alloc.vec.Vec.deref committed
            let (transcript, batched) ←
              vole.batch arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing
                RelationTGf128Inst relation second s10 s11
            let constant ← arch.poly.Gf128.mul batched delta
            let constant1 ←
              vole.verify_loop3 proof
                { start := 0#usize, «end» := vole.params.BLINDERS }
                proof.coefficients delta tags constant
            let polynomial ←
              alloc.vec.Vec.push (alloc.vec.Vec.new arch.poly.Gf128) constant1
            let s12 := alloc.vec.Vec.deref proof.coefficients
            let polynomial1 ←
              alloc.vec.Vec.extend_from_slice
                arch.poly.Gf128.Insts.CoreCloneClone polynomial s12
            let s13 := alloc.vec.Vec.deref polynomial1
            let v2 ← vole.numbers s13
            let s14 := alloc.vec.Vec.deref v2
            let third ← hash.third transcript s14
            let last ← hash.last third proof.counter
            let i3 ← Array.index_usize last 0#usize
            if i3 = proof.challenge
            then
              let i4 ← Array.index_usize last 1#usize
              let b2 ← vole.has_work i4
              if b2
              then ok (core.result.Result.Ok ())
              else ok (core.result.Result.Err error.Error.InvalidProof)
            else ok (core.result.Result.Err error.Error.InvalidProof)
        else ok (core.result.Result.Err error.Error.InvalidProof)

/-- [rotatable_vrf::vole::{rotatable_vrf::vole::Prover}::sender]:
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
def _root_.rotatable_vrf.vole.Prover.sender
  (self : vole.Prover) (shape : vole.proof.Shape) :
  Result vole.channel.Sender
  := do
  let start ← vole.proof.Shape.first_pad shape
  let i ← start + shape.pads
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      arch.poly.Gf128) self.values { start, «end» := i }
  let v ← alloc.slice.Slice.to_vec arch.poly.Gf128.Insts.CoreCloneClone s
  vole.channel.Sender.new self.second v

end rotatable_vrf
