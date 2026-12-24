-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import Rust.Std.Extra.PowerOfTwo
import VrfRust.TableVrf.Funs.LotteryFraction
import VrfRust.TableVrf.Funs.LotteryTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::lottery::gap::SHORTFALL]
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
@[global_simps, irreducible] def _root_.table_vrf.lottery.gap.SHORTFALL : Std.U64 := 64#u64

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::new]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.gap.Gaps.new_loop.body
  (iter : core.ops.range.Range Std.U32) (power : lottery.fraction.Fraction)
  (powers : alloc.vec.Vec lottery.fraction.Fraction) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) ×
    lottery.fraction.Fraction × (alloc.vec.Vec lottery.fraction.Fraction))
    (alloc.vec.Vec lottery.fraction.Fraction))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done powers)
  | some _ =>
    let power1 ← lottery.fraction.Fraction.times power power
    let powers1 ← alloc.vec.Vec.push powers power1
    ok (cont (iter1, power1, powers1))

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::new]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.gap.Gaps.new_loop
  (iter : core.ops.range.Range Std.U32) (power : lottery.fraction.Fraction)
  (powers : alloc.vec.Vec lottery.fraction.Fraction) :
  Result (alloc.vec.Vec lottery.fraction.Fraction)
  := do
  loop
    (fun (iter1, power1, powers1) => lottery.gap.Gaps.new_loop.body iter1
      power1 powers1)
    (iter, power, powers)

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::new]:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
def _root_.table_vrf.lottery.gap.Gaps.new
  (terms : lottery.terms.Terms) : Result lottery.gap.Gaps := do
  let r ← lottery.terms.Terms.impl.cap terms
  let power ← lottery.terms.Rate.complement r
  let powers ←
    alloc.vec.Vec.push (alloc.vec.Vec.new lottery.fraction.Fraction) power
  let s ← lottery.terms.Terms.impl.shape terms
  let i ← core.num.U32.ilog2 s.epoch_slots
  let powers1 ←
    lottery.gap.Gaps.new_loop { start := 0#u32, «end» := i } power powers
  ok { powers := powers1 }

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::gap]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.gap.Gaps.gap_loop.body
  (v : alloc.vec.Vec lottery.fraction.Fraction) (u : lottery.fraction.Fraction)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U32)
  (bound : lottery.fraction.Fraction) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 ×
    lottery.fraction.Fraction) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 := alloc.vec.Vec.len v
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let power ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        lottery.fraction.Fraction) v i3
    let m ← lottery.fraction.Mask.new (gap = 0#u32)
    let f ← lottery.fraction.Fraction.times bound power
    let trial ← lottery.fraction.Mask.select m power f
    let below ← lottery.fraction.Fraction.is_below u trial
    let bound1 ← lottery.fraction.Mask.select below trial bound
    let i4 ← gap <<< 1#i32
    let i5 ← lottery.fraction.Mask.bit below
    let gap1 ← lift (i4 ||| i5)
    ok (cont (iter1, gap1, bound1))

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::gap]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.gap.Gaps.gap_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec lottery.fraction.Fraction) (u : lottery.fraction.Fraction)
  (gap : Std.U32) (bound : lottery.fraction.Fraction) :
  Result Std.U32
  := do
  loop
    (fun (iter1, gap1, bound1) => lottery.gap.Gaps.gap_loop.body v u iter1 gap1
      bound1)
    (iter, gap, bound)

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::gap]:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
def _root_.table_vrf.lottery.gap.Gaps.gap
  (self : lottery.gap.Gaps) (u : lottery.fraction.Fraction) :
  Result Std.U32
  := do
  let i := alloc.vec.Vec.len self.powers
  lottery.gap.Gaps.gap_loop { start := 0#usize, «end» := i } self.powers u
    0#u32 lottery.fraction.Fraction.ZERO

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::gap_vartime]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.gap.Gaps.gap_vartime_loop.body
  (v : alloc.vec.Vec lottery.fraction.Fraction) (u : lottery.fraction.Fraction)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U32) (bound : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U64)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 := alloc.vec.Vec.len v
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let power ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        lottery.fraction.Fraction) v i3
    let i4 ← lift (core.convert.num.FromU128U64.from bound)
    let i5 ← lottery.fraction.Fraction.top power
    let i6 ← lift (core.convert.num.FromU128U64.from i5)
    let i7 ← i4 * i6
    let i8 ← i7 >>> 64#i32
    let trial ← lift (UScalar.cast .U64 i8)
    let i9 ← lottery.fraction.Fraction.top u
    let i10 ← lift (core.num.U64.wrapping_sub i9 trial)
    if i10 < lottery.gap.SHORTFALL
    then let gap1 ← lottery.gap.Gaps.gap { powers := v } u
         ok (done gap1)
    else
      let i11 ← lottery.fraction.Fraction.top u
      let i12 ← lift (UScalar.cast_fromBool .U64 (i11 < trial))
      let mask ← core.num.U64.wrapping_neg i12
      let i13 ← lift (trial &&& mask)
      let i14 ← lift (~~~ mask)
      let i15 ← lift (bound &&& i14)
      let bound1 ← lift (i13 ||| i15)
      let i16 ← gap <<< 1#i32
      let i17 ← lift (UScalar.cast_fromBool .U32 (i11 < trial))
      let gap1 ← lift (i16 ||| i17)
      ok (cont (iter1, gap1, bound1))

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::gap_vartime]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.gap.Gaps.gap_vartime_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec lottery.fraction.Fraction) (u : lottery.fraction.Fraction)
  (gap : Std.U32) (bound : Std.U64) :
  Result Std.U32
  := do
  loop
    (fun (iter1, gap1, bound1) => lottery.gap.Gaps.gap_vartime_loop.body v u
      iter1 gap1 bound1)
    (iter, gap, bound)

/-- [table_vrf::lottery::gap::{table_vrf::lottery::gap::Gaps}::gap_vartime]:
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
def _root_.table_vrf.lottery.gap.Gaps.gap_vartime
  (self : lottery.gap.Gaps) (u : lottery.fraction.Fraction) :
  Result Std.U32
  := do
  let i := alloc.vec.Vec.len self.powers
  lottery.gap.Gaps.gap_vartime_loop { start := 0#usize, «end» := i }
    self.powers u 0#u32 core.num.U64.MAX

end table_vrf
