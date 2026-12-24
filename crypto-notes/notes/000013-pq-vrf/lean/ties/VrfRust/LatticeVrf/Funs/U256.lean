-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::u256::{impl core::clone::Clone for lattice_vrf::u256::U256}::clone]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreCloneClone.clone
  (self : u256.U256) : Result u256.U256 := do
  ok self

/-- Trait implementation: [lattice_vrf::u256::{impl core::clone::Clone for lattice_vrf::u256::U256}]
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
@[reducible]
def _root_.lattice_vrf.u256.U256.Insts.CoreCloneClone : core.clone.Clone u256.U256 := {
  clone := u256.U256.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::u256::{impl core::cmp::PartialEq<lattice_vrf::u256::U256> for lattice_vrf::u256::U256}::eq]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreCmpPartialEqU256.eq
  (self : u256.U256) (other : u256.U256) : Result Bool := do
  if self.high = other.high
  then ok (self.low = other.low)
  else ok false

/-- Trait implementation: [lattice_vrf::u256::{impl core::cmp::PartialEq<lattice_vrf::u256::U256> for lattice_vrf::u256::U256}]
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
@[reducible]
impl_def u256.U256.Insts.CoreCmpPartialEqU256 : core.cmp.PartialEq u256.U256
  u256.U256 := {
  eq := u256.U256.Insts.CoreCmpPartialEqU256.eq
  ne := core.cmp.PartialEq.ne.trait_default
    u256.U256.Insts.CoreCmpPartialEqU256
}

/-- [lattice_vrf::u256::{impl core::ops::bit::Shl<u32, lattice_vrf::u256::U256> for lattice_vrf::u256::U256}::shl]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreOpsBitShlU32U256.shl
  (self : u256.U256) (count : Std.U32) : Result u256.U256 := do
  if count = 0#u32
  then ok self
  else
    if count < 128#u32
    then
      let i ← self.low <<< count
      let i1 ← self.high <<< count
      let i2 ← 128#u32 - count
      let i3 ← self.low >>> i2
      let i4 ← lift (i1 ||| i3)
      ok { high := i4, low := i }
    else
      let i ← count - 128#u32
      let i1 ← self.low <<< i
      ok { high := i1, low := 0#u128 }

/-- [lattice_vrf::u256::{impl core::ops::arith::Add<lattice_vrf::u256::U256, lattice_vrf::u256::U256> for lattice_vrf::u256::U256}::add]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreOpsArithAddU256U256.add
  (self : u256.U256) (other : u256.U256) : Result u256.U256 := do
  let (low, carry) ← lift (core.num.U128.overflowing_add self.low other.low)
  let i ← lift (core.num.U128.wrapping_add self.high other.high)
  let i1 ← lift (UScalar.cast_fromBool .U128 carry)
  let high ← lift (core.num.U128.wrapping_add i i1)
  ok { high, low }

/-- [lattice_vrf::u256::{impl core::convert::From<i64> for lattice_vrf::u256::U256}::from]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreConvertFromI64.from
  (x : Std.I64) : Result u256.U256 := do
  let x1 ← lift (IScalar.cast .I128 x)
  let i ← lift (IScalar.hcast .U128 x1)
  let i1 ← x1 >>> 127#i32
  let i2 ← lift (IScalar.hcast .U128 i1)
  ok { high := i2, low := i }

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::ONE]
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.u256.U256.ONE : u256.U256 := { high := 0#u128, low := 1#u128 }

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::ZERO]
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.u256.U256.ZERO : u256.U256 := { high := 0#u128, low := 0#u128 }

/-- [lattice_vrf::u256::{impl core::ops::bit::Shr<u32, lattice_vrf::u256::U256> for lattice_vrf::u256::U256}::shr]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreOpsBitShrU32U256.shr
  (self : u256.U256) (count : Std.U32) : Result u256.U256 := do
  if count = 0#u32
  then ok self
  else
    if count < 128#u32
    then
      let i ← self.low >>> count
      let i1 ← 128#u32 - count
      let i2 ← self.high <<< i1
      let i3 ← lift (i ||| i2)
      let i4 ← self.high >>> count
      ok { high := i4, low := i3 }
    else
      let i ← count - 128#u32
      let i1 ← self.high >>> i
      ok { high := 0#u128, low := i1 }

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::bits]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.bits
  (self : u256.U256) (start : Std.U32) (count : Std.U32) : Result Std.U64 := do
  let u ← u256.U256.Insts.CoreOpsBitShrU32U256.shr self start
  let i ← lift (UScalar.cast .U64 u.low)
  let i1 ← 1#u64 <<< count
  let i2 ← i1 - 1#u64
  ok (i &&& i2)

/-- [lattice_vrf::u256::{impl core::ops::arith::Sub<lattice_vrf::u256::U256, lattice_vrf::u256::U256> for lattice_vrf::u256::U256}::sub]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreOpsArithSubU256U256.sub
  (self : u256.U256) (other : u256.U256) : Result u256.U256 := do
  let (low, borrow) ← lift (core.num.U128.overflowing_sub self.low other.low)
  let i ← lift (core.num.U128.wrapping_sub self.high other.high)
  let i1 ← lift (UScalar.cast_fromBool .U128 borrow)
  let high ← lift (core.num.U128.wrapping_sub i i1)
  ok { high, low }

/-- [lattice_vrf::u256::{impl core::convert::From<u128> for lattice_vrf::u256::U256}::from]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreConvertFromU128.from
  (low : Std.U128) : Result u256.U256 := do
  ok { high := 0#u128, low }

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::product]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.product (a : Std.U128) (b : Std.U128) : Result u256.U256 := do
  let i ← lift (UScalar.cast .U64 a)
  let a0 ← lift (UScalar.cast .U128 i)
  let a1 ← a >>> 64#i32
  let i1 ← lift (UScalar.cast .U64 b)
  let b0 ← lift (UScalar.cast .U128 i1)
  let b1 ← b >>> 64#i32
  let i2 ← a0 * b1
  let u ← u256.U256.Insts.CoreConvertFromU128.from i2
  let i3 ← a1 * b0
  let u1 ← u256.U256.Insts.CoreConvertFromU128.from i3
  let middle ← u256.U256.Insts.CoreOpsArithAddU256U256.add u u1
  let i4 ← a0 * b0
  let i5 ← a1 * b1
  let u2 ← u256.U256.Insts.CoreOpsBitShlU32U256.shl middle 64#u32
  u256.U256.Insts.CoreOpsArithAddU256U256.add { high := i5, low := i4 } u2

/-- [lattice_vrf::u256::{impl core::ops::arith::Mul<lattice_vrf::u256::U256, lattice_vrf::u256::U256> for lattice_vrf::u256::U256}::mul]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreOpsArithMulU256U256.mul
  (self : u256.U256) (other : u256.U256) : Result u256.U256 := do
  let u ← u256.U256.product self.low other.low
  let i ← lift (core.num.U128.wrapping_mul self.low other.high)
  let i1 ← lift (core.num.U128.wrapping_add u.high i)
  let i2 ← lift (core.num.U128.wrapping_mul self.high other.low)
  let high ← lift (core.num.U128.wrapping_add i1 i2)
  ok { u with high }

/-- [lattice_vrf::u256::{impl core::convert::From<u64> for lattice_vrf::u256::U256}::from]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.Insts.CoreConvertFromU64.from
  (x : Std.U64) : Result u256.U256 := do
  let i ← lift (UScalar.cast .U128 x)
  ok { high := 0#u128, low := i }

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::round_down]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.round_down
  (self : u256.U256) (bits : Std.U32) : Result u256.U256 := do
  let u ← u256.U256.Insts.CoreOpsBitShrU32U256.shr self bits
  u256.U256.Insts.CoreOpsBitShlU32U256.shl u bits

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::to_le_bytes]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.to_le_bytes
  (self : u256.U256) : Result (Array Std.U8 32#usize) := do
  let bytes := Array.repeat 32#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := 16#usize }
  let a ← lift (core.num.U128.to_le_bytes self.low)
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let bytes1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bytes1
      { start := 16#usize }
  let a1 ← lift (core.num.U128.to_le_bytes self.high)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::truncate]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.truncate
  (self : u256.U256) (bits : Std.U32) : Result u256.U256 := do
  let i ← 256#u32 - bits
  let u ← u256.U256.Insts.CoreOpsBitShlU32U256.shl self i
  let i1 ← 256#u32 - bits
  u256.U256.Insts.CoreOpsBitShrU32U256.shr u i1

/-- [lattice_vrf::u256::{lattice_vrf::u256::U256}::from_le_bytes]:
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
def _root_.lattice_vrf.u256.U256.from_le_bytes
  (bytes : Array Std.U8 32#usize) : Result u256.U256 := do
  let low := Array.repeat 16#usize 0#u8
  let high := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut low)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := 16#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut high)
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bytes
      { start := 16#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let low1 := to_slice_mut_back s2
  let i ← lift (core.num.U128.from_le_bytes low1)
  let high1 := to_slice_mut_back1 s5
  let i1 ← lift (core.num.U128.from_le_bytes high1)
  ok { high := i1, low := i }

end lattice_vrf
