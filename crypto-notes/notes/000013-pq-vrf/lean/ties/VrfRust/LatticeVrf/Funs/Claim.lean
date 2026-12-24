-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Function
import VrfRust.LatticeVrf.Funs.Pack
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.U256
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::claim::{impl core::clone::Clone for lattice_vrf::claim::Claim}::clone]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.Claim.Insts.CoreCloneClone.clone
  (self : claim.Claim) : Result claim.Claim := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.bytes
  let a ←
    core.array.CloneArray.clone u256.U256.Insts.CoreCloneClone self.centres
  ok { bytes := v, centres := a }

/-- [lattice_vrf::claim::{impl core::cmp::PartialEq<lattice_vrf::claim::Claim> for lattice_vrf::claim::Claim}::eq]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.Claim.Insts.CoreCmpPartialEqClaim.eq
  (self : claim.Claim) (other : claim.Claim) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.bytes
      other.bytes
  if b
  then
    core.array.equality.PartialEqArray.eq u256.U256.Insts.CoreCmpPartialEqU256
      self.centres other.centres
  else ok false

/-- [lattice_vrf::claim::places]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.places (length : Std.Usize) : Result Std.Usize := do
  let i ← 8#usize * length
  i / params.SCALARS

/-- [lattice_vrf::claim::centre]: loop body 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.claim.centre_loop.body
  (bytes : Slice Std.U8) (i : Std.Usize) (places : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (leading : u256.U256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × u256.U256) u256.U256)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leading)
  | some k =>
    let i1 ← i + 1#usize
    let i2 ← i1 * places
    let i3 ← i2 - 1#usize
    let i4 ← i3 - k
    let bit ← pack.unpack bytes i4 1#usize
    let u ← u256.U256.Insts.CoreOpsBitShlU32U256.shl leading 1#u32
    let u1 ← u256.U256.Insts.CoreConvertFromI64.from bit
    let leading1 ← u256.U256.Insts.CoreOpsArithAddU256U256.add u u1
    ok (cont (iter1, leading1))

/-- [lattice_vrf::claim::centre]: loop 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop]
def _root_.lattice_vrf.claim.centre_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (i : Std.Usize) (places : Std.Usize) (leading : u256.U256) :
  Result u256.U256
  := do
  loop
    (fun (iter1, leading1) => claim.centre_loop.body bytes i places iter1
      leading1)
    (iter, leading)

/-- [lattice_vrf::claim::centre]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.centre
  (bytes : Slice Std.U8) (i : Std.Usize) : Result u256.U256 := do
  let i1 := Slice.len bytes
  let places ← claim.places i1
  let leading ←
    claim.centre_loop { start := 0#usize, «end» := places } bytes i places
      u256.U256.ZERO
  let u ← u256.U256.Insts.CoreOpsBitShlU32U256.shl leading 1#u32
  let u1 ← u256.U256.Insts.CoreOpsArithAddU256U256.add u u256.U256.ONE
  let i2 ← lift (UScalar.cast .U32 places)
  let i3 ← params.VALUE_BITS - i2
  let i4 ← i3 - 1#u32
  u256.U256.Insts.CoreOpsBitShlU32U256.shl u1 i4

/-- [lattice_vrf::claim::prefix]: loop body 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.claim.prefix_loop.body
  (value : Array u256.U256 4#usize) (places : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bits : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some k =>
    let i ← k % places
    let i1 ← places - i
    let i2 ← lift (UScalar.cast .U32 i1)
    let place ← params.VALUE_BITS - i2
    let i3 ← k / places
    let u ← Array.index_usize value i3
    let i4 ← u256.U256.bits u place 1#u32
    let i5 ← lift (UScalar.hcast .I64 i4)
    let bits1 ← alloc.vec.Vec.push bits i5
    ok (cont (iter1, bits1))

/-- [lattice_vrf::claim::prefix]: loop 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop]
def _root_.lattice_vrf.claim.prefix_loop
  (iter : core.ops.range.Range Std.Usize) (value : Array u256.U256 4#usize)
  (places : Std.Usize) (bits : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, bits1) => claim.prefix_loop.body value places iter1 bits1)
    (iter, bits)

/-- [lattice_vrf::claim::prefix]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.prefix
  (value : Array u256.U256 4#usize) (length : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let places ← claim.places length
  let i ← params.SCALARS * places
  let bits ←
    claim.prefix_loop { start := 0#usize, «end» := i } value places
      (alloc.vec.Vec.new Std.I64)
  let s := alloc.vec.Vec.deref bits
  pack.pack (alloc.vec.Vec.new Std.U8) s 1#usize

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::from_bytes]: loop body 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.claim.Claim.from_bytes_loop.body
  (bytes : Slice Std.U8) (slack : u256.U256)
  (iter : core.ops.range.Range Std.Usize) (centres : Array u256.U256 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array u256.U256
    4#usize)) (core.result.Result claim.Claim error.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
    ok (done (core.result.Result.Ok { bytes := v, centres }))
  | some i =>
    let v ← claim.centre bytes i
    let u ← u256.U256.Insts.CoreOpsArithSubU256U256.sub v slack
    let u1 ← function.scale_to_digits u
    let u2 ← u256.U256.Insts.CoreOpsArithAddU256U256.add v slack
    let u3 ← function.scale_to_digits u2
    let b ←
      core.cmp.PartialEq.ne.trait_default u256.U256.Insts.CoreCmpPartialEqU256
        u1 u3
    if b
    then ok (done (core.result.Result.Err error.Error.UnclearClaim))
    else let a ← Array.update centres i v
         ok (cont (iter1, a))

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::from_bytes]: loop 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop]
def _root_.lattice_vrf.claim.Claim.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (slack : u256.U256) (centres : Array u256.U256 4#usize) :
  Result (core.result.Result claim.Claim error.Error)
  := do
  loop
    (fun (iter1, centres1) => claim.Claim.from_bytes_loop.body bytes slack
      iter1 centres1)
    (iter, centres)

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::from_bytes]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.Claim.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result claim.Claim error.Error)
  := do
  let b ← core.slice.Slice.is_empty bytes
  if b
  then ok (core.result.Result.Err error.Error.ProofLength)
  else
    let i := Slice.len bytes
    if i > params.MAX_CLAIM_BYTES
    then ok (core.result.Result.Err error.Error.ProofLength)
    else
      let i1 := Slice.len bytes
      let i2 ← claim.places i1
      let i3 ← lift (UScalar.cast .U32 i2)
      let i4 ← params.VALUE_BITS - i3
      let i5 ← i4 + params.SLACK_BITS
      let slack ← u256.U256.Insts.CoreOpsBitShlU32U256.shl u256.U256.ONE i5
      let centres := Array.repeat 4#usize u256.U256.ZERO
      claim.Claim.from_bytes_loop { start := 0#usize, «end» := params.SCALARS }
        bytes slack centres

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::shortest]: loop body 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.claim.Claim.shortest_loop.body
  (value : Array u256.U256 4#usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option claim.Claim))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some length =>
    let v ← claim.prefix value length
    let s := alloc.vec.Vec.deref v
    let r ← claim.Claim.from_bytes s
    match r with
    | core.result.Result.Ok claim1 => ok (done (some claim1))
    | core.result.Result.Err _ => ok (cont iter1)

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::shortest]: loop 0:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
@[rust_loop]
def _root_.lattice_vrf.claim.Claim.shortest_loop
  (iter : core.ops.range.Range Std.Usize) (value : Array u256.U256 4#usize) :
  Result (Option claim.Claim)
  := do
  loop
    (fun iter1 => claim.Claim.shortest_loop.body value iter1)
    iter

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::shortest]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.Claim.shortest
  (value : Array u256.U256 4#usize) : Result (Option claim.Claim) := do
  let i ← params.MAX_CLAIM_BYTES + 1#usize
  claim.Claim.shortest_loop { start := 1#usize, «end» := i } value

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::as_bytes]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.Claim.as_bytes (self : claim.Claim) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.bytes)

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::centres]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.Claim.impl.centres
  (self : claim.Claim) : Result (Array u256.U256 4#usize) := do
  ok self.centres

/-- [lattice_vrf::claim::{lattice_vrf::claim::Claim}::unit_bits]:
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
def _root_.lattice_vrf.claim.Claim.unit_bits (self : claim.Claim) : Result Std.U32 := do
  let i := alloc.vec.Vec.len self.bytes
  let i1 ← claim.places i
  let i2 ← lift (UScalar.cast .U32 i1)
  params.VALUE_BITS - i2

end lattice_vrf
