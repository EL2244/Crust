-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.Primitives.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

/-- [core::io::error::ErrorKind]
    Source: 'core/src/io/error.rs' -/
@[discriminant isize]
inductive core.io.error.ErrorKind where
| NotFound : core.io.error.ErrorKind
| PermissionDenied : core.io.error.ErrorKind
| ConnectionRefused : core.io.error.ErrorKind
| ConnectionReset : core.io.error.ErrorKind
| HostUnreachable : core.io.error.ErrorKind
| NetworkUnreachable : core.io.error.ErrorKind
| ConnectionAborted : core.io.error.ErrorKind
| NotConnected : core.io.error.ErrorKind
| AddrInUse : core.io.error.ErrorKind
| AddrNotAvailable : core.io.error.ErrorKind
| NetworkDown : core.io.error.ErrorKind
| BrokenPipe : core.io.error.ErrorKind
| AlreadyExists : core.io.error.ErrorKind
| WouldBlock : core.io.error.ErrorKind
| NotADirectory : core.io.error.ErrorKind
| IsADirectory : core.io.error.ErrorKind
| DirectoryNotEmpty : core.io.error.ErrorKind
| ReadOnlyFilesystem : core.io.error.ErrorKind
| FilesystemLoop : core.io.error.ErrorKind
| StaleNetworkFileHandle : core.io.error.ErrorKind
| InvalidInput : core.io.error.ErrorKind
| InvalidData : core.io.error.ErrorKind
| TimedOut : core.io.error.ErrorKind
| WriteZero : core.io.error.ErrorKind
| StorageFull : core.io.error.ErrorKind
| NotSeekable : core.io.error.ErrorKind
| QuotaExceeded : core.io.error.ErrorKind
| FileTooLarge : core.io.error.ErrorKind
| ResourceBusy : core.io.error.ErrorKind
| ExecutableFileBusy : core.io.error.ErrorKind
| Deadlock : core.io.error.ErrorKind
| CrossesDevices : core.io.error.ErrorKind
| TooManyLinks : core.io.error.ErrorKind
| InvalidFilename : core.io.error.ErrorKind
| ArgumentListTooLong : core.io.error.ErrorKind
| Interrupted : core.io.error.ErrorKind
| Unsupported : core.io.error.ErrorKind
| UnexpectedEof : core.io.error.ErrorKind
| OutOfMemory : core.io.error.ErrorKind
| InProgress : core.io.error.ErrorKind
| TooManyOpenFiles : core.io.error.ErrorKind
| InputOutputError : core.io.error.ErrorKind
| Other : core.io.error.ErrorKind
| Uncategorized : core.io.error.ErrorKind

/-- [rotatable_vrf::arch::block::Block]
    Source: 'designs/d-sys-transparency/rust/src/arch/block.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.block.Block := Array Std.U64 8#usize

/-- [rotatable_vrf::arch::poly::Gf128]
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.poly.Gf128 := Std.U128

/-- [rotatable_vrf::arch::poly::Unreduced]
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.poly.Unreduced := vrf_primitives.field.Unreduced

/-- [rotatable_vrf::list::circuit::Node]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
structure list.circuit.Node where
  kind : Std.U32
  left : Std.U32
  right : Std.U32
  depth : Std.U32

/-- [rotatable_vrf::list::circuit::Builder]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
structure list.circuit.Builder where
  nodes : alloc.vec.Vec list.circuit.Node
  users : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  row_bits : Std.Usize
  key_bits : Std.Usize

/-- [rotatable_vrf::field::gf320::Gf320]
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[reducible]
def _root_.rotatable_vrf.field.gf320.Gf320 := Array Std.U64 5#usize

/-- [rotatable_vrf::bits::Bit]
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[reducible]
def _root_.rotatable_vrf.bits.Bit := Std.U64

/-- [rotatable_vrf::ascon::KeySize]
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
@[discriminant isize]
inductive ascon.KeySize where
| Bits128 : ascon.KeySize
| Bits136 : ascon.KeySize

/-- [rotatable_vrf::ascon::Key]
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
structure ascon.Key where
  size : ascon.KeySize
  words : Array Std.U64 3#usize

/-- Trait declaration: [rotatable_vrf::vole::ring::Ring]
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
structure vole.ring.Ring (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  constant : arch.poly.Gf128 → Result Self
  plus : Self → Self → Result Self
  times : Self → Self → Result Self
  scale : Self → arch.poly.Gf128 → Result Self

/-- [rotatable_vrf::error::Error]
    Source: 'designs/d-sys-transparency/rust/src/error.rs' -/
@[discriminant isize]
inductive error.Error where
| BadLength : error.Error
| InvalidProof : error.Error
| SameParity : error.Error
| MixedKeySizes : error.Error
| BadShard : error.Error
| TooManyInputs : error.Error
| NoChallenge : error.Error
| Randomness : core.io.error.ErrorKind → error.Error

/-- [rotatable_vrf::vole::proof::Shape]
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
structure vole.proof.Shape where
  witness_bits : Std.Usize
  pads : Std.Usize

/-- [rotatable_vrf::vole::proof::Proof]
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
structure vole.proof.Proof where
  shape : vole.proof.Shape
  corrections : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  garbled : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  line_slopes : alloc.vec.Vec arch.poly.Gf128
  messages : alloc.vec.Vec arch.poly.Gf128
  coefficients : alloc.vec.Vec arch.poly.Gf128
  seeds : alloc.vec.Vec Std.U128
  hidden_commitments : alloc.vec.Vec (Array Std.U8 32#usize)
  challenge : Std.U128
  salt : Std.U128
  counter : Std.U32

/-- [rotatable_vrf::direct::KeyProof]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[reducible]
def _root_.rotatable_vrf.direct.KeyProof := vole.proof.Proof

/-- [rotatable_vrf::keys::Label]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.Label := Array Std.U8 40#usize

/-- [rotatable_vrf::direct::DirectProof]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
structure direct.DirectProof where
  labels : alloc.vec.Vec keys.Label
  proof : vole.proof.Proof

/-- [rotatable_vrf::vole::ring::Polynomial]
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
structure vole.ring.Polynomial where
  coefficients : Array arch.poly.Gf128 10#usize
  degree : Std.Usize

/-- [rotatable_vrf::vole::proof::First]
    Source: 'designs/d-sys-transparency/rust/src/vole/proof.rs' -/
structure vole.proof.First where
  salt : Std.U128
  layout : Array (Array Std.Usize 2#usize) 9#usize
  commitments : alloc.vec.Vec (Array Std.U8 32#usize)
  corrections : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  garbled : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [rotatable_vrf::vole::channel::Receiver]
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
structure vole.channel.Receiver (R : Type) where
  transcript : Array Std.U8 32#usize
  sent : alloc.vec.Vec arch.poly.Gf128
  pads : alloc.vec.Vec R
  read : Std.Usize

/-- Trait declaration: [rotatable_vrf::vole::Relation]
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
structure vole.Relation (Self : Type) (R : Type) where
  shape : Self → Result vole.proof.Shape
  first_hash : Self → vole.proof.First → Result (Array Std.U8 32#usize)
  constraints : Self → Slice R → vole.channel.Receiver R → Result
    ((alloc.vec.Vec R) × (vole.channel.Receiver R))

/-- [rotatable_vrf::vole::Prover]
    Source: 'designs/d-sys-transparency/rust/src/vole/mod.rs' -/
structure vole.Prover where
  salt : Std.U128
  tree : alloc.vec.Vec (Option Std.U128)
  first : vole.proof.First
  values : alloc.vec.Vec arch.poly.Gf128
  tags : alloc.vec.Vec arch.poly.Gf128
  line_slopes : alloc.vec.Vec arch.poly.Gf128
  second : Array Std.U8 32#usize

/-- [rotatable_vrf::vole::expansion::Expansion]
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
structure vole.expansion.Expansion where
  shape : vole.proof.Shape
  commitments : alloc.vec.Vec (Array Std.U8 32#usize)
  totals : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  rows : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- Trait declaration: [rotatable_vrf::rng::CryptoRng]
    Source: 'designs/d-sys-transparency/rust/src/rng.rs' -/
structure rng.CryptoRng (Self : Type) where
  fill : Self → Slice Std.U8 → Result ((core.result.Result Unit error.Error) ×
    Self × (Slice Std.U8))

/-- [rotatable_vrf::keys::Affine]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
structure keys.Affine where
  factor : field.gf320.Gf320
  offset : field.gf320.Gf320

/-- [rotatable_vrf::keys::PublicKey]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
structure keys.PublicKey where
  size : ascon.KeySize
  seed : Std.U128
  image : field.gf320.Gf320
  mask : keys.Affine

/-- [rotatable_vrf::keys::SecretKey]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
structure keys.SecretKey where
  key : ascon.Key
  «public» : keys.PublicKey

/-- [rotatable_vrf::direct::Knowledge]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
structure direct.Knowledge where
  key : keys.PublicKey

/-- [rotatable_vrf::keys::Parity]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[discriminant isize]
inductive keys.Parity where
| Even : keys.Parity
| Odd : keys.Parity

/-- [rotatable_vrf::direct::Lookup]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
structure direct.Lookup where
  key : keys.PublicKey
  pairs : alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize)

/-- [rotatable_vrf::list::bitslice::Planes]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
structure list.bitslice.Planes where
  low : Array arch.block.Block 64#usize
  high : Array arch.block.Block 64#usize

/-- [rotatable_vrf::list::bitslice::Tables]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.bitslice.Tables := Array (Array arch.block.Block 64#usize) 4#usize

/-- [rotatable_vrf::list::bitslice::Combination]
    Source: 'designs/d-sys-transparency/rust/src/list/bitslice.rs' -/
structure list.bitslice.Combination where
  subsets : alloc.vec.Vec (Array (Array (Array Std.U8 4#usize) 64#usize)
    2#usize)

/-- [rotatable_vrf::list::circuit::Layer]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
structure list.circuit.Layer where
  ands : alloc.vec.Vec Std.U32
  xors : alloc.vec.Vec Std.U32

/-- [rotatable_vrf::list::circuit::Circuit]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
structure list.circuit.Circuit where
  nodes : alloc.vec.Vec list.circuit.Node
  layers : alloc.vec.Vec list.circuit.Layer
  row_bits : Std.Usize
  key_bits : Std.Usize
  outputs : alloc.vec.Vec Std.U32

/-- [rotatable_vrf::vole::channel::Sender]
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
structure vole.channel.Sender where
  transcript : Array Std.U8 32#usize
  pads : alloc.vec.Vec arch.poly.Gf128
  sent : alloc.vec.Vec arch.poly.Gf128

/-- [rotatable_vrf::list::trace::Instruction]
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
structure list.trace.Instruction where
  kind : Std.U32
  left : Std.U32
  right : Std.U32
  target : Std.U32
  keep : Bool

/-- [rotatable_vrf::list::rows::Rows]
    Source: 'designs/d-sys-transparency/rust/src/list/rows.rs' -/
structure list.rows.Rows where
  columns : alloc.vec.Vec arch.block.Block
  width : Std.Usize
  log_len : Std.Usize

/-- [rotatable_vrf::list::trace::Trace]
    Source: 'designs/d-sys-transparency/rust/src/list/trace.rs' -/
structure list.trace.Trace where
  program : alloc.vec.Vec list.trace.Instruction
  registers : Std.Usize
  columns : alloc.vec.Vec Std.Usize
  width : Std.Usize
  values : alloc.vec.Vec (Array arch.block.Block 4#usize)

/-- [rotatable_vrf::list::prover::Folded]
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
structure list.prover.Folded where
  operands : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)
  linear : alloc.vec.Vec arch.poly.Gf128

/-- [rotatable_vrf::list::prover::Summand]
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
structure list.prover.Summand where
  operands : alloc.vec.Vec Std.Usize
  gate_operands : alloc.vec.Vec (Array Std.Usize 2#usize)
  gate_weights : alloc.vec.Vec arch.poly.Gf128
  linear : alloc.vec.Vec (Array arch.poly.Gf128 512#usize)

/-- [rotatable_vrf::list::prover::Claim]
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
structure list.prover.Claim where
  point : alloc.vec.Vec arch.poly.Gf128
  value : arch.poly.Gf128

/-- [rotatable_vrf::rotation::RotationProof]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[reducible]
def _root_.rotatable_vrf.rotation.RotationProof := vole.proof.Proof

/-- [rotatable_vrf::rotation::Rotation]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
structure rotation.Rotation where
  odd : keys.PublicKey
  even : keys.PublicKey
  old_parity : keys.Parity
  circuit : list.circuit.Circuit
  circuit_digest : Array Std.U8 32#usize

/-- [rotatable_vrf::rotation::Shard]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
structure rotation.Shard where
  rotation : rotatable_vrf.rotation.Rotation
  rows : list.rows.Rows
  rows_digest : Array Std.U8 32#usize

/-- [rotatable_vrf::rotation::Rotator]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
structure rotation.Rotator where
  old : keys.SecretKey
  new : keys.SecretKey
  remask : keys.Affine
  rotation : rotatable_vrf.rotation.Rotation
  trace : list.trace.Trace

end rotatable_vrf
