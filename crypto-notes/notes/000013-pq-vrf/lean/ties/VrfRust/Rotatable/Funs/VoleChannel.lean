-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Receiver<R>}::new]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Receiver.new
  {R : Type} (ringRingInst : vole.ring.Ring R)
  (transcript : Array Std.U8 32#usize) (sent : alloc.vec.Vec arch.poly.Gf128)
  (pads : alloc.vec.Vec R) :
  Result (vole.channel.Receiver R)
  := do
  ok { transcript, sent, pads, read := 0#usize }

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Sender}::pad]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Sender.pad
  (self : vole.channel.Sender) (message : arch.poly.Gf128) :
  Result (Std.U128 × vole.channel.Sender)
  := do
  let i := alloc.vec.Vec.len self.sent
  let g ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arch.poly.Gf128)
      self.pads i
  let padded ← arch.poly.Gf128.add message g
  let v ← alloc.vec.Vec.push self.sent padded
  let i1 ← arch.poly.Gf128.bits padded
  ok (i1, { self with sent := v })

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Sender}::absorb]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Sender.absorb
  (self : vole.channel.Sender) (padded : Slice Std.U128) :
  Result (arch.poly.Gf128 × vole.channel.Sender)
  := do
  let (challenge, transcript) ← hash.inner self.transcript padded
  let g ← arch.poly.Gf128.new challenge
  ok (g, { self with transcript })

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Sender}::send_two]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Sender.send_two
  (self : vole.channel.Sender) (first : arch.poly.Gf128)
  (second : arch.poly.Gf128) :
  Result (arch.poly.Gf128 × vole.channel.Sender)
  := do
  let (first1, self1) ← vole.channel.Sender.pad self first
  let (second1, self2) ← vole.channel.Sender.pad self1 second
  let s ← lift (Array.to_slice (Array.make 2#usize [ first1, second1 ]))
  vole.channel.Sender.absorb self2 s

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Sender}::send_one]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Sender.send_one
  (self : vole.channel.Sender) (message : arch.poly.Gf128) :
  Result (arch.poly.Gf128 × vole.channel.Sender)
  := do
  let (padded, self1) ← vole.channel.Sender.pad self message
  let s ← lift (Array.to_slice (Array.make 1#usize [ padded ]))
  vole.channel.Sender.absorb self1 s

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Sender}::challenge]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Sender.challenge
  (self : vole.channel.Sender) :
  Result (arch.poly.Gf128 × vole.channel.Sender)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U128))
  vole.channel.Sender.absorb self s

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Receiver<R>}::unpad]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Receiver.unpad
  {R : Type} (ringRingInst : vole.ring.Ring R) (self : vole.channel.Receiver R)
  :
  Result ((Std.U128 × R) × (vole.channel.Receiver R))
  := do
  let padded ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arch.poly.Gf128)
      self.sent self.read
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice R) self.pads
      self.read
  let t1 ← ringRingInst.constant padded
  let message ← ringRingInst.plus t t1
  let i ← self.read + 1#usize
  let i1 ← arch.poly.Gf128.bits padded
  ok ((i1, message), { self with read := i })

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Receiver<R>}::absorb]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Receiver.absorb
  {R : Type} (ringRingInst : vole.ring.Ring R) (self : vole.channel.Receiver R)
  (padded : Slice Std.U128) :
  Result (arch.poly.Gf128 × (vole.channel.Receiver R))
  := do
  let (challenge, transcript) ← hash.inner self.transcript padded
  let g ← arch.poly.Gf128.new challenge
  ok (g, { self with transcript })

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Receiver<R>}::receive_two]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Receiver.receive_two
  {R : Type} (ringRingInst : vole.ring.Ring R) (self : vole.channel.Receiver R)
  :
  Result ((R × R × arch.poly.Gf128) × (vole.channel.Receiver R))
  := do
  let ((padded_first, first), self1) ←
    vole.channel.Receiver.unpad ringRingInst self
  let ((padded_second, second), self2) ←
    vole.channel.Receiver.unpad ringRingInst self1
  let s ←
    lift (Array.to_slice (Array.make 2#usize [ padded_first, padded_second ]))
  let (g, self3) ← vole.channel.Receiver.absorb ringRingInst self2 s
  ok ((first, second, g), self3)

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Receiver<R>}::receive_one]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Receiver.receive_one
  {R : Type} (ringRingInst : vole.ring.Ring R) (self : vole.channel.Receiver R)
  :
  Result ((R × arch.poly.Gf128) × (vole.channel.Receiver R))
  := do
  let ((padded, message), self1) ←
    vole.channel.Receiver.unpad ringRingInst self
  let s ← lift (Array.to_slice (Array.make 1#usize [ padded ]))
  let (g, self2) ← vole.channel.Receiver.absorb ringRingInst self1 s
  ok ((message, g), self2)

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Receiver<R>}::challenge]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Receiver.challenge
  {R : Type} (ringRingInst : vole.ring.Ring R) (self : vole.channel.Receiver R)
  :
  Result (arch.poly.Gf128 × (vole.channel.Receiver R))
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U128))
  vole.channel.Receiver.absorb ringRingInst self s

/-- [rotatable_vrf::vole::channel::{rotatable_vrf::vole::channel::Sender}::new]:
    Source: 'designs/d-sys-transparency/rust/src/vole/channel.rs' -/
def _root_.rotatable_vrf.vole.channel.Sender.new
  (transcript : Array Std.U8 32#usize) (pads : alloc.vec.Vec arch.poly.Gf128) :
  Result vole.channel.Sender
  := do
  let i := alloc.vec.Vec.len pads
  let v := alloc.vec.Vec.with_capacity arch.poly.Gf128 i
  ok { transcript, pads, sent := v }

end rotatable_vrf
