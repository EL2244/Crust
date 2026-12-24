-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::function::{ascon_ring_vrf::function::Key<L>}::start]:
    Source: 'designs/d-ring/rust/src/function.rs' -/
def _root_.ascon_ring_vrf.function.Key.start
  {L : Type} (vrf_primitivesasconLaneInst : vrf_primitives.ascon.Lane L)
  (self : function.Key L) (point : vrf_primitives.ascon.State L) :
  Result (vrf_primitives.ascon.State L)
  := do
  let zero ← vrf_primitivesasconLaneInst.from_bits 0#u64
  vrf_primitives.ascon.State.xor vrf_primitivesasconLaneInst point
    (Array.make 5#usize [ self.k1, zero, self.k3, zero, self.k2 ])

/-- [ascon_ring_vrf::function::{ascon_ring_vrf::function::Key<L>}::output_lanes]:
    Source: 'designs/d-ring/rust/src/function.rs' -/
def _root_.ascon_ring_vrf.function.Key.output_lanes
  {L : Type} (vrf_primitivesasconLaneInst : vrf_primitives.ascon.Lane L)
  (self : function.Key L) :
  Result (vrf_primitives.ascon.State L)
  := do
  let zero ← vrf_primitivesasconLaneInst.from_bits 0#u64
  ok (Array.make 5#usize [ zero, zero, zero, self.k1, self.k2 ])

/-- [ascon_ring_vrf::function::{ascon_ring_vrf::function::Key<L>}::finish]:
    Source: 'designs/d-ring/rust/src/function.rs' -/
def _root_.ascon_ring_vrf.function.Key.finish
  {L : Type} (vrf_primitivesasconLaneInst : vrf_primitives.ascon.Lane L)
  (self : function.Key L) (state : vrf_primitives.ascon.State L)
  (rounds : Std.Usize) :
  Result (vrf_primitives.ascon.State L)
  := do
  let mask ← function.Key.output_lanes vrf_primitivesasconLaneInst self
  let mask1 ←
    vrf_primitives.ascon.State.linear vrf_primitivesasconLaneInst mask
  let s ←
    vrf_primitives.ascon.State.forwards vrf_primitivesasconLaneInst state
      rounds vrf_primitives.ascon.ROUNDS
  vrf_primitives.ascon.State.xor vrf_primitivesasconLaneInst s mask1

/-- [ascon_ring_vrf::function::{ascon_ring_vrf::function::Key<L>}::apply]:
    Source: 'designs/d-ring/rust/src/function.rs' -/
def _root_.ascon_ring_vrf.function.Key.apply
  {L : Type} (vrf_primitivesasconLaneInst : vrf_primitives.ascon.Lane L)
  (self : function.Key L) (point : vrf_primitives.ascon.State L) :
  Result (vrf_primitives.ascon.State L)
  := do
  let s ← function.Key.start vrf_primitivesasconLaneInst self point
  function.Key.finish vrf_primitivesasconLaneInst self s 0#usize

end ascon_ring_vrf
