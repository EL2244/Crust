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

/-- [ascon_ring_vrf::params::SELECTOR_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.SELECTOR_BITS : Std.Usize := 11#usize

/-- [ascon_ring_vrf::params::RING_SIZE]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.RING_SIZE : Std.Usize := 1024#usize

/-- [ascon_ring_vrf::params::SELECTOR_LENGTHS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.params.SELECTOR_LENGTHS : Array Std.Usize 9#usize :=
  Array.make 9#usize [
    3#usize, 3#usize, 2#usize, 2#usize, 2#usize, 2#usize, 2#usize, 2#usize,
    2#usize
    ]

/-- [ascon_ring_vrf::params::DEGREE]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.DEGREE : Std.Usize := 9#usize

/-- [ascon_ring_vrf::params::WITNESS_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.params.WITNESS_BITS : Result Std.Usize := do
  let i ← 160#usize + 64#usize
  let i1 ← 3#usize * 320#usize
  let i2 ← i + i1
  i2 + params.SELECTOR_BITS

/-- [ascon_ring_vrf::params::WITNESS_WORDS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.WITNESS_WORDS : Std.Usize := 19#usize

/-- [ascon_ring_vrf::params::GROUPS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.GROUPS : Std.Usize := 11#usize

/-- [ascon_ring_vrf::params::INDEX_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.INDEX_BITS : Std.Usize := 11#usize

/-- [ascon_ring_vrf::params::CHALLENGE_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.params.CHALLENGE_BITS : Result Std.Usize :=
  params.GROUPS * params.INDEX_BITS

/-- [ascon_ring_vrf::params::POLYNOMIAL_MASKS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.params.POLYNOMIAL_MASKS : Result Std.Usize := params.DEGREE - 1#usize

/-- [ascon_ring_vrf::params::LINE_CHECKS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.LINE_CHECKS : Std.Usize := 4#usize

/-- [ascon_ring_vrf::params::MASKS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.params.MASKS : Result Std.Usize := do
  let i ← params.POLYNOMIAL_MASKS
  i + params.LINE_CHECKS

/-- [ascon_ring_vrf::params::PRODUCTS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.PRODUCTS : Std.Usize := 312#usize

/-- [ascon_ring_vrf::params::MAX_OPENED_SEEDS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.params.MAX_OPENED_SEEDS : Std.Usize := 106#usize

/-- [ascon_ring_vrf::params::GRINDING_BITS]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.params.GRINDING_BITS : Std.U32 := 9#u32

/-- [ascon_ring_vrf::params::COIN_BYTES]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.params.COIN_BYTES : Result Std.Usize := do
  let i ← 3#usize * 16#usize
  let i1 ← params.MASKS
  i + i1

end ascon_ring_vrf
