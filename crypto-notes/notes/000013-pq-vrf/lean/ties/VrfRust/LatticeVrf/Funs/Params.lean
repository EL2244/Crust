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

/-- [lattice_vrf::params::SCALARS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.SCALARS : Std.Usize := 4#usize

/-- [lattice_vrf::params::VALUE_BITS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.VALUE_BITS : Std.U32 := 200#u32

/-- [lattice_vrf::params::MAX_CLAIM_BYTES]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.MAX_CLAIM_BYTES : Std.Usize := 99#usize

/-- [lattice_vrf::params::SLACK_BITS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.SLACK_BITS : Std.U32 := 13#u32

/-- [lattice_vrf::params::COFACTOR]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.COFACTOR : Std.U64 := 45045#u64

/-- [lattice_vrf::params::DIGIT_BITS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.DIGIT_BITS : Std.U32 := 34#u32

/-- [lattice_vrf::ring::DEGREE]
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ring.DEGREE : Std.Usize := 256#usize

/-- [lattice_vrf::params::SCALE_BITS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.SCALE_BITS : Std.U32 := 25#u32

/-- [lattice_vrf::params::FAN_LAYERS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.params.FAN_LAYERS : Array params.FanLayer 4#usize :=
  Array.make 4#usize [
    { number := 3#usize, radix := 4#usize, stride := 1#usize },
    { number := 4#usize, radix := 4#usize, stride := 4#usize },
    { number := 5#usize, radix := 4#usize, stride := 16#usize },
    { number := 6#usize, radix := 2#usize, stride := 64#usize }
    ]

/-- [lattice_vrf::params::PRIME]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.PRIME : Std.I64 := 281474305622017#i64

/-- [lattice_vrf::params::MAX_QUOTIENT]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.MAX_QUOTIENT : Std.I32 := 8388588#i32

/-- [lattice_vrf::params::RANKS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.params.RANKS : Array Std.Usize 7#usize :=
  Array.make 7#usize [
    3#usize, 4#usize, 9#usize, 9#usize, 9#usize, 9#usize, 36#usize
    ]

/-- [lattice_vrf::params::BINDING_ROWS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.BINDING_ROWS : Std.Usize := 8#usize

/-- [lattice_vrf::params::TESTS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.TESTS : Std.Usize := 128#usize

/-- [lattice_vrf::params::STRETCH_LAYERS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.params.STRETCH_LAYERS : Array params.StretchLayer 2#usize :=
  Array.make 2#usize [
    {
      number := 1#usize,
      modulus_bits := 15#u32,
      base_bits := 2#u32,
      digits := 6#u32,
      mask_factor := 5#i32,
      hint_step := 24#i32
    },
    {
      number := 2#usize,
      modulus_bits := 20#u32,
      base_bits := 4#u32,
      digits := 4#u32,
      mask_factor := 10#i32,
      hint_step := 48#i32
    }
    ]

/-- [lattice_vrf::params::STREAM_BYTES]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.params.STREAM_BYTES : Std.Usize := 2097152#usize

/-- [lattice_vrf::params::SHAPES]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.params.SHAPES : Array params.Shape 7#usize :=
  Array.make 7#usize [
    {
      rows := 24#usize,
      columns := 3#usize,
      modulus := 32768#i64,
      bits := 15#usize
    },
    {
      rows := 36#usize,
      columns := 4#usize,
      modulus := 1048576#i64,
      bits := 20#usize
    },
    {
      rows := 36#usize,
      columns := 9#usize,
      modulus := params.PRIME,
      bits := 48#usize
    },
    {
      rows := 36#usize,
      columns := 9#usize,
      modulus := params.PRIME,
      bits := 48#usize
    },
    {
      rows := 36#usize,
      columns := 9#usize,
      modulus := params.PRIME,
      bits := 48#usize
    },
    {
      rows := 72#usize,
      columns := 9#usize,
      modulus := params.PRIME,
      bits := 48#usize
    },
    {
      rows := params.BINDING_ROWS,
      columns := 36#usize,
      modulus := params.PRIME,
      bits := 48#usize
    }
    ]

/-- [lattice_vrf::params::PUBLIC_KEY_BYTES]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.params.PUBLIC_KEY_BYTES : Std.Usize := 323328#usize

/-- [lattice_vrf::params::HEAD_BYTES]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.HEAD_BYTES : Std.Usize := 311040#usize

/-- [lattice_vrf::params::FIRST_SECRET_WEIGHT]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.params.FIRST_SECRET_WEIGHT : Std.Usize := 512#usize

/-- [lattice_vrf::params::C_BOUND]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.C_BOUND : Std.I32 := 8#i32

/-- [lattice_vrf::params::Z_BOUND]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.Z_BOUND : Std.I32 := 190#i32

/-- [lattice_vrf::params::KAPPA]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.KAPPA : Std.U64 := 230#u64

/-- [lattice_vrf::params::MU_BITS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.MU_BITS : Std.U32 := 7#u32

/-- [lattice_vrf::params::BODY_BYTES]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.BODY_BYTES : Std.Usize := 852#usize

/-- [lattice_vrf::params::MAX_ATTEMPTS]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.params.MAX_ATTEMPTS : Std.U16 := 4096#u16

end lattice_vrf
