-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

/-- The calls that leave the translated code. -/
class Ext where
  /-- ascon_vrf::oracle::second_matrix -/
  oracle_second_matrix : Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- ascon_vrf::oracle::first_matrix -/
  oracle_first_matrix : Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- ascon_vrf::oracle::key_point -/
  oracle_key_point : Slice Std.U8 → Result (Array Std.U8 40#usize)
  /-- ascon_vrf::oracle::keystream -/
  oracle_keystream : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize → Std.U128 → Std.Usize → Result (alloc.vec.Vec primitives.backend.chosen.Block)
  /-- ascon_vrf::oracle::aes256 -/
  oracle_aes256 : Array Std.U8 32#usize → Result (vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize)
  /-- ascon_vrf::oracle::input_point -/
  oracle_input_point : Array Std.U8 56#usize → Slice Std.U8 → Result (Array Std.U8 40#usize)
  /-- ascon_vrf::oracle::encrypt128 -/
  oracle_encrypt128 : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize → primitives.backend.chosen.Block → Result primitives.backend.chosen.Block
  /-- ascon_vrf::oracle::aes128 -/
  oracle_aes128 : primitives.backend.chosen.Block → Result (vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize)
  /-- ascon_vrf::oracle::coins -/
  oracle_coins : Array Std.U8 32#usize → Array Std.U8 16#usize → Result (Array Std.U8 32#usize)
  /-- ascon_vrf::oracle::encrypt256 -/
  oracle_encrypt256 : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize → primitives.backend.chosen.Block → Result primitives.backend.chosen.Block
  /-- ascon_vrf::oracle::digest -/
  oracle_digest : Slice Std.U8 → Result (Array Std.U8 256#usize)
  /-- ascon_vrf::oracle::encrypt128_all -/
  oracle_encrypt128_all : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize → Slice primitives.backend.chosen.Block → Result (Slice primitives.backend.chosen.Block)
  /-- ascon_vrf::oracle::encrypt256_counters -/
  oracle_encrypt256_counters : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize → Std.U128 → Result (Array primitives.backend.chosen.Block 8#usize)
  /-- ascon_vrf::oracle::challenge -/
  oracle_challenge : Array Std.U8 32#usize → Array Std.U8 4#usize → Result (Array Std.U8 16#usize)
  /-- ascon_vrf::oracle::third_message -/
  oracle_third_message : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- ascon_vrf::oracle::second_message -/
  oracle_second_message : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- ascon_vrf::oracle::first_message -/
  oracle_first_message : Array Std.U8 32#usize → Array Std.U8 256#usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- ascon_vrf::oracle::salt -/
  oracle_salt : Slice Std.U8 → Array Std.U8 56#usize → Slice Std.U8 → Array Std.U8 40#usize → Result (Array Std.U8 32#usize)
  /-- ascon_vrf::oracle::output -/
  oracle_output : Array Std.U8 56#usize → Slice Std.U8 → Array Std.U8 40#usize → Result (Array Std.U8 32#usize)

variable [X : Ext]

def _root_.ascon_vrf.oracle.second_matrix := @X.oracle_second_matrix

def _root_.ascon_vrf.oracle.first_matrix := @X.oracle_first_matrix

def _root_.ascon_vrf.oracle.key_point := @X.oracle_key_point

def _root_.ascon_vrf.oracle.keystream := @X.oracle_keystream

def _root_.ascon_vrf.oracle.aes256 := @X.oracle_aes256

def _root_.ascon_vrf.oracle.input_point := @X.oracle_input_point

def _root_.ascon_vrf.oracle.encrypt128 := @X.oracle_encrypt128

def _root_.ascon_vrf.oracle.aes128 := @X.oracle_aes128

def _root_.ascon_vrf.oracle.coins := @X.oracle_coins

def _root_.ascon_vrf.oracle.encrypt256 := @X.oracle_encrypt256

def _root_.ascon_vrf.oracle.digest := @X.oracle_digest

def _root_.ascon_vrf.oracle.encrypt128_all := @X.oracle_encrypt128_all

def _root_.ascon_vrf.oracle.encrypt256_counters := @X.oracle_encrypt256_counters

def _root_.ascon_vrf.oracle.challenge := @X.oracle_challenge

def _root_.ascon_vrf.oracle.third_message := @X.oracle_third_message

def _root_.ascon_vrf.oracle.second_message := @X.oracle_second_message

def _root_.ascon_vrf.oracle.first_message := @X.oracle_first_message

def _root_.ascon_vrf.oracle.salt := @X.oracle_salt

def _root_.ascon_vrf.oracle.output := @X.oracle_output

end ascon_vrf
