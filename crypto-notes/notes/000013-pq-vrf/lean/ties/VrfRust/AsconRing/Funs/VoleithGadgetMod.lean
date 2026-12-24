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

/-- [ascon_ring_vrf::voleith::gadget::MODULI]
    Source: 'designs/d-ring/rust/src/voleith/gadget/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.voleith.gadget.MODULI : Array Std.U64 11#usize :=
  Array.make 11#usize [
    2053#u64, 2071#u64, 2091#u64, 2093#u64, 2119#u64, 2147#u64, 2149#u64,
    2161#u64, 2171#u64, 2189#u64, 2197#u64
    ]

/-- [ascon_ring_vrf::voleith::gadget::MODULUS]
    Source: 'designs/d-ring/rust/src/voleith/gadget/mod.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.voleith.gadget.MODULUS : Std.U128 :=
  2759786360327384155861389183212917327#u128

end ascon_ring_vrf
