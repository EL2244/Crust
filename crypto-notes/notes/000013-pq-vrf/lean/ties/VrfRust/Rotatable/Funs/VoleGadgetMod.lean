-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.VoleGadgetTables
import VrfRust.Rotatable.Funs.VoleParams
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::gadget::PRODUCTS]
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.gadget.PRODUCTS : Std.Usize := 312#usize

/-- [rotatable_vrf::vole::gadget::product_weight]:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
def _root_.rotatable_vrf.vole.gadget.product_weight
  (product : Std.Usize) : Result arch.poly.Gf128 := do
  let i ← Array.index_usize vole.gadget.tables.PRODUCT_WEIGHTS product
  arch.poly.Gf128.new i

/-- [rotatable_vrf::vole::gadget::residue_weight]:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
def _root_.rotatable_vrf.vole.gadget.residue_weight
  (bit : Std.Usize) (j : Std.Usize) : Result arch.poly.Gf128 := do
  let i ← bit / vole.params.GROUP_BITS
  let i1 ← bit % vole.params.GROUP_BITS
  let i2 ← i1 + j
  let a ← Array.index_usize vole.gadget.tables.RESIDUE_WEIGHTS i
  let i3 ← Array.index_usize a i2
  arch.poly.Gf128.new i3

/-- [rotatable_vrf::vole::gadget::lift_column]:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
def _root_.rotatable_vrf.vole.gadget.lift_column (bit : Std.Usize) : Result arch.poly.Gf128 := do
  let i ← Array.index_usize vole.gadget.tables.LIFT bit
  arch.poly.Gf128.new i

/-- [rotatable_vrf::vole::gadget::SPARE_BITS]
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.vole.gadget.SPARE_BITS : Std.Usize := 7#usize

/-- [rotatable_vrf::vole::gadget::spare]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.gadget.spare_loop.body
  (coins : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (sum : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← vole.params.DELTA_BITS + i
    let bit ← bits.Bit.of_number coins i1
    let i2 ← Array.index_usize vole.gadget.tables.SPARE i
    let g ← arch.poly.Gf128.new i2
    let g1 ← field.gf128.Gf128.select g bit
    let sum1 ← arch.poly.Gf128.add sum g1
    ok (cont (iter1, sum1))

/-- [rotatable_vrf::vole::gadget::spare]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.gadget.spare_loop
  (iter : core.ops.range.Range Std.Usize) (coins : Std.U128)
  (sum : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, sum1) => vole.gadget.spare_loop.body coins iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::vole::gadget::spare]:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
def _root_.rotatable_vrf.vole.gadget.spare (coins : Std.U128) : Result arch.poly.Gf128 := do
  let sum ← field.gf128.Gf128.zero
  vole.gadget.spare_loop { start := 0#usize, «end» := vole.gadget.SPARE_BITS }
    coins sum

/-- [rotatable_vrf::vole::gadget::lift]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.gadget.lift_loop.body
  (residues : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (sum : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let g ← vole.gadget.lift_column i
    let b ← bits.Bit.of_number residues i
    let g1 ← field.gf128.Gf128.select g b
    let sum1 ← arch.poly.Gf128.add sum g1
    ok (cont (iter1, sum1))

/-- [rotatable_vrf::vole::gadget::lift]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.gadget.lift_loop
  (iter : core.ops.range.Range Std.Usize) (residues : Std.U128)
  (sum : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, sum1) => vole.gadget.lift_loop.body residues iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::vole::gadget::lift]:
    Source: 'designs/d-sys-transparency/rust/src/vole/gadget/mod.rs' -/
def _root_.rotatable_vrf.vole.gadget.lift (residues : Std.U128) : Result arch.poly.Gf128 := do
  let sum ← field.gf128.Gf128.zero
  vole.gadget.lift_loop { start := 0#usize, «end» := vole.params.DELTA_BITS }
    residues sum

end rotatable_vrf
