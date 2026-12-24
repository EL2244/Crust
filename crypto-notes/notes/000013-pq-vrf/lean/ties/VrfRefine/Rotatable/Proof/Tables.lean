import VrfRefine.Rotatable.Proof.Field
import Vrf.Vole.Gadget.Main
/-! # The kernel checks the constant tables -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Vrf.Vole.Crt vole.gadget.tables

/-- The depths and the moduli of the groups. -/
abbrev deep : Fin 11 → ℕ := depth 11 121
def listed : Fin 11 → ℕ := ![2053, 2071, 2091, 2093, 2119, 2147, 2149, 2161, 2171, 2189, 2197]
theorem listed_eq : (fun i : Fin 11 => (moduli (List.ofFn deep)).getD i 0) = listed := by
  have : moduli (List.ofFn deep) = _ := (List.getElem_map ..).symm.trans (List.getElem_of_eq moduli_sets (i := 4) (by simp [sets]))
  funext i; rw [this]; revert i; decide
def tables : Words := ⟨nats LIFT.val, SPARE.val[0]!.val, RESIDUE_WEIGHTS.val.map fun r => nats r.val, nats MASK_FORMS.val,
  nats DELTA_FORMS.val, nats PRODUCT_WEIGHTS.val⟩
theorem check_lift : tables.checkLift deep listed := by decide +kernel
theorem check_tree : tables.checkTree deep listed := by decide +kernel
theorem check_f : Words.checkF tables.f := by decide +kernel
theorem check_g : tables.checkG deep := by decide +kernel
theorem check_weight : tables.checkWeight deep listed := by decide +kernel
theorem check_spare : ∀ i < 7, SPARE.val[i]!.val = tables.modulus * 2 ^ i ∧ tables.modulus < 2 ^ 122 := by decide +kernel
theorem check_small : ∀ x ∈ tables.g, x < 2 ^ 121 := by decide +kernel
theorem tables_hold : tables.Hold deep fun i => (moduli (List.ofFn deep)).getD i 0 :=
  words_hold (fits_sets (11, 121) (by decide)).1 (listed_eq ▸ ⟨check_lift, check_tree, check_f, check_g, check_weight⟩)
end VrfRefine.Rotatable
