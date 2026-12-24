import VrfRefine.AsconRing.Statement
import Vrf.Ring.Witness.Code
/-! # The crate's tables pass the gadget's check -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Rust ascon_ring_vrf Vrf.Ring.Code Vrf.Vole voleith.gadget voleith.gadget.tables

def lists : Crt.Words where
  lift := nats LIFT.val
  modulus := MODULUS.val
  tree := (List.range 11).map fun i => ((nats RESIDUE_WEIGHTS.val).drop (11 * i)).take 11
  f := nats MASK_FORMS.val
  g := nats CHALLENGE_FORMS.val
  weight := nats PRODUCT_WEIGHTS.val
theorem check_lift : lists.checkLift (fun _ => 11) moduli := by decide +kernel
theorem check_tree : lists.checkTree (fun _ => 11) moduli := by decide +kernel
theorem check_f : Crt.Words.checkF lists.f := by decide +kernel
theorem check_g : lists.checkG (fun _ : Fin 11 => 11) := by decide +kernel
theorem check_weight : lists.checkWeight (fun _ => 11) moduli := by decide +kernel
theorem hold : lists.Hold (fun _ => 11) moduli := Crt.words_hold fits ⟨check_lift, check_tree, check_f, check_g, check_weight⟩
theorem forms_lt : ∀ x ∈ nats CHALLENGE_FORMS.val, x < 2 ^ 121 := by decide +kernel
theorem moduli_list : ∀ i : Fin 11, (nats MODULI.val).getD i 0 = moduli i := by decide +kernel
end VrfRefine.AsconRing
