import Authority.Planted.Weak
import Validator.Planted.Facts
import Planted.KernelAes
/-! The facts on values of H, checked by the kernel, and the failures with no such hypothesis left. -/
set_option Elab.async false
namespace ByteValidator.PlantedCases
open Kernel
theorem cleanC {x} (h : spread (near c0 (chC x) (oA x) ++ (sC.calls ++ apubs (acct x))) ((oA x).kx c0 ++ c0.pid) (wd ((oA x).cm c0) 0) = true) : FactC x :=
  spread_ok h fun _ m => (List.mem_append.1 m).elim (fun m => (pubs_one m).imp_left (List.mem_append_left _)) fun m => .inl (List.mem_append_right _ m)
fast chC oA sC apubs acct Signed.calls Plan.calls txs bsD chD xD sD qD
theorem factC : FactC .pad := cleanC (by fast_decide)
/-- The fact of mute_bite at two words: one of a key, one of no known key. -/
theorem factKey : FactC (.key (vk (le 32 7)) (zero 64)) := cleanC (by fast_decide)
theorem factWord : FactC (.key ((H [1]).take 47 ++ [0]) (zero 64)) := cleanC (by fast_decide)
theorem factD : FactD := ⟨by fast_decide, by fast_decide, by fast_decide, parted_ok (by fast_decide)⟩
variable {W : Warden} (fl : W.Files)
theorem pad_loses (acc : ∀ r g, W.run c0 fl r g (bsC .pad (zero 32)) = some ⟨[], []⟩) : ¬ Theft W := pad_fails fl factC acc
theorem cap_loses (acc : ∀ r g, W.run c0 fl r g bsD = some ⟨[], []⟩) : ¬ Plans W := cap_fails fl factD acc
include fl in
theorem skip_loses (D) : ¬ Spend (ward W D fun _ _ _ => True) := skip_fails fl D factC
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.factKey
#print axioms ByteValidator.PlantedCases.factWord
#print axioms ByteValidator.PlantedCases.cap_loses
#print axioms ByteValidator.PlantedCases.skip_loses
