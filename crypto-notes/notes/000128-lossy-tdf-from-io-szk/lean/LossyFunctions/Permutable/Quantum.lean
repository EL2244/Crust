import LossyFunctions.OneShot.Primitives
import LossyFunctions.Permutable.Family

/-!
# The same family is secure against quantum circuits
-/

namespace LossyFunctions
open Complexity Cryptography Shared

theorem QuantumModel.GeneratorExists.permutableFamily {M : QuantumModel} (h : M.GeneratorExists) :
    ∃ P : PermutableFamily, P.SecureAgainst M := by
  obtain ⟨G, fast, secure⟩ := h
  obtain ⟨P, size, loss, hsize, hloss, short, reduction⟩ := exists_permutableFamily fast
  refine ⟨P, subexponentially_of_loss secure (fun _ _ _ _ _ h hS hε => h.mono hS hε)
    (fun _ _ _ _ _ h hS hε m le y y' next => (h m le y y' next).mono hS hε) ((PolyBounded.const 13).mul hsize) hloss
    fun k S ε large random m le y y' next D hD => ?_⟩
  have := short k m
  exact reduction k m le y y' next D ε large (QuantumModel.fools (random.mono (by simp; omega) le_rfl) hD)

end LossyFunctions
