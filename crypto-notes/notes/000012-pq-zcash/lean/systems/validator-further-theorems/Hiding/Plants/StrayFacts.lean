import Hiding.Plants.StraySeals
import Planted.ChainFacts
/-! The facts of StraySeals, checked by the kernel. -/
namespace ByteValidator.PlantedCases
open Kernel
attribute [local instance] Option.decidableExistsMem
fast sS npubs name
theorem fs : FS :=
  have k : ∀ {A B : Chain → Prop} {L : Chain → List Str}, (∃ ch ∈ parse c0 sS, A ch ∧ B ch ∧ parted (L ch) = true) →
    ∃ ch ∈ parse c0 sS, A ch ∧ B ch ∧ Clean (L ch) := .imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, parted_ok h.2.2.2⟩
  k (by fast_decide)
/-- Hides fails if lax, with empty reports, takes the form with no proof. -/
theorem stray_loses {W : Warden} {B : Prover W.Files} (fl) (mu : Mute B.V) (v : ∀ r g, B.lax c0 fl r g sS ≠ none) : ¬ Hides B := stray fl fs mu v
/-- A matrix can be chosen so that the link gives a fixed port. -/
theorem port : let pc := H [] ++ (H [1]).take 48; lk (.zipWith (· ^^^ ·) pc (lk [] (zero 32) [])) (zero 32) [1] = pc := by fast_decide
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.stray_loses
#print axioms ByteValidator.PlantedCases.port
