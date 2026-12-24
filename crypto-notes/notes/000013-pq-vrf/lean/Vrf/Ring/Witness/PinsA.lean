import Vrf.Ring.Proof.FiguresCode
import Vrf.Ring.Proof.Called
import Vrf.Ring.Proof.SharedAscon
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Fintype Vrf.Vole
/-- Pin: a frame has its set's numbers. -/
theorem presets_pin :
    ∀ p : Preset, p.frame.cap = p.cap ∧ p.frame.dm = p.d - 1 ∧ p.frame.G.τ = p.τ ∧ p.frame.z.den = 2 ^ p.work * p.frame.z.num ∧
      p.frame.z.counters = 2 ^ 32 :=
  fun p => ⟨rfl, rfl, rfl, (pow_add ..).trans (mul_comm ..), rfl⟩
/-- Pin: the code makes eight calls for R and for χ. -/
theorem calls_pin (S : Setup) (ℓ : S.Lanes) (X M : Type) (h p p') :
    Setup.Hash.calls (S := S) (ℓ := ℓ) (X := X) (M := M) (.rest ⟨.one h, p⟩) = 8 ∧
    Setup.Hash.calls (S := S) (ℓ := ℓ) (X := X) (M := M) (.rest ⟨.chi h, p'⟩) = 8 := ⟨rfl, rfl⟩
end Vrf.Ring.Witness
