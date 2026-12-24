import Games.VCVio.N000016
import Proof.Claims.Bytes
/-! The bounds of note 000016 for DERIVE, against all of VCVio's distinguishers. -/
open HashToGroup.Game HashToGroup
namespace Games.VCVio.N000016
variable (M : Type) [DecidableEq M]

/-- However VCVio draws from the three types, q queries tell the two worlds apart with advantage at most q ε. -/
def Bounds {X Y Ω : Type} (f : X → Y) (sample : Y → Ω → X) (ε : ℝ) : Prop :=
  ∀ [SampleableType X] [SampleableType Y] [SampleableType Ω] (q : ℕ) D, Bounded D q → gap (M := M) f (sampler sample) ∅ D ≤ q * ε

theorem bounds_iff {X Y Ω : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Ω] [Nonempty Ω]
    (f : X → Y) (sample : Y → Ω → X) (ε : ℝ) : Bounds M f sample ε ↔ Indifferentiable (M := M) f (samplerSim sample) ε :=
  ⟨fun h => let ⟨_⟩ := sampleable X; let ⟨_⟩ := sampleable Y; let ⟨_⟩ := sampleable Ω; (sampler_iff ..).2 h,
    fun h _ _ _ => (sampler_iff ..).1 h⟩

theorem derive_384 :
    Bounds M (onBytes E384 48) (fun P coins => (INVERT E384 48 256 P.1 coins).getD 0) (1 / 2 ^ 195 + 1 / 2 ^ 255) := by
  have := Claim.indifferentiable_384 M
  rw [bounds_iff]; with_reducible assumption

theorem derive_521 :
    Bounds M (onBytes E521 66) (fun P coins => (INVERT E521 66 320 P.1 coins).getD 0) (1 / 2 ^ 263 + 1 / 2 ^ 319) := by
  have := Claim.indifferentiable_521 M
  rw [bounds_iff]; with_reducible assumption

end Games.VCVio.N000016
