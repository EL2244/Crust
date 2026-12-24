import Vrf.Ring.Proof.Called
import Vrf.Ring.Statement.Code
/-! # The parameters of the code's hashes exist -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Vole Vrf.Nizk
/-- Each lane may hold all commitments. -/
theorem lanes_exist (S : Setup) : Nonempty S.Lanes := ⟨{ L := S.G.Leaves S.Com, lane := fun _ c => c, inj := fun _ _ h => h 0 }⟩
/-- The first call of a block may give the answers, and the others are spare. -/
theorem outputs_exist (S : Setup) (ℓ : S.Lanes) (X M : Type) : Nonempty (S.Outputs ℓ X M) := by
  have : ∀ b : S.Hash ℓ X M, Nonempty ((Fin b.calls → b.Read) ≃ b.Read × (Fin (b.calls - 1) → b.Read)) := fun b => by
    rcases b with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
    iterate 16 exact ⟨(Fin.consEquiv fun _ => _).symm⟩
    exact ⟨(Equiv.punitProd (Fin 0 → Unit)).symm⟩
  exact ⟨{ U := Setup.Hash.Read, E := fun b => Fin (b.calls - 1) → b.Read, split := fun b => (this b).some }⟩
/-- The repeated bits are those of Statement/Code.lean. -/
theorem ground_code : Code.ground = Code.setup.ground Code.In Bytes := by
  funext s π
  refine congrArg (_ >>= ·) (funext fun σ => congrArg (_ >>= ·) (funext fun y => ?_))
  rcases y with _ | ⟨_, _⟩ <;> rfl
/-- A statement with other points than the world's is not proper. -/
theorem improper_check {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) (ω : W.Ω) (s) (π : S.Pf) (h : S.Off ω s) :
    ¬ S.ProperTrier (call (R := Try.Reply W.R S.RZ S.Wit S.G) (.check s π)) := fun p => by simpa [h] using (p ω).1
end Vrf.Ring
