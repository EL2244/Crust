import Vrf.Transparency.Statement.Pieces
import Vrf.Transparency.Proof.Keyed
/-! Strings that meet the constraints are read as keys. -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Transparency.Lists
variable {Key Pub U Y κ : Type} {F : Whole} {C : Keys F.G.K Key Pub U Y} {N R W : Type} [Fintype κ] [Fintype N] [Fintype W]
  {z : Size} (A : Task Pub U Y C.J κ N R W z) (h : A.Faithful C) (π : Pairing κ Key)
theorem Task.use_reads : (A.use h π).Reads := fun s x t =>
  ⟨_, rfl, by rw [π.split_join], by rw [π.split_join]; exact h.2 s x t⟩
theorem Task.use_nonzero [Nonempty κ] (ne : ∀ s i k, C.fill (A.pub s i) k ≠ 0) : (A.use h π).Nonzero := fun s w _ e =>
  let ⟨i⟩ := ‹Nonempty κ›; ne s i _ (funext fun a => congrFun e (.inl (i, a)))
end Vrf.Transparency
