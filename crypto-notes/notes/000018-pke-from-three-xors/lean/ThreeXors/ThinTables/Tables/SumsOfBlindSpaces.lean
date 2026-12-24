import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds
import Foundations.Math.Growth
import Foundations.Math.Span

/-! # Sums of few spaces of blind tables

The thin codes of the paper are sums of few spaces Bl(W) with large windows W (Section 12.8). When P says that a window
has at least b coordinates, `Spanned V a P` is what Section 13.8 calls an (a, b)-spanned space. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- V is a sum of at most 2^c spaces Bl(W), and each of the windows W has the property P. -/
def Spanned {X : Type} (V : Sub X) (c : ℕ) (P : Finset X → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (W : ι → Finset X), Fintype.card ι ≤ 2 ^ c ∧ (∀ i, P (W i)) ∧ V = ⨆ i, Bl (W i)

end Pke.Keys
