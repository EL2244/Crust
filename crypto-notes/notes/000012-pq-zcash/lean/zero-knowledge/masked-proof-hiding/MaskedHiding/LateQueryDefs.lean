import MaskedHiding.QuantumSeededLeafDefs
/-! Late queries. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
/-- more than m names share one digest -/
def QRom.Many {B Pt Val Rq Rc NS NF Wd In Dg Tag : Type} [Fintype B]
    (g : QRom B Pt Val Rq Rc NS NF Wd In Dg Tag) (m : ℕ) (H : Pt → Val) (l : List Rq) : Prop :=
  ∃ d, m < Set.ncard {n | ∃ q ∈ l, g.name q = n ∧ g.dg H (g.inp q) = d}
end MaskedHiding
