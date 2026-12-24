import ThreeXors.ThinTables.RunningTime.ComputingSetSystems
import ThreeXors.ThinTables.Windows.StocksOfLiterals
import Foundations.Math.FixedOrder
import Foundations.PolyTime.Search.Draw
import Foundations.PolyTime.Search.FewConst
import Foundations.Prob.Hits

/-! A list of labels is M-universal (Section 24.4), or rich, if every consistent term of at most M literals is satisfied
by one of them. For constant M this is decidable in polynomial time, which is the second check of Proposition
29.9(a). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  [∀ a, Finite (Nd a)]

/-- For constant M, whether the list of labels `ids` is M-universal is decidable in polynomial time. -/
theorem pdec_rich {n : α → ℕ} {ids : ∀ a, Fin (n a) → (C a).Label} (lits : Listed e fun a => Lit (Nd a) (C a))
    (hids : PTime e ids) (M : ℕ) :
    PDec e fun a => ∀ t : Finset (Lit (Nd a) (C a)), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (ids a i) :=
  have := hids.listed
  (((UFew.univ lits).finsets_const M).ball (Q := fun a t => NoClash t → ∃ i, ∀ l ∈ t, l.Holds (ids a i))
    (by ptime)).congr fun _ => ⟨fun h t le clash => h t clash le.1, fun h t clash le => h t ⟨le, by simp⟩ clash⟩

end Pke.IndependentFactors.Time
