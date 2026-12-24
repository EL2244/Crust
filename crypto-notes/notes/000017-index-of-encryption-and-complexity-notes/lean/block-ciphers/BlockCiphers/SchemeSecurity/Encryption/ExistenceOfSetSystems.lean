import BlockCiphers.SchemeSecurity.PadsAndRows.PadsFromPseudorandomFunction
import BlockCiphers.SumsOfProducts.Pads.SizesOfSegments
import BlockCiphers.SumsOfProducts.Pads.TreeSplitsForeheadForms
import ThreeXors.ThinTables.Windows.ChainOfLevels
import ThreeXors.ThinTables.Windows.DimensionByCountingTerms

/-! A choice of labels and columns determines a set system (`Plan.system`), its levels (`Plan.levels`) and a tree of
pads (`Plan.padTree`). For a family in NC¹ with key length `n ^ e`, the pad lemma holds for every such choice and
every cut depth (`exists_plan_holds`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Filter Notions

namespace Plan

variable (p : Keys.Plan) (n : ℕ)

/-- The index type for the products at a node. -/
abbrev Index : Type := Node.Index (p.g n) (p.shape n).h

/-- Assignments of columns to the coordinates. -/
abbrev Cols : Type := Fin n → (p.shape n).Node → ∀ φ, Fin ((p.shape n).cols φ)

variable {n} {C : Codes} (label : Fin n → C.Label) (col : p.Cols n)

/-- The system determined by a choice of labels and columns. -/
noncomputable abbrev system : System (p.shape n).Node C (Fin n) := Shape.system (p.floor n) label col

/-- The levels of this system. -/
noncomputable abbrev levels : IndependentFactors.Levels (p.system label col) := IndependentFactors.shapeLevels (p.floor n) label col

/-- The tree of this system for key length `lam`, truncated at depth `d`. -/
noncomputable abbrev padTree (d lam : ℕ) : PadTree (Fin n) := (p.system label col).padTree (p.Index n) d lam

end Plan

end Pke.Keys

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys

variable {F : Notions.Family} {e : ℕ}

/-- The pad lemma is valid for every choice of labels, columns and cut depth, for a family in NC¹ with key
length `n ^ e`. -/
theorem exists_plan_holds (hF : InNC1 F) (he : 2 ≤ e) : ∃ a, ∀ p : Keys.Plan, a ≤ p.a → 0 < p.k → ∀ᶠ n in atTop,
    ∀ {C : Codes} (label : Fin n → C.Label) (col : p.Cols n), ∀ d ≤ (p.system label col).last, ∀ s ε,
      Pseudorandom s ε (curryFamily F (n ^ e)) →
        (p.padTree label col d (n ^ e)).Holds (4 * (p.k * p.u n)) (2 ^ (7 * n)) s (2 ^ p.u n * ε) := by
  obtain ⟨a, c, hc, holds⟩ := holds_of_splitsAll hF he
  refine ⟨a, fun p ha hk => ?_⟩
  filter_upwards [holds, p.eventually_fits, eventually_pow_pred_le p.lowExp_u hc, eventually_gt_atTop 1]
    with n holds h long hn C label col
  exact holds (Pl := Fin (p.shape n).h → Fin (p.g n)) hk long h.short h.card_node h.card_index
    ((Nat.pow_le_pow_right (Nat.clog_pos one_lt_two hn) ha).trans (by simpa using h.le_players))
    (Shape.splitsAll _ label col h.g_pos (Fintype.card_fin n) h.players_le h.cols h.wide)

end Pke.IndependentFactors
