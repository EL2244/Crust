import RowLevels.TopLevelExistence
import RowLevels.TopLevelChecks
import RowLevels.LevelHypotheses
/-! The last level is a tower; a control. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

theorem tower_row {x : TRow} (hx : x.Holds) (hB : Fintype.card B = 2 ^ 32) (h4 : finrank B F = 4)
    (Dom₀ : Finset B) (hn : #Dom₀ = x.ρ.n) (h1 : 1 ≤ x.ρ.d) (hk : x.ρ.d + 1 < x.ρ.n) {Q : Type} [Fintype Q]
    (pts : Q → Fin x.t → B) {εq : ℝ≥0} (hq : ∀ T : Finset B, #T < x.ρ.A → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq) :
    ∃ L : Last B F, L.ν = x.ν ∧ L.H = x.H ∧ L.w = x.w ∧ L.p = x.p ∧ 2 ^ 128 - 2 ^ 64 ≤ #L.Z ∧
      Tower B F _ (L.stage Dom₀ x.ρ.A 13 (2 ^ 10 / 2 ^ x.lam) ((L.H - 1 + 3 : ℕ) / #L.Z) (2 ^ 10 / 2 ^ x.lam) εq pts) := by
  obtain ⟨-, -, -, -, -, s6, -, -, s9, -⟩ := hx.shape
  have hF : Fintype.card F = 2 ^ 128 := by rw [Module.card_eq_pow_finrank (K := B) (V := F), hB, h4, ← pow_mul]
  obtain ⟨l, a1, a2, a3, a4, -, -, -, a8⟩ := level_exists (F := F) Dom₀ (ν := x.ν) (H := x.H)
    (lc := 2 ^ x.ν * x.H) 0 0 (by omega) (by omega) Nat.lt_two_pow_self.le h4
  rw [hB, hF, ← pow_mul] at a8
  obtain ⟨L, -, b2, b3, b4, b5, b6, b7, b8, -⟩ := last_exists l (card_pos.1 (by omega)) s9 x.p
  have hd : L.d = x.ρ.d := by have := l.hk; rw [a3, a4] at this; omega
  have k := fun D (hD : D ⊆ Dom₀) U => last_row hx hB L (b7.trans h4) hd b5 b6 (by rw [b8]; omega) D
    (hn ▸ card_le_card hD) U
  have p0 : (0 : ℝ) ≤ ProjQuotientTest.dy x.ρ.tγ := by unfold ProjQuotientTest.dy; positivity
  refine ⟨L, b2.trans a2, b3.trans a4, b5, b6, b8 ▸ a8, Tower.last L Dom₀ (r := x.ρ.r) (εγ := ⟨_, p0⟩) pts
    (by omega) (by norm_num) (k _ Subset.rfl 0).1 (k _ Subset.rfl 0).2.1
    (fun D hD U => ProjQuotientTest.Names.mono (k D hD U).2.2 ?_ le_rfl) ?_ hq⟩
  · simpa using (Rat.cast_le (K := ℝ)).2 hx.samples
  · rw [hB, hn]; exact hx.gamma.trans_eq (by simp)

set_option maxRecDepth 100000 in
/-- The first row with five samples fewer is refused by the checker. -/
theorem last_control : tcheck ⟨134,4,32,19,56,20,16,12,⟨47104,511,32,1,789,4,3,4,144,.one 56 19 (2^128-2^65),
    .independent 47104 20,(1,124),(63,130),(1,118),(24269960,152),(27303705,149),3,289,278,278⟩⟩ = false := by
  decide +kernel
end BlockRowFolds.BlockRowProofs
