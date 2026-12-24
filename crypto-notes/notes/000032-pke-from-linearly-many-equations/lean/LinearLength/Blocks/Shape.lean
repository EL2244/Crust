import LinearLength.Background.Girth
import LinearLength.Definitions.Scheme
import Tanner.Girth

/-!
# The shape of `H (q, s, m)`

The `q` blocks around an unknown are numbered by the elements of the field. The size and the girth of the hypergraph are
Theorem 5.3 (b) of note 000203 on Tanner codes.
-/

noncomputable section

namespace LinearLength.Blocks
open Filter Finset Hypergraph Tanner.LargeGirth

variable {F : Type} [Field F] {s m : ℕ} {θ : Fin s → F}

/-- The blocks that share their unknown in part `i` with the block `g`. -/
def star (g : group m θ) (i : Fin s) : F ↪ group m θ :=
  ⟨fun t => g * steps m θ i t, fun t t' same => by simpa using congrArg (counters · i) same⟩

@[simp] theorem star_apply (g : group m θ) (i : Fin s) (t : F) : star g i t = g * steps m θ i t := rfl

variable [Fintype F]

instance : Fintype (blocks θ m).Unknown := (blocks θ m).finiteUnknowns

theorem unknown_eq_iff {g g' : group m θ} {i j : Fin s} :
    (blocks θ m).unknown g i = (blocks θ m).unknown g' j ↔ i = j ∧ ∃ t, g * steps m θ i t = g' :=
  Subtype.ext_iff.trans (Tanner.Hypergraph.isAdditive_ofAction (isSquareZero m θ).map_add).vertex_eq_iff

theorem exists_unknown_eq (v : (blocks θ m).Unknown) : ∃ g i, (blocks θ m).unknown g i = v :=
  let ⟨i, g, same⟩ := v.2
  ⟨g, i, Subtype.ext same⟩

theorem isPartite : (blocks θ m).IsPartite := fun _ _ _ _ same => (unknown_eq_iff.1 same).1

theorem edgesAt_eq (g : group m θ) (i : Fin s) :
    (blocks θ m).edgesAt ((blocks θ m).unknown g i) = univ.map (star g i) := by
  ext g'
  rw [mem_edgesAt, exists_congr fun _ => eq_comm.trans unknown_eq_iff]
  simp

theorem card_edgesAt (v : (blocks θ m).Unknown) : #((blocks θ m).edgesAt v) = Fintype.card F := by
  obtain ⟨g, i, rfl⟩ := exists_unknown_eq v
  rw [edgesAt_eq, card_map, card_univ]

theorem degreeAtMost : (blocks θ m).DegreeAtMost (Fintype.card F) := fun v => (card_edgesAt v).le

theorem card_unknown_mul : Fintype.card (blocks θ m).Unknown * Fintype.card F = s * (blocks θ m).M := by
  rw [← sum_card_edgesAt, sum_congr rfl fun v _ => card_edgesAt v, sum_const, card_univ, smul_eq_mul]

section
variable (θ : Fin s ↪ F) (m : ℕ)

theorem noShortCycles (two : 2 ≤ s := by decide) : (blocks θ m).NoShortCycles m := by
  have incident (g : group m θ) (v : (blocks θ m).Unknown) : g ∈ (blocks θ m).edgesAt v ↔ g ∈ v.1.2 := by
    obtain ⟨g', i, rfl⟩ := exists_unknown_eq v
    rw [edgesAt_eq, Finset.mem_map]
    exact exists_congr fun t => and_iff_right (mem_univ t)
  simp only [NoShortCycles, incidenceGraph, incident]
  exact (Tanner.logarithmic_girth F s m θ two θ.injective).2.1

theorem le_M (two : 2 ≤ s := by decide) : (Fintype.card F - 1) ^ (m / 2) ≤ (blocks θ m).M :=
  (Tanner.logarithmic_girth F s m θ two θ.injective).2.2.1

theorem M_le (two : 2 ≤ s := by decide) : (blocks θ m).M ≤ Fintype.card F ^ (3 * m + s) :=
  (Tanner.logarithmic_girth F s m θ two θ.injective).2.2.2

end

theorem tendsto_M (θ : Fin s ↪ F) (three : 3 ≤ s := by decide) : Tendsto (fun m => (blocks θ m).M) atTop atTop := by
  have field : s ≤ Fintype.card F := by simpa using Fintype.card_le_of_embedding θ
  refine tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun m large => ?_⟩
  calc b ≤ m / 2 := by omega
    _ ≤ (Fintype.card F - 1) ^ (m / 2) := (Nat.lt_pow_self (by omega)).le
    _ ≤ _ := le_M θ m (by omega)

variable (θ : Fin 15 ↪ F)

theorem two_pow_le_M (large : 2 ≤ m) : 2 ^ m ≤ (blocks θ m).M := by
  have field : 15 ≤ Fintype.card F := by simpa using Fintype.card_le_of_embedding θ
  calc 2 ^ m ≤ (2 ^ 3) ^ (m / 2) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ (Fintype.card F - 1) ^ (m / 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := le_M θ m

theorem M_le_pow (m : ℕ) : (blocks θ m).M ≤ (Fintype.card F ^ 15) ^ (m + 1) := by
  rw [← pow_mul]
  exact (M_le θ m).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))

theorem card_unknown_le (m : ℕ) : Fintype.card (blocks θ m).Unknown ≤ (blocks θ m).M := by
  have field : 15 ≤ Fintype.card F := by simpa using Fintype.card_le_of_embedding θ
  have := (Nat.mul_le_mul_left _ field).trans_eq (card_unknown_mul (θ := θ) (m := m))
  omega

/-- Sparsity follows from the absence of short cycles. -/
theorem exists_isSparse : ∃ δ > (0 : ℝ), ∀ᶠ m in atTop, (blocks θ m).IsSparse ((blocks θ m).M ^ δ) :=
  exists_expands_of_noShortCycles (fun m => noShortCycles θ m) (M_le_pow θ) (by norm_num) (by norm_num)

end LinearLength.Blocks
