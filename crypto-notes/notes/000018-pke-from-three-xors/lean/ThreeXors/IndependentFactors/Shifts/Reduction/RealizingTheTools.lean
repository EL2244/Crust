import ThreeXors.IndependentFactors.Shifts.NoiseFactors.GadgetsFromPads
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.RealizationOfSharing

/-! # Realizing the gadgets

The first step in the proof of Theorem 26.51. If the generator family, the pads and the rows are secure with advantage ε
(`Setting.Laws`), then all gadgets of the reduction can be realized (`Whole.exists_maps`). The advantage grows by a
power of a bound M on the sizes of the index sets. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical

/-- All row schemes of a mask system are secure, and their rows and columns can be indexed with `idx` bits. -/
def RowsHold {X : Type} [Fintype X] [DecidableEq X] (T : PadTree X) (V Jx : Type) [Fintype V] [Fintype Jx]
    (idx s : ℕ) (ε : ℝ) : Prop :=
  Fintype.card (RowName T V Jx) + Fintype.card (RowCol T V Jx) + 1 ≤ 2 ^ idx ∧
    ∀ D Sg S, Disjoint D Sg → (rows T V Jx D Sg S).Holds idx s ε

/-- The hypothesis (Generators) of Definition 26.50, for size `s` and advantage `ε`. -/
structure Setting.Laws (T : Setting) (τ : Lane.Tools T.σ) (idx s : ℕ) (ε : ℝ) : Prop where
  /-- The generator family is secure. -/
  law : T.law.Holds s ε
  /-- The sharings of the first component have pads on the whole tree. -/
  stair_pad : ∀ i ≤ T.R, ∃ idx size, (T.stair i).full.Holds idx size s ε
  /-- Their rows are secure on the whole tree. -/
  stair_top : ∀ i ≤ T.R, RowsHold (T.stair i).full (T.stair i).V (T.stair i).Jx idx s ε
  /-- Their rows are secure on the tree of each stage. -/
  stair_rows : ∀ i ≤ T.R, ∀ b < T.ht, RowsHold ((T.stair i).cut b) (T.stair i).V (T.stair i).Jx idx s ε
  /-- The noise factors have pads on the whole tree. -/
  full : ∃ idx size, (T.σ.padTree T.J T.σ.last τ.lam).Holds idx size s ε
  /-- They have pads on its upper zone. -/
  upper : ∃ idx size, (T.σ.padTree T.J T.σ.mid τ.lam).Holds idx size s ε
  /-- The sharing of each sort has pads. -/
  fall_pad : ∀ t, ∃ idx size, (τ.fall t).full.Holds idx size s ε
  /-- Its rows are secure on the tree of each stage. -/
  fall_rows : ∀ t, ∀ b < τ.b, RowsHold ((τ.fall t).cut b) (τ.fall t).V (τ.fall t).Jx idx s ε

/-- `M` bounds the size of each index set that enters the loss in realizing the gadgets. -/
structure Whole.LossBounds (S : Whole) (M : ℕ) : Prop where
  two : 2 ≤ M
  comp : Fintype.card (Role S.Ty × S.Cmp) + 1 ≤ M
  tgs : ∀ u, Fintype.card (S.Tgs u) ≤ M
  child : ∀ i ≤ S.R, ∀ b < S.ht, Fintype.card ((S.stair i).Child b) + Fintype.card ((S.stair i).Col b) + 1 ≤ M
  task : ∀ i ≤ S.R, Fintype.card S.Short + Fintype.card ((S.stair i).Task S.Short S.NodeSets) +
    Fintype.card (S.stair i).TopCol + 1 ≤ M
  word : 3 ^ S.ν.m ≤ M
  nodes : Fintype.card (S.Nd × S.J) ≤ M
  levels : S.τ.b ≤ M
  sorts : Fintype.card Srt ≤ M
  words : ∀ t, Fintype.card S.C.Chunk ^ (S.τ.fall t).width S.τ.b S.ν.l ≤ M

namespace Whole
variable {S : Whole} {idx s M : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h : S.toSetting.Laws S.τ idx s ε) (small : S.LossBounds M)
include hε h small

/-- The sharing of a batch can be realized from pads and rows. -/
private theorem batch_sharing_holds (u : S.In) (ty) : (S.share u.1 ty).Holds s (M ^ (S.ht + 4) * ε) := by
  have le := u.1.2.pass
  obtain ⟨_, _, pad⟩ := h.stair_pad _ le
  refine Sharing.Holds.mono ((S.stair u.1.1.pass).holds_share _ _ _ _ _ _
    (fun _ _ _ _ e => (RC.shr.inj (Prod.mk.inj e).1).2) hε hε pad (fun b hb => (h.stair_rows _ le b hb).2)
    (h.stair_top _ le).2 (fun b hb => (h.stair_rows _ le b hb).1) (small.child _ le) (small.task _ le)) le_rfl ?_
  have : (2 : ℝ) ≤ M := by exact_mod_cast small.two
  have : (Fintype.card (S.Tgs u.1) : ℝ) ≤ M := by exact_mod_cast small.tgs u.1
  calc _ = Fintype.card (S.Tgs u.1) * M ^ (S.ht + 2) * (2 * ε) := by ring
    _ ≤ M * M ^ (S.ht + 2) * (M * ε) := by gcongr
    _ = _ := by ring

/-- The five gadgets of the noise factors can be realized from pads and rows. -/
private theorem factor_gadgets_hold :
    S.lanes.opening.Holds s (M ^ 8 * ε) ∧ S.lanes.norm.Holds s (M ^ 8 * ε) ∧ S.lanes.second.Holds s (M ^ 8 * ε) ∧
      S.lanes.share.Holds (fun _ _ => True) s (M ^ 8 * ε) ∧ S.lanes.third.Holds s (M ^ 8 * ε) :=
  Lane.Coding.Laws.holds (S.D.coding S.τ S.ν) ⟨h.full, h.upper, h.fall_pad, fun t => ⟨idx, h.fall_rows t⟩⟩ hε small.two
    small.word small.nodes small.levels small.sorts small.words

variable (S) in
/-- Under (Generators), all gadgets can be realized, with a loss that is a power of `M`. -/
theorem exists_maps : Nonempty (Maps S s (M ^ (S.depth + S.ht + 12) * ε)) := by
  have loss {n : ℕ} (le : n ≤ S.depth + S.ht + 12) : (M : ℝ) ^ n * ε ≤ M ^ (S.depth + S.ht + 12) * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast one_le_two.trans small.two) le) hε
  -- The value of a root loses a factor M for each level of its tree.
  have fold : (Fintype.card (Role S.Ty × S.Cmp) + 1 : ℝ) ^ S.depth * ε ≤ M ^ S.depth * ε := by
    gcongr
    exact_mod_cast small.comp
  -- The gadgets of the noise factors and the sharings lose other powers of M, all below the common one.
  obtain ⟨opening, norm, second, shared, third⟩ := factor_gadgets_hold hε h small
  have lanes := loss (n := 8) (by omega)
  exact ⟨⟨⟨fun u ty => ((batch_sharing_holds hε h small u ty).mono le_rfl (loss (by omega))).some⟩,
    (opening.mono le_rfl lanes).some, (norm.mono le_rfl lanes).some, (second.mono le_rfl lanes).some,
    (shared.mono (fun _ _ => id) le_rfl lanes).some, (third.mono le_rfl lanes).some,
    fun k r => by convert (S.F.root_indist_uniform h.law k r).mono le_rfl (fold.trans (loss (by omega)))⟩⟩

end Whole

end Pke.IndependentFactors.Shift
