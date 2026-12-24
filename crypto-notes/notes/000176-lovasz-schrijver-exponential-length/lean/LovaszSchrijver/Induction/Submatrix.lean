import LovaszSchrijver.Induction.RandomFrames
import LovaszSchrijver.Cells.Gadget

/-!
# The random submatrix (Section 6)

We prepare the columns, then draw the marked entries and their masks, and only then draw the selector. The rows are
prepared separately for each selector. With positive probability the rows and the columns are both good, and the induction
applies.
-/

noncomputable section

namespace LSLowerBound
open Finset ProofSystems

/-- What the proof needs of the numbers. There are `#K` blocks for each edge, each with `#Z ^ 4` entries, and the juntas have
degree `k`. -/
structure Parameters (E K Z : Type) [Fintype E] [Fintype K] [Fintype Z] (k D : ℕ) (N : ℝ) (M : Scales N) : Prop where
  k_pos : 0 < k
  width : 2 ^ (2 * k) ≤ N
  edges : 4 ^ Fintype.card E ≤ N
  few_sets : #(narrow (E × K) (2 * k)) ≤ M.sets
  /-- There are far more ways to select the blocks of `D - 2k` edges than there are test functions. -/
  many_blocks : ∃ r, 2 * k + r ≤ D ∧ M.tests ^ 4 ≤ Fintype.card K ^ r
  /-- The blocks are so large that the additive error is far below every scale. -/
  large_blocks : (M.sets * (2 / Fintype.card Z) ^ (k + 1)) ^ 2 ≤ 1 / M.tests ^ 100
  nontrivial : 2 ≤ Fintype.card Z

variable {V E K Z : Type} [Fintype E] [Fintype K] [Fintype Z] {k D t : ℕ} {N : ℝ} {M : Scales N}

theorem Parameters.error_le (p : Parameters E K Z k D N M) {n : ℕ} (hn : n ≤ Fintype.card (E × K)) :
    (n.choose (k + 1) * (2 / Fintype.card Z : ℝ) ^ (k + 1)) ^ 2 ≤ 1 / M.tests ^ 100 := by
  have : n.choose (k + 1) ≤ #(narrow (E × K) (2 * k)) := by
    refine (Nat.choose_le_choose _ hn).trans ((card_powersetCard _ univ).ge.trans (card_le_card fun U hU => ?_))
    rw [mem_narrow, (mem_powersetCard.1 hU).2]
    have := p.k_pos
    omega
  exact le_trans (by gcongr; exact (Nat.cast_le.2 this).trans p.few_sets) p.large_blocks

variable [DecidableEq Z] [AddCommGroup Z] (address : K × (Plane Z × Plane Z) ↪ Address t)

/-- The row whose pointers go into the selected blocks. -/
def rowOf (κ : E → K) (x : E → Pointer Z) : Row E t := fun e => (address (κ e, (x e).1), (x e).2)

open Classical in
/-- The column whose tables consist of the given blocks. Any other entries are zero. -/
def columnOf (y : E × K → Block Z) : Column E t := fun e a => ∃ p, address p = a ∧ y (e, p.1) p.2

/-- On a cell of rows times a cell of columns, the hidden bits are constant (equation 4.1). -/
theorem hidden_eq {ω : E × K → Marks Z} {κ : E → K} {s : E → Bool} {σ : E × K → Bool} {x : E → Pointer Z}
    {y : E × K → Block Z} (hx : x ∈ (rowCell (fun e => ω (e, κ e)) s).support) (hy : y ∈ (columnCell ω σ).support) :
    hidden (rowOf address κ x) (columnOf address y) = decode κ s σ := by
  funext e
  obtain ⟨array, pointer⟩ := mem_support_law.1 (Law.mem_support_pi.1 hx e)
  obtain ⟨decoys, block⟩ := mem_support_law.1 (Law.mem_support_pi.1 hy (e, κ e))
  simp only [hidden, rowOf, columnOf, decode, address.injective.eq_iff, exists_eq_left, ← pointer, ← block, ite_true]
  cases (ω (e, κ e) array).2 <;> cases s e <;> cases σ (e, κ e) <;> rfl

/-- **Lifting.** If a pseudo-density hides every violation, then every node of a short sequence holds somewhere. -/
theorem Parameters.node_holds_somewhere [DecidableEq E] [DecidableEq K] [Nonempty K] (p : Parameters E K Z k D N M)
    (address : K × (Plane Z × Plane Z) ↪ Address t) (P : PseudoDensity E D N) {violates : V → Row E t → Column E t → Prop}
    (hides : ∀ u, ∃ U : Finset E, #U ≤ k ∧ ∀ x y, P.Safe U (hidden x y) → ¬violates u x y)
    {nodes : List (Node (Row E t) (Column E t))} (derivation : Derivation (Node.Infers violates (4 ^ Fintype.card E)) nodes)
    (short : nodes.length ≤ 4 ^ Fintype.card E) {g : Node (Row E t) (Column E t)} (hg : g ∈ nodes) :
    ∃ x y, ¬g.Fails x y := by
  classical
  obtain ⟨Γ, length, summands, numbered⟩ := exists_sequence derivation (columnOf (E := E) address)
  obtain ⟨r, degree, guesses⟩ := p.many_blocks
  obtain ⟨-, -, -, h₃, h₄⟩ := M.increasing
  have large := M.large
  have cells : 2 ^ Fintype.card E ≤ N := le_trans (by gcongr; norm_num) p.edges
  replace length : (Γ.length : ℝ) ≤ N := le_trans (by rw [length]; exact_mod_cast short) p.edges
  replace short : 2 * (Γ.length : ℝ) ≤ M.removal := by linarith only [length, large, M.le_removal (n := 1) (by norm_num)]
  have data : 2 * (#Γ.data : ℝ) ≤ M.removal :=
    calc _ ≤ 2 * (Γ.length * (2 * 4 ^ Fintype.card E + 1) + 1 : ℝ) := by gcongr; exact_mod_cast Γ.card_data_le summands
      _ ≤ 2 * (N * (2 * N + 1) + 1) := by gcongr; exact p.edges
      _ ≤ 100 * N ^ 2 := by nlinarith only [large]
      _ ≤ _ := M.le_removal (by norm_num)
  have one := M.one_le_sets
  have share : 4 * N ^ 2 * (1 / (N ^ 3 * M.sets)) * M.sets ≤ 1 :=
    (show _ = 4 / N by field_simp).trans_le ((div_le_one (by linarith only [large])).2 (by linarith only [large]))
  have sets : N ^ 10 * M.sets ≤ M.tests :=
    le_trans (by gcongr; exact le_self_pow₀ one two_ne_zero) (M.sets_le.trans (h₃.trans h₄))
  -- Prepare the columns. For most frames they are good, and then most selectors are generic.
  obtain ⟨R, π, π0, few, frames⟩ := most_frames_good (Γ := Γ) M (isCellSystem_columns (E × K) Z (p.error_le le_rfl))
    (smallSetsStaySmall_columns (E × K) Z p.nontrivial) le_rfl short data
  let Columns (ω : E × K → Marks Z) (κ : E → K) : Prop :=
    Nonempty (GoodColumns Γ P k fun τ => {y | ∃ σ, (fun e => σ (e, κ e)) = τ ∧ y ∈ (columnCell ω σ).support})
  have columns : ((unif ((E × K → Marks Z) × (E → K))).pr fun w => ¬Columns w.1 w.2) ≤ 1 / 2 + 1 / 8 := by
    rw [pr_unif_prod]
    refine (Law.ex_le_add_pr _ (by norm_num) (fun _ => Law.pr_le_one ..) fun ω good => ?_).trans (add_le_add le_rfl frames)
    obtain ⟨good, frame⟩ := not_not.1 good
    refine (Law.pr_mono _ fun κ => mt fun ⟨Λ, fake⟩ => ?_).trans
      (most_selectors_generic P good (R.functions.image (cellAverage (columnCell ω) π)) degree large p.width cells
        p.few_sets (by positivity) share sets ((Nat.cast_le.2 card_image_le).trans few) guesses frame.rare)
    exact frame.goodColumns π0 fake (fun f => mem_image_of_mem _) (by linarith only [large])
  -- For each selector, most frames give good rows.
  let Rows (ω : E × K → Marks Z) (κ : E → K) : Prop :=
    Nonempty (GoodRows Γ k fun s => rowOf address κ '' (rowCell (fun e => ω (e, κ e)) s).support)
  have rows : ((unif ((E × K → Marks Z) × (E → K))).pr fun w => ¬Rows w.1 w.2) ≤ 1 / 8 := by
    rw [← unif_prod_unif, Law.pr_prod']
    refine Law.ex_le_const _ fun κ => le_trans ?_ (most_frames_goodRows (Γ := Γ) M (isCellSystem_rows E Z
      (p.error_le (Fintype.card_le_of_injective _ (selected_injective κ)))) le_rfl short cells (rowOf address κ))
    rw [← pr_unif_comp (law_selected (Marks Z) κ)]
  -- Fix a frame and a selector for which both are good.
  obtain ⟨⟨ω, κ⟩, -, both⟩ := Law.exists_not_of_pr_lt_one _ ((pr_not_and_le columns rows).trans_lt (by norm_num))
  obtain ⟨⟨goodColumns⟩, ⟨goodRows⟩⟩ := not_not.1 both
  obtain ⟨i, hi, node⟩ := numbered g hg
  obtain ⟨x, y, holds⟩ := Sequence.holds_somewhere (R := goodRows) (C := goodColumns) (by omega) (fun u => by
    obtain ⟨U, hU, satisfied⟩ := hides u
    refine ⟨U, hU, ?_⟩
    rintro s _ safe _ ⟨x, hx, rfl⟩ y ⟨σ, rfl, hy⟩
    exact satisfied _ _ (hidden_eq address hx hy ▸ safe)) hi
  exact ⟨x, columnOf address y, by rwa [node] at holds⟩

end LSLowerBound
