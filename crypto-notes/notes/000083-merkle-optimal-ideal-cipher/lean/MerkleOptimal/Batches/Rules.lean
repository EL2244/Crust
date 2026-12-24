import MerkleOptimal.Batches.Progress

/-!
# Rules

A *rule* `(i, j)` is the batch for one party `i` and one scale `2⁻ʲ` (Section 11). It adds every query whose likelihood
for that party has reached `2⁻ʲ⁻¹` at some moment, as long as such queries have not become too many. The batch is chosen
by looking at one party, but its gain is measured on the other.
-/

noncomputable section
namespace MerkleOptimal
open Finset

variable {Q E C M K : Type} [Fintype Q]

/-! ## The batch, as a function of the likelihoods `a r x` at the times `r` -/

section
variable (a : ℕ → Q → ℝ) (k : ℕ) (cap : ℝ) (j s : ℕ)

open Classical in
/-- The queries that have reached the scale `j` by time `s`. Their number is `cnt_j(s)`. -/
def reached : Finset Q := {x | ∃ r ≤ s, (1 / 2) ^ (j + 1) ≤ a r x}

/-- `∑ 2⁻ʲ⁻¹ cnt_j(s)`, over the `k` scales. -/
def load : ℝ := ∑ j ∈ range k, (1 / 2) ^ (j + 1) * (#(reached a j s) : ℝ)

open Classical in
/-- `New^j_s`: the queries that have reached the scale `j` at a time when the load was at most `cap`. -/
def batch : Finset Q := {x | ∃ r ≤ s, load a k r ≤ cap ∧ (1 / 2) ^ (j + 1) ≤ a r x}

variable {a k cap j s} {a' : ℕ → Q → ℝ} {x : Q}

theorem mem_reached : x ∈ reached a j s ↔ ∃ r ≤ s, (1 / 2) ^ (j + 1) ≤ a r x := by simp [reached]

theorem mem_batch : x ∈ batch a k cap j s ↔ ∃ r ≤ s, load a k r ≤ cap ∧ (1 / 2) ^ (j + 1) ≤ a r x := by simp [batch]

theorem load_nonneg : 0 ≤ load a k s := by unfold load; positivity

theorem batch_mono : Monotone (batch a k cap j) := fun _ _ le _ mem =>
  mem_batch.2 ((mem_batch.1 mem).imp fun _ h => ⟨h.1.trans le, h.2⟩)

theorem load_congr (same : ∀ r ≤ s, a r = a' r) : load a k s = load a' k s := by
  have (j : ℕ) : reached a j s = reached a' j s := by
    ext x
    simp only [mem_reached]
    exact exists_congr fun r => and_congr_right fun le => by rw [same r le]
  simp only [load, this]

theorem batch_congr (same : ∀ r ≤ s, a r = a' r) : batch a k cap j s = batch a' k cap j s := by
  ext x
  simp only [mem_batch]
  exact exists_congr fun r => and_congr_right fun le => by
    rw [same r le, load_congr fun r' le' => same r' (le'.trans le)]

theorem sum_card_batch_le {t : ℕ} (h : ∀ r ≤ s, load a k r ≤ cap → r ≤ t) :
    ∑ j ∈ range k, (1 / 2) ^ (j + 1) * (#(batch a k cap j s) : ℝ) ≤ load a k t :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 <| card_le_card fun _ mem =>
    mem_reached.2 ((mem_batch.1 mem).imp fun r ⟨le, ok, likely⟩ => ⟨h r le ok, likely⟩)) (by positivity)

/-- The batches stop growing at the last time when the load is at most `cap`. -/
theorem sum_card_batch_le_cap (nonneg : 0 ≤ cap) :
    ∑ j ∈ range k, (1 / 2) ^ (j + 1) * (#(batch a k cap j s) : ℝ) ≤ cap := by
  obtain never | nonempty := {r ∈ range (s + 1) | load a k r ≤ cap}.eq_empty_or_nonempty
  · have (j : ℕ) : batch a k cap j s = ∅ := eq_empty_of_forall_notMem fun x mem =>
      let ⟨r, le, ok, _⟩ := mem_batch.1 mem
      filter_eq_empty_iff.1 never (mem_range_succ_iff.2 le) ok
    simpa [this] using nonneg
  · obtain ⟨last, mem, latest⟩ := exists_max_image _ id nonempty
    refine (sum_card_batch_le fun r le ok => ?_).trans (mem_filter.1 mem).2
    exact latest r (mem_filter.2 ⟨mem_range_succ_iff.2 le, ok⟩)

end

/-! ## Applying a rule to a family -/

namespace Stepwise
variable [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C] {O : Oracle Q E} {S : Stepwise O C M K}

/-- The parameters of the attack in batches: `ε = 1 / L`, and `k` scales, with `(J + β) Q 2⁻ᵏ ≤ 2 ε`. -/
structure Scales (S : Stepwise O C M K) where
  L : ℕ
  k : ℕ
  L_pos : 0 < L
  enough : (O.J + O.β) * (S.budget .alice + S.budget .bob) * L ≤ 2 * 2 ^ k

namespace Scales
variable (σ : S.Scales)

/-- `K_A` and `K_B`. They bound the mean load up to the first failure. -/
def meanLoad (i : Party) : ℝ := O.J * σ.k * S.budget i

theorem L_cast_pos : (0 : ℝ) < σ.L := Nat.cast_pos.2 σ.L_pos

theorem k_pos : 0 < σ.k := Nat.pos_of_ne_zero fun zero => by
  simpa [zero] using (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add O.J_pos O.β_pos)
    (Nat.add_le_add (S.budget_pos .alice) (S.budget_pos .bob))) σ.L_pos).trans σ.enough

theorem meanLoad_pos (i : Party) : 0 < σ.meanLoad i := by unfold meanLoad; positivity [σ.k_pos]

/-- What the rule `(i, j)` adds at time `s`, if Eve's cells are `cell 0, cell 1, …`. -/
def new (cell : ℕ → S.Cell) (i : Party) (j s : ℕ) : Finset Q :=
  batch (fun r => (cell r).likelihood i) σ.k (σ.L * σ.meanLoad i) j s

theorem new_congr {cell cell' : ℕ → S.Cell} {s : ℕ} (same : ∀ r ≤ s, cell r = cell' r) (i : Party) (j : ℕ) :
    σ.new cell i j s = σ.new cell' i j s := batch_congr fun r le => by rw [same r le]

end Scales

namespace Family
variable (F : S.Family) (σ : S.Scales) (i : Party) (j : ℕ)

/-- `ok^A_s` and `ok^B_s`: the load is at most `L` times the bound on its mean. -/
def Ok (e : S.Execution) (s : ℕ) : Prop := load (fun r => (F.cell e r).likelihood i) σ.k s ≤ σ.L * σ.meanLoad i

/-- The family after the rule `(i, j)`. It is adapted again, because `New^j_s` depends only on the cell `C_s`. -/
def apply : S.Family where
  queries e s := F.queries e s ∪ σ.new (F.cell e) i j s
  mono e _ _ le := union_subset_union (F.mono e le) (batch_mono le)
  adapted e s d hd := by
    have old : d ∈ (e.cell s (F.queries e s)).executions :=
      Execution.cell_eq_of_le hd le_rfl subset_union_left ▸ d.mem_cell _ _
    rw [F.adapted e s d old, σ.new_congr fun r le => F.cell_eq old le]

theorem subset_apply (e : S.Execution) (s : ℕ) : F.queries e s ⊆ (F.apply σ i j).queries e s := subset_union_left

/-- The *cost* of a rule is the expected size of its batch. -/
def cost : ℝ := S.law.ex fun e => #(σ.new (F.cell e) i j S.T)

/-- Its *gain* is the progress that it makes on the other party. -/
def gain : ℝ := (F.apply σ i j).progress i.other - F.progress i.other

theorem progress_le_apply (party : Party) : F.progress party ≤ (F.apply σ i j).progress party :=
  (F.score_mono party fun e s _ => ind_mono fun mem => F.subset_apply σ i j e s mem).trans
    (F.score_le_progress party (F.subset_apply σ i j))

end Family
end Stepwise
end MerkleOptimal
