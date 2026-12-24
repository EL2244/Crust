import MerkleOptimal.Views.Executions

/-!
# Cells

A *cell* is the set of executions that are consistent with what Eve knows at some moment. Within a cell, cut and paste
gives the probability of each pair of views.
-/

noncomputable section
namespace MerkleOptimal.Stepwise
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K} {X Y : Finset Q}

/-- The cell `C(t, M, P)`. -/
structure Cell (S : Stepwise O C M K) where
  time : ℕ
  /-- The messages so far. -/
  messages : List M
  /-- The entries that Eve knows. -/
  known : Finset E

open Classical in
/-- The executions in a cell. -/
def Cell.executions (c : S.Cell) : Finset S.Execution :=
  {e | e.messages c.time = c.messages ∧ c.known ⊆ e.table.entries}

theorem Cell.mem_executions (c : S.Cell) {e : S.Execution} :
    e ∈ c.executions ↔ e.messages c.time = c.messages ∧ c.known ⊆ e.table.entries := by simp [executions]

/-! ## Eve's cells -/

/-- The cell is one of Eve's: what she knows in it are the entries returned on `cl X`. -/
structure Cell.OfEve (c : S.Cell) (X : Finset Q) : Prop where
  time_le : c.time ≤ S.T
  read : ∃ h, O.read X h = c.known

namespace Execution
variable (e : S.Execution) {d : S.Execution} {s t : ℕ}

/-- The cell of `e` at time `t`, if Eve has asked `cl X`. -/
abbrev cell (t : ℕ) (X : Finset Q) : S.Cell := ⟨t, e.messages t, O.read X e.table⟩

theorem cell_ofEve (le : t ≤ S.T) (X : Finset Q) : (e.cell t X).OfEve X := ⟨le, e.table, rfl⟩

theorem mem_cell (t : ℕ) (X : Finset Q) : e ∈ (e.cell t X).executions :=
  (Cell.mem_executions _).2 ⟨rfl, O.read_subset _ _⟩

variable {e}

/-- The executions of a cell also share their cells at earlier times and for fewer queries. -/
theorem cell_eq_of_le (hd : d ∈ (e.cell t Y).executions) (earlier : s ≤ t) (fewer : X ⊆ Y) :
    d.cell s X = e.cell s X := by
  obtain ⟨messages, known⟩ := (Cell.mem_executions _).1 hd
  exact congrArg₂ (Cell.mk s) (messages_eq_of_le messages earlier)
    (Table.image_eq_of_subset ((O.read_mono fewer _).trans known))

end Execution

/-- A sum over a union of Eve's cells may be taken one cell at a time. -/
theorem sum_nonneg_of_cells {s : Finset S.Execution} {t : ℕ} (union : ∀ e ∈ s, (e.cell t X).executions ⊆ s)
    (f : S.Cell → S.Execution → ℝ) (h : ∀ d : S.Execution, 0 ≤ ∑ e ∈ (d.cell t X).executions, f (d.cell t X) e) :
    0 ≤ ∑ e ∈ s, f (e.cell t X) e := by
  have same {d e : S.Execution} (he : e ∈ (d.cell t X).executions) := Execution.cell_eq_of_le he le_rfl subset_rfl
  refine sum_const_zero.ge.trans (sum_le_sum_of_blocks (fun d => (d.cell t X).executions) (fun d _ => d.mem_cell t X)
    (fun d hd e he => ⟨union d hd he, congrArg _ (same he)⟩) fun d _ => ?_)
  rw [sum_const_zero, sum_congr rfl fun e he => by rw [same he]]
  exact h d

namespace Cell.OfEve
variable {c : S.Cell} (hc : c.OfEve X) {e : S.Execution}
include hc

theorem read_eq (he : e ∈ c.executions) : O.read X e.table = c.known :=
  let ⟨_, read⟩ := hc.read
  (Table.image_eq_of_subset (read.le.trans (c.mem_executions.1 he).2)).trans read

theorem cell_eq (he : e ∈ c.executions) : e.cell c.time X = c :=
  congrArg₂ (Cell.mk c.time) (c.mem_executions.1 he).1 (hc.read_eq he)

/-- A cell splits into the cells of a later time and more queries. -/
theorem splits {t : ℕ} (later : c.time ≤ t) (more : X ⊆ Y) :
    ∀ e ∈ c.executions, (e.cell t Y).executions ⊆ c.executions := fun e he d hd => by
  rw [← hc.cell_eq he, ← Execution.cell_eq_of_le hd later more]
  exact d.mem_cell _ _

end Cell.OfEve

/-! ## Pairs of views -/

namespace Cell
variable (c : S.Cell) {e : S.Execution} {i : Party} {u v : View C E}

/-- Party `i` has the view `u` in some execution of the cell, perhaps one of probability zero. The paper defines a view
without the other party, which gives the same `Γ`. -/
def IsView (i : Party) (u : View C E) : Prop := ∃ e ∈ c.executions, e.view i c.time = u

/-- `F_u \ P`, the entries of a view that Eve has not seen. -/
abbrev unseen (u : View C E) : Finset E := u.entries \ c.known

theorem IsView.card_unseen_le {c : S.Cell} (hu : c.IsView i u) : #(c.unseen u) ≤ S.budget i := by
  obtain ⟨e, -, rfl⟩ := hu
  exact (card_le_card sdiff_subset).trans (e.card_knows_le _ _)

theorem unseen_subset (hu : e.view i c.time = u) : c.unseen u ⊆ e.table.entries \ c.known :=
  hu ▸ sdiff_subset_sdiff (e.knows_subset _ _) subset_rfl

open Classical in
/-- `[C, u, v]`, the executions in the cell in which party `i` has the view `u` and the other party has `v`. -/
def withViews (i : Party) (u v : View C E) : Finset S.Execution :=
  {e ∈ c.executions | e.view i c.time = u ∧ e.view i.other c.time = v}

theorem mem_withViews :
    e ∈ c.withViews i u v ↔ e ∈ c.executions ∧ e.view i c.time = u ∧ e.view i.other c.time = v := by simp [withViews]

/-- A sum over the cell may be taken one pair of views at a time. -/
theorem sum_by_views (i : Party) (w : S.Execution → ℝ) (f : View C E → View C E → ℝ) :
    ∑ e ∈ c.executions, w e * f (e.view i c.time) (e.view i.other c.time) =
      ∑ u, ∑ v, (∑ e ∈ c.withViews i u v, w e) * f u v := by
  classical
  rw [← sum_fiberwise c.executions fun e => (e.view i c.time, e.view i.other c.time), Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [sum_mul]
  refine sum_congr (by ext; simp [mem_withViews]) fun e he => ?_
  obtain ⟨-, rfl, rfl⟩ := c.mem_withViews.1 he
  rfl

/-- **Lemma 8.1, in a cell.** `[C, u, v]` consists of the executions with the coins of `u` and `v` whose table contains
the entries of `u`, of `v` and of Eve. -/
theorem mem_withViews_iff (hu : c.IsView i u) (hv : c.IsView i.other v) :
    e ∈ c.withViews i u v ↔ e.coins = (fun j => if j = i then u.coins else v.coins) ∧
      c.known ∪ (c.unseen u ∪ c.unseen v) ⊆ e.table.entries := by
  rw [← union_sdiff_distrib, union_sdiff_self_eq_union]
  simp only [funext_iff, i.forall_iff, ite_true, i.other_ne, ite_false, union_subset_iff, mem_withViews, mem_executions]
  constructor
  · rintro ⟨⟨-, known⟩, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, known, e.knows_subset _ _, e.knows_subset _ _⟩
  · rintro ⟨coins, known, entries⟩
    obtain ⟨d, hd, rfl⟩ := hu
    obtain ⟨d', hd', rfl⟩ := hv
    have pasted := e.cut_and_paste (t := c.time) (m := c.messages) fun j => if j = i then d else d'
    simp only [i.forall_iff, ite_true, i.other_ne, ite_false] at pasted
    obtain ⟨messages, views⟩ := pasted ⟨(c.mem_executions.1 hd).1, (c.mem_executions.1 hd').1⟩ coins entries
    exact ⟨⟨messages, known⟩, views⟩

/-- `Pr[C, u, v]`. -/
theorem pr_withViews (hu : c.IsView i u) (hv : c.IsView i.other v) :
    ∑ e ∈ c.withViews i u v, S.law.mass e = (S.coins i).mass u.coins * (S.coins i.other).mass v.coins * O.pr c.known *
      O.prGiven c.known (c.unseen u ∪ c.unseen v) := by
  rw [← Law.pr_mem, S.law.pr_congr fun e => c.mem_withViews_iff hu hv, pr_coins_entries, i.prod_eq, ite_eq_left rfl,
    ite_eq_right i.other_ne, mul_assoc _ (O.pr _), O.pr_mul_prGiven]

end Cell
end MerkleOptimal.Stepwise
