import WalkingOut.Oracle.Forest.Collisions

/-!
# Restrictions (Section 10.3)

A restriction `ρ` gives the values of a few cells `U`, and says that no other node has a label in a short list `Z`. It
determines the heights of those labels. Given `ρ`, the other cells are almost uniform, since they would hardly hit `Z`
anyway.
-/

noncomputable section
namespace WalkingOut.Oracle.Forest
open scoped Finset

/-- The data of a restriction. -/
@[ext] structure Restriction (W : Forest) where
  /-- The set `U`. -/
  cells : Finset W.Cell
  /-- The set `Z`. -/
  labels : Finset W.Label
  /-- The values of the cells in `U`, and of those outside the random part. -/
  values : W.Config
  /-- This replaces the paper's conditions that `U` is closed under ancestors and has its labels in `Z`. -/
  parent_mem : ∀ c ∈ cells, W.parent c ∈ labels

variable {W : Forest} {ρ : W.Restriction} {x x' : W.Config} {c : W.Cell} {h : W.Label} {t B : ℕ} {σ : ℝ}

/-- The cell stands for a node in the random part of the forest. -/
def IsNode (x : W.Config) (c : W.Cell) : Prop := W.Unfixed (W.parent c) ∧ Reach ∅ x (W.parent c)

namespace Restriction

/-- The larger of `|U|` and `|Z|`. -/
def size (ρ : W.Restriction) : ℕ := max #ρ.cells #ρ.labels

/-- The configuration `x` lies in `[ρ]`. -/
structure Holds (ρ : W.Restriction) (x : W.Config) : Prop where
  agrees : ∀ j : W.Cell × Bool, Fixed ρ.cells j.1 → x j = ρ.values j
  closed : ∀ c, IsNode x c → child x c ∈ ρ.labels → c ∈ ρ.cells

/-- A restriction is clean if it does not force a collision. -/
def Clean (ρ : W.Restriction) : Prop := ∃ x, CollisionFree x ∧ ρ.Holds x

/-- The distribution `P_ρ = P(· | [ρ])`. -/
protected def law (ρ : W.Restriction) : Law W.Config := (unif W.Config).cond ρ.Holds

/-- In a sparse forest, `P_ρ` is close to keeping the fixed cells and drawing the others uniformly. -/
theorem close_law (sparse : W.Sparse B σ) (possible : ρ.Holds x) :
    Close (#ρ.labels * σ) (law (patch ρ.cells ρ.values)) ρ.law := by
  -- Condition first on the fixed cells. Then a configuration is in `[ρ]` unless a fresh node has its label in `Z`.
  have in_two_steps : (law (patch ρ.cells ρ.values)).cond ρ.Holds = ρ.law := by
    unfold patch
    rw [← cond_agree, Law.cond_cond (pr_unif_pos ⟨x, possible.agrees, possible⟩)]
    exact congrArg _ (funext fun _ => propext (and_iff_right_of_imp Holds.agrees))
  rw [← in_two_steps]
  refine (close_cond _ _).mono (le_trans ((unif W.Config).pr_mono fun y => not_imp_comm.1 fun no_hit => ?_)
    (pr_hits_le sparse (fun j => Fixed ρ.cells j.1) ρ.values (S := ∅) (by simp) ρ.labels))
  exact ⟨fun j fixed => patch_fix fixed j.2, fun c node mem =>
    by_contra fun free => no_hit ⟨c, by simp [Fixed, free, node.1], node.1, node.2, mem⟩⟩

/-! ## What a restriction determines -/

/-- The label is in `Z`, or outside the random part. -/
def Covers (ρ : W.Restriction) (h : W.Label) : Prop := W.Unfixed h → h ∈ ρ.labels

namespace Holds
variable (holds : ρ.Holds x) (holds' : ρ.Holds x')
include holds

/-- Every path to a covered label runs through fixed cells and covered labels. -/
theorem last_step (reachable : Reach ∅ x (W.parent c)) (covered : ρ.Covers (child x c)) :
    Fixed ρ.cells c ∧ ρ.Covers (W.parent c) :=
  have mem (unfixed : W.Unfixed (W.parent c)) : c ∈ ρ.cells :=
    holds.closed c ⟨unfixed, reachable⟩ (covered ((unfixed_child x c).2 unfixed))
  ⟨or_not_of_imp mem, fun unfixed => ρ.parent_mem c (mem unfixed)⟩

include holds'

theorem value_eq (fixed : Fixed ρ.cells c) (b : Bool) : x' (c, b) = x (c, b) :=
  (holds'.agrees (c, b) fixed).trans (holds.agrees (c, b) fixed).symm

theorem child_eq (fixed : Fixed ρ.cells c) : child x' c = child x c := child_congr (holds.value_eq holds' fixed _)

theorem reach (covered : ρ.Covers h) (path : Reach ∅ x h) : Reach ∅ x' h := by
  induction path with
  | root root => exact .root root
  | base mem => exact .base mem
  | step path ih =>
    obtain ⟨fixed, covered⟩ := holds.last_step path covered
    exact holds.child_eq holds' fixed ▸ .step (ih covered)

/-- A covered label has the same height in all the configurations of `[ρ]`. -/
theorem height (covered : ρ.Covers h) (path : HeightLe x h t) : HeightLe x' h t := by
  induction path with
  | base root low => exact .base root low
  | step _ path correct ih =>
    obtain ⟨fixed, covered⟩ := holds.last_step (HeightLe.reach path) covered
    exact .step' trivial (holds.child_eq holds' fixed) (ih covered)
      ((isCorrect_congr (holds.value_eq holds' fixed _)).2 correct)

end Holds
end Restriction
end WalkingOut.Oracle.Forest
