import CollisionMemory.Clusters.Dial
import Shared.LinearAlgebra.Numerical

/-!
# Values in tiers

Taking the maximum treats the values unequally. To restore the symmetry, we rank a value first by a tier, which the
algorithm does not see. There are `6B` tiers, each with a copy of every value. Positions start in the lower five sixths, and
the clusters lie in the top sixth. For large `B`, ties between tiers are rare, and the clusters simply overwrite each other
in a random order. A position joins `log(6/5)` clusters on average; the paper has `ν = 1/6`.
-/

noncomputable section
namespace CollisionMemory
open Finset

/-- A value together with its tier, in the order that compares tiers first. -/
abbrev Rank (Y : Type) [Fintype Y] (B : ℕ) := Fin (6 * B * Fintype.card Y)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] {B : ℕ}

/-- The rank with a given tier and value. -/
def rank : Fin (6 * B) × Y ≃ Rank Y B := ((Equiv.refl _).prodCongr (Fintype.equivFin Y)).trans finProdFinEquiv

/-- The input that the algorithm sees. -/
def values (g : X → Rank Y B) : X → Y := fun j => (rank.symm (g j)).2

theorem rank_val (l : Fin (6 * B)) (y : Y) : (rank (l, y) : ℕ) = Fintype.equivFin Y y + Fintype.card Y * l := rfl

theorem rank_bounds (l : Fin (6 * B)) (y : Y) :
    l.val * Fintype.card Y ≤ (rank (l, y)).val ∧ (rank (l, y)).val < (l.val + 1) * Fintype.card Y := by
  have := (Fintype.equivFin Y y).isLt
  rw [rank_val, Nat.add_mul, Nat.mul_comm l.val]
  omega

theorem rank_lt_rank {l l' : Fin (6 * B)} (h : l < l') (y y' : Y) : rank (l, y) < rank (l', y') :=
  Nat.lt_of_lt_of_le (rank_bounds l y).2 ((Nat.mul_le_mul_right _ h).trans (rank_bounds l' y').1)

/-- The rates telescope. -/
theorem sum_log_steps {m n : ℕ} (le : m ≤ n) :
    (∑ r : Fin n, if m ≤ r.val then Real.log (r.val + 1) - Real.log r.val else 0) = Real.log n - Real.log m := by
  rw [Fin.sum_univ_eq_sum_range fun r => if m ≤ r then Real.log (r + 1) - Real.log r else 0]
  induction n, le using Nat.le_induction with
  | base => rw [sub_self]; exact sum_eq_zero fun r hr => ite_eq_right (not_le.2 (mem_range.1 hr))
  | succ n le ih => rw [sum_range_succ, ih, ite_eq_left le]; push_cast; ring

theorem pr_val_lt {n m : ℕ} [Nonempty (Fin n)] (le : m ≤ n) {E : Fin n → Prop} (h : ∀ r, E r ↔ r.val < m) :
    (unif (Fin n)).pr E = m / n := by
  obtain rfl : E = fun r => r.val < m := funext fun r => propext (h r)
  rw [pr_unif, Fin.card_filter_val_lt, min_eq_right le, Fintype.card_fin]

variable [Nonempty Y] [NeZero B]

instance : Nonempty (Rank Y B) := ⟨rank (⟨0, Nat.mul_pos (by decide) (NeZero.pos B)⟩, Classical.arbitrary Y)⟩

theorem lowRanks_pos : 0 < 5 * B * Fintype.card Y := Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos B)) Fintype.card_pos

omit [Nonempty Y] [NeZero B] in
theorem lowRanks_le : 5 * B * Fintype.card Y ≤ 6 * B * Fintype.card Y := Nat.mul_le_mul_right _ (by omega)

/-- A value that starts uniform below `m`, and is raised to each `r ≥ m` at the rate `log (1 + 1/r)`, ends uniform. -/
theorem ends_uniform {m n : ℕ} [Nonempty (Fin n)] (pos : 0 < m) (le : m ≤ n) (a : Fin n) :
    ((unif (Fin n)).cond fun r => r.val < m).pr (· ≤ a) *
      Real.exp (-∑ r : Fin n, if a < r then (if m ≤ r.val then Real.log (r.val + 1) - Real.log r.val else 0) else 0) =
      (unif (Fin n)).pr (· ≤ a) := by
  have m_pos : (0 : ℝ) < m := Nat.cast_pos.2 pos
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (pos.trans_le le)
  have low := pr_val_lt le fun _ => Iff.rfl
  have above (r : Fin n) : a < r ∧ m ≤ r.val ↔ max m (a.val + 1) ≤ r.val := by rw [Fin.lt_def]; omega
  simp only [← ite_and, above]
  rw [sum_log_steps (max_le le a.isLt), neg_sub, Real.exp_sub, Real.exp_log n_pos,
    Real.exp_log (Nat.cast_pos.2 (lt_max_of_lt_left pos)), Law.pr_cond (by rw [low]; positivity), low,
    pr_val_lt (m := min m (a.val + 1)) (by omega) fun r => by rw [Fin.le_def]; omega,
    pr_val_lt (m := a.val + 1) a.isLt fun r => by rw [Fin.le_def]; omega]
  rcases le_total m (a.val + 1) with h | h
  · rw [min_eq_left h, max_eq_right h]; field_simp
  · rw [min_eq_right h, max_eq_left h]; field_simp

variable (Y B) in
/-- The clusters in the top sixth of the tiers. -/
def tiers : Clusters (Rank Y B) where
  rate r := if 5 * B * Fintype.card Y ≤ r.val then Real.log (r.val + 1) - Real.log r.val else 0
  rate_nonneg r := by
    split_ifs with h
    exacts [sub_nonneg.2 (Real.log_le_log (Nat.cast_pos.2 (lowRanks_pos.trans_le h)) (by linarith)), le_rfl]
  base := (unif (Rank Y B)).cond fun r => r.val < 5 * B * Fintype.card Y
  uniform a := by convert ends_uniform (lowRanks_pos (Y := Y) (B := B)) lowRanks_le a

theorem rate_of_low {l : Fin (6 * B)} (h : l.val < 5 * B) (y : Y) : (tiers Y B).rate (rank (l, y)) = 0 :=
  ite_eq_right (not_le.2 ((rank_bounds l y).2.trans_le (Nat.mul_le_mul_right _ h)))

theorem rate_of_high {l : Fin (6 * B)} (h : 5 * B ≤ l.val) (y : Y) :
    (tiers Y B).rate (rank (l, y)) = Real.log ((rank (l, y)).val + 1) - Real.log (rank (l, y)).val :=
  ite_eq_left ((Nat.mul_le_mul_right _ h).trans (rank_bounds l y).1)

theorem rate_le (l : Fin (6 * B)) (y : Y) : (tiers Y B).rate (rank (l, y)) ≤ 1 / (l.val * Fintype.card Y) := by
  rcases Nat.lt_or_ge l.val (5 * B) with h | h
  · rw [rate_of_low h]; positivity
  have pos : (0 : ℝ) < l.val * Fintype.card Y := by
    exact_mod_cast (lowRanks_pos (Y := Y)).trans_le (Nat.mul_le_mul_right _ h)
  have le : (l.val * Fintype.card Y : ℝ) ≤ (rank (l, y)).val := by exact_mod_cast (rank_bounds l y).1
  rw [rate_of_high h]
  refine (Real.log_sub_log_le (pos.trans_le le) (by positivity)).trans ?_
  rw [add_sub_cancel_left]
  exact one_div_le_one_div_of_le pos le

theorem le_rate {l : Fin (6 * B)} (h : 5 * B ≤ l.val) (y : Y) :
    1 / ((l.val + 1) * Fintype.card Y) ≤ (tiers Y B).rate (rank (l, y)) := by
  have pos : (0 : ℝ) < (rank (l, y)).val :=
    Nat.cast_pos.2 ((lowRanks_pos (Y := Y)).trans_le ((Nat.mul_le_mul_right _ h).trans (rank_bounds l y).1))
  have le : ((rank (l, y)).val + 1 : ℝ) ≤ (l.val + 1) * Fintype.card Y := by exact_mod_cast (rank_bounds l y).2
  have step := Real.log_sub_log_le (x := (rank (l, y)).val + 1) (by positivity) pos
  rw [sub_add_cancel_left, neg_div] at step
  rw [rate_of_high h]
  linarith [one_div_le_one_div_of_le (by positivity) le]

/-- The total rate is `log (6/5)`. -/
theorem sum_rate_le : ∑ r, (tiers Y B).rate r ≤ 0.1825 := by
  refine (sum_log_steps lowRanks_le).le.trans ?_
  have B_pos : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  have Y_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  rw [← Real.log_div (by positivity) (by positivity),
    show (6 * B * Fintype.card Y / (5 * B * Fintype.card Y) : ℝ) = 6 / 5 by field_simp]
  numerical

theorem sum_rate_le_one : ∑ r, (tiers Y B).rate r ≤ 1 := sum_rate_le.trans (by norm_num)

variable (X Y B) in
/-- The dial for collisions of a function from `X` to `Y`. -/
def collisionDial : Dial (X → Y) := ((tiers Y B).dial X).map values

end CollisionMemory
