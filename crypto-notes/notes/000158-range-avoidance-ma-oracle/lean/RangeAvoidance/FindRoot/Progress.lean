import RangeAvoidance.FindRoot.Distance
import RangeAvoidance.FindRoot.Labelings
import RangeAvoidance.Checksums.Definitions

/-!
# Why every iteration makes progress (Section 9.5)

The algorithm corrects one row at a time. It keeps a bound on the total distance of the row from the truth, and asks
Merlin for changes that score nearly that much. If he has them, the row gets closer. If not, it was closer to begin
with, since he could have sent the truth. In this file Arthur's samples are taken to be accurate, so nothing is random.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {N B h : ℕ} (G : Str N → Str B) (Y : Word B)

/-- The fraction `ε` by which the bound falls in an iteration. -/
def slack (N : ℕ) : ℝ := 1 / (10 * (N + 2))

/-- The bound `φ` on the total distance when `t` iterations remain. -/
def bound (N t : ℕ) : ℝ := (1 + slack N) ^ t / 2

/-- The total distance of the row `d` of `c` from that of the canonical labeling `best`. -/
def potential (best c : Labeling N h) (d : ℕ) : ℝ :=
  ∑ a, (changeSize G (target h Y (pathTo a d) (best.view d a).2) (c.row d a) (best.row d a) : ℝ)

/-- The score of a change of a local view at the depth `d`. The old view tells Arthur what the target is. -/
def viewScore (d : ℕ) (x : Change h (View N)) : ℝ := score G (target h Y (pathTo x.1 d) x.2.1.2) x.2.1.1 x.2.2.1

/-- **Arthur's check (Procedure 9.6),** on samples `S` of the changes at each depth. Nothing has changed one level down, and
the changes at the depth `d` score nearly as much as the bound. -/
def Better (d t : ℕ) (S : ℕ → Sample h (View N)) : Prop :=
  (S (d + 1)).2 = ∅ ∧ (1 - slack N) * bound N t ≤ 2 ^ (S d).1 * ∑ x ∈ (S d).2, viewScore G Y d x

/-- The two samples that Arthur uses give good estimates: of the number of changes one level down, and of the score. -/
def Accurate (d : ℕ) (c c' : Labeling N h) (S : ℕ → Sample h (View N)) : Prop :=
  (S (d + 1)).Estimates (c.view (d + 1)) (c'.view (d + 1)) (fun _ => 1) (slack N) ∧
    (S d).Estimates (c.view d) (c'.view d) (viewScore G Y d) (slack N)

/-- **The invariant.** The views one level down are right, and the total distance at the depth `d` is within the bound. -/
def Within (best : Labeling N h) (d t : ℕ) (c : Labeling N h) : Prop :=
  c.view (d + 1) = best.view (d + 1) ∧ potential G Y best c d ≤ bound N t

theorem slack_pos (N : ℕ) : 0 < slack N := by unfold slack; positivity
theorem slack_mul (N : ℕ) : slack N * (N + 2) = 1 / 10 := by unfold slack; field_simp
theorem slack_le (N : ℕ) : slack N ≤ 1 / 20 := by nlinarith [slack_mul N, slack_pos N, N.cast_nonneg (α := ℝ)]
theorem bound_pos (N t : ℕ) : 0 < bound N t := by have := slack_pos N; unfold bound; positivity

theorem mem_differences_iff {V : Type} {w w' : Str h → V} {a : Str h} : a ∈ differences w w' ↔ w a ≠ w' a := by
  simp [differences]

/-- An accurate sample is empty if and only if nothing has changed. -/
theorem Sample.Estimates.empty_iff {V : Type} {S : Sample h V} {w w' : Str h → V}
    (est : S.Estimates w w' (fun _ => 1) (slack N)) : S.2 = ∅ ↔ w = w' := by
  have same : w = w' ↔ ((differences w w').card : ℝ) = 0 := by
    simp [Finset.eq_empty_iff_forall_notMem, mem_differences_iff, funext_iff]
  rw [same, ← Finset.card_eq_zero, ← Nat.cast_eq_zero (R := ℝ)]
  simp only [Sample.Estimates, Finset.sum_const, nsmul_eq_mul, mul_one, abs_le] at est
  have pos : (0 : ℝ) < 2 ^ S.1 := by positivity
  have := (differences w w').card.cast_nonneg (α := ℝ)
  have := S.2.card.cast_nonneg (α := ℝ)
  constructor <;> intro zero <;> rw [zero] at est <;> nlinarith [slack_le N, est.1, est.2]

variable {G Y} {best c c' : Labeling N h} {d t : ℕ} {S : ℕ → Sample h (View N)}

/-- **Claim 9.8.** If the total distance exceeds the next bound, then Arthur accepts the truth. -/
theorem better_of_far (hbest : IsCanonical G Y best) (le : d ≤ h) (below : c.view (d + 1) = best.view (d + 1))
    (far : bound N t < potential G Y best c d) (accurate : Accurate G Y d c best S) : Better G Y d t S := by
  refine ⟨accurate.1.empty_iff.2 below, ?_⟩
  have changed (a) : a ∈ differences (c.view d) (best.view d) ↔ c.row d a ≠ best.row d a :=
    mem_differences_iff.trans (not_congr (Labeling.view_eq_iff below a))
  have full (a) (ha : a ∈ differences (c.view d) (best.view d)) : viewScore G Y d (a, c.view d a, best.view d a) =
      changeSize G (target h Y (pathTo a d) (best.view d a).2) (c.row d a) (best.row d a) := by
    rw [viewScore, Labeling.children_eq below]
    exact score_best (hbest d le a) ((changed a).1 ha)
  have total : ∑ a ∈ differences (c.view d) (best.view d), viewScore G Y d (a, c.view d a, best.view d a) =
      potential G Y best c d := (Finset.sum_congr rfl full).trans <| Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
    rw [not_not.1 (mt (changed a).2 ha), changeSize_self (hbest d le a).1, Nat.cast_zero]
  have few : ((differences (c.view d) (best.view d)).card : ℝ) ≤ potential G Y best c d := by
    rw [← total, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun a ha => (Nat.cast_le.2 (changeSize_pos ((changed a).1 ha))).trans (full a ha).ge
  have est := (abs_le.1 accurate.2).1
  rw [total] at est
  nlinarith [slack_pos N, slack_le N]

/-- **Claims 9.9 and 9.10.** Any labeling that Arthur accepts is within the next bound. -/
theorem Within.of_better (hbest : IsCanonical G Y best) (le : d ≤ h) (old : Within G Y best d (t + 1) c)
    (accurate : Accurate G Y d c c' S) (better : Better G Y d t S) : Within G Y best d t c' := by
  have below : c.view (d + 1) = c'.view (d + 1) := accurate.1.empty_iff.1 better.1
  refine ⟨below.symm.trans old.1, ?_⟩
  have est := (abs_le.1 accurate.2).2
  generalize hD : differences (c.view d) (c'.view d) = D at est
  -- Each change pays for its score, and for one unit more, out of twice its old distance.
  have drop : potential G Y best c' d + ∑ a ∈ D, (viewScore G Y d (a, c.view d a, c'.view d a) + 1) ≤
      2 * potential G Y best c d := by
    rw [potential, potential, Finset.mul_sum, ← hD, differences, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    split
    · rw [viewScore, Labeling.children_eq old.1, ← add_assoc]
      exact distance_add_score_le (hbest d le a) _ _
    · next same =>
      rw [(Labeling.view_eq_iff below a).1 (not_not.1 same), add_zero, two_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  -- A high score takes many changes.
  have many : ∑ a ∈ D, viewScore G Y d (a, c.view d a, c'.view d a) ≤ ∑ _a ∈ D, (N + 2 : ℝ) :=
    Finset.sum_le_sum fun a _ => (abs_le.1 abs_score_le).2
  rw [Finset.sum_add_distrib] at drop
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at drop many
  have before : potential G Y best c d ≤ (1 + slack N) * bound N t := old.2.trans_eq (by unfold bound; ring)
  have high := better.2
  have := slack_pos N
  have := slack_le N
  have := bound_pos N t
  have := D.card.cast_nonneg (α := ℝ)
  have enough : (1 - slack N) * bound N t ≤ D.card * (N + 2) + slack N * D.card := by linarith
  have scaled : slack N * ((1 - slack N) * bound N t) ≤ D.card * (1 / 10) + slack N * (slack N * D.card) := by
    rw [← slack_mul N]; nlinarith
  have small : slack N * D.card ≤ D.card / 20 := by nlinarith
  have : slack N * (slack N * D.card) ≤ D.card / 20 := by nlinarith
  have : slack N * (slack N * bound N t) ≤ slack N * bound N t / 20 := by
    nlinarith [mul_pos (slack_pos N) (bound_pos N t)]
  nlinarith

/-- The number of iterations for one row. -/
def iterations (N h : ℕ) : ℕ := 10 * (N + 2) * (h + (N + 1) + 1)

/-- The first bound holds for every row. -/
theorem within_start (below : c.view (d + 1) = best.view (d + 1)) : Within G Y best d (iterations N h) c := by
  have doubles : 2 ≤ (1 + slack N) ^ (10 * (N + 2)) :=
    le_trans (by push_cast; linarith [slack_mul N]) (one_add_mul_le_pow (by linarith [slack_pos N]) _)
  refine ⟨below, ?_⟩
  calc potential G Y best c d ≤ ∑ _a : Str h, (2 : ℝ) ^ (N + 1) :=
        Finset.sum_le_sum fun a _ => by exact_mod_cast changeSize_le.trans Nat.lt_two_pow_self.le
    _ = 2 ^ (h + (N + 1) + 1) / 2 := by simp [pow_add]
    _ ≤ bound N (iterations N h) := by rw [bound, iterations, pow_mul]; gcongr

/-- The last bound is below 1, so the row is exactly right. -/
theorem Within.exact (within : Within G Y best d 0 c) : c.view d = best.view d :=
  funext fun a => (Labeling.view_eq_iff within.1 a).2 <| by_contra fun ne => by
    have one : (1 : ℝ) ≤ potential G Y best c d :=
      le_trans (by exact_mod_cast changeSize_pos ne) (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ a))
    have := one.trans within.2
    norm_num [bound] at this

end RangeAvoidance
