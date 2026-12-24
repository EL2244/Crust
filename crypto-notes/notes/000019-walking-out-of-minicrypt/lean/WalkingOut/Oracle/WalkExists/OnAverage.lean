import WalkingOut.Oracle.WalkExists.DetachedGame
import WalkingOut.Oracle.WalkExists.Games

/-!
# The four games, on average over the oracle (Section 10.4)

In (Re-randomization) and (Step), the last string on either side looks like a detached top, and its height has the same
distribution on both sides. In (Top) the heights differ, but they are too great to be read.
-/

noncomputable section
namespace WalkingOut.Oracle.Shape
open Cryptography Finset Forest
variable {P : Shape} {B S θ t : ℕ} {σ : ℝ} {U : Finset P.forest.Cell} {x₀ : P.forest.Config}

/-- A fresh string of clock `j + 1`, at the height to which a random letter leads from height `t`. -/
def freshAfter (j t : ℕ) (isMove : Bool) (x : P.forest.Config) : Law (Str P.s) :=
  (unif (Str P.α)).bind fun m => randomChild j (P.rootAt (P.next t isMove m)) false x

/-- A random child looks like such a string, since both look like the same detached top. -/
theorem child_looks_fresh {j : Fin P.T} {b : P.Body} (few : #{c ∈ U | c.1 = j} ≤ B)
    (height : ∀ y, HasHeight (patch U x₀ y) (j.castSucc, b) t) (isMove : Bool) :
    Alike (outside U x₀) S θ (2 * P.guessing B S) (randomChild j b isMove) (freshAfter j t isMove) := fun D => by
  unfold freshAfter
  rw [two_mul, verdict_bind]
  exact (child_looks_detached few height isMove D).trans (.bind _ fun m => (fresh_looks_detached few _ D).symm)

/-- If all the cells before its clock are fixed, a label keeps its height. -/
theorem HasHeight.patch {x : P.forest.Config} {h : P.forest.Label} (height : HasHeight x h t)
    (fixed : ∀ c : P.forest.Cell, c.1.val < h.1 → c ∈ U) (y : P.forest.Config) :
    HasHeight (patch U x y) h t := fun u => by
  rw [← height u]
  constructor <;> exact (·.of_earlier fun c b earlier => by rw [patch_fix (.inl (fixed c earlier))])

/-- **(Re-randomization) and (Step).** Beside a fresh string `Y`, a random child of `Y` looks like a second fresh
string. To see this, fix the coins of `Y` and all the cells up to its own. -/
theorem pair_looks_fresh (sparse : P.forest.Sparse 1 σ) (few : #U ≤ B) {j : ℕ} (early : j + 1 < P.T) (t : ℕ)
    (isMove : Bool) :
    Alike (outside U x₀) S θ (2 * P.guessing B S + σ * σ + B / 2 ^ P.κ)
      (fun x => (randomChild j (P.rootAt t) false x).bind fun Y => (randomChild (j + 1) (.inr Y) isMove x).map (Y, ·))
      fun x => (randomChild j (P.rootAt t) false x).bind fun Y => (freshAfter (j + 1) t isMove x).map (Y, ·) := by
  have nonneg := sparse.nonneg
  let first : Fin P.T := ⟨j, by omega⟩
  let U' : Finset P.forest.Cell := U ∪ univ.filter fun c : P.forest.Cell => c.1.val < j + 1
  have fixed (c : P.forest.Cell) (earlier : c.1.val < j + 1) : c ∈ U' :=
    mem_union_right _ ((mem_filter_univ c).2 earlier)
  have few' : #{c ∈ U' | c.1 = ⟨j + 1, early⟩} ≤ B := by
    refine (card_le_card fun c mem => ?_).trans few
    obtain ⟨mem, clock⟩ := mem_filter.1 mem
    simpa [U', clock] using mem
  simp only [randomChild.eq_1 j, law_bind]
  refine .given_coins (pr_coins_fixed_le (j := first) ((card_filter_le ..).trans few) (P.rootAt t) false)
    (by positivity) fun r new => ?_
  refine .given_cells (U' := U') subset_union_left (pr_wrong_height_le sparse x₀ new) (by positivity) fun x height => ?_
  let Y : Str P.s := (x ((first, P.rootAt t, false, r), false)).1
  have same_string (y) : childString (patch U' x y) j (P.rootAt t) false r = Y := by
    rw [childString_eq _ first, patch_fix (.inl (fixed _ j.lt_succ_self))]
  refine ((child_looks_fresh (b := .inr Y) few' ((not_not.1 height).patch fixed) isMove).map (Y, ·)).congr ?_ ?_ <;>
    simp [same_string]

/-- A fresh string of height at least `R - 1` looks like a uniform string. -/
theorem fresh_looks_dead (sparse : P.forest.Sparse 1 σ) (few : #U ≤ B) (j : Fin P.T) (high : P.R - 1 ≤ t) :
    Alike (outside U x₀) S θ (P.guessing B S + (P.dropping S θ + colliding B σ))
      (randomChild j (P.rootAt t) false) fun _ => unif (Str P.s) := fun D =>
  (fresh_looks_detached ((card_filter_le ..).trans few) t D).trans (high_tree_looks_dead sparse few high D)

/-- A bound on the average advantage that serves for all four games. -/
def averageBound (P : Shape) (B S θ : ℕ) (σ : ℝ) : ℝ := 3 * P.guessing B S + 2 * P.dropping S θ + 2 * colliding B σ

/-- **(Top).** A move at the top cannot be seen, since the string looks dead with or without it. -/
theorem top_hides_move (sparse : P.forest.Sparse 1 σ) (few : #U ≤ B) (j : Fin P.T) :
    Alike (outside U x₀) S θ (P.averageBound B S θ σ) (freshAfter j P.R true) (randomChild j (P.rootAt P.R) false) := by
  have dead {t} (high : P.R - 1 ≤ t) := fresh_looks_dead (x₀ := x₀) (S := S) (θ := θ) sparse few j high
  have moved := Alike.bind (unif (Str P.α)) fun m => dead (t := P.next P.R true m) (by rw [next]; split_ifs <;> omega)
  simp only [Law.bind_const] at moved
  exact (moved.trans (dead (P.R.sub_le 1)).symm).mono (by rw [averageBound, ← sub_nonneg]; ring_nf; positivity)

/-- **On average, the advantage is small,** in every game and for every restriction. -/
theorem average_advantage_le (sparse : P.forest.Sparse 1 σ) (few : #U ≤ B) {g : Game} {j : ℕ}
    (played : g.IsPlayed P.R P.T j t) :
    Alike (outside U x₀) S θ (P.averageBound B S θ σ) (fun x => law (g.challenge (walk x) j t true))
      fun x => law (g.challenge (walk x) j t false) := by
  have nonneg := sparse.nonneg
  obtain ⟨first, last⟩ := played.clock_mem
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' first
  have pair (early : j + 1 < P.T) (t : ℕ) (isMove : Bool) (shown : Str P.α) :=
    ((pair_looks_fresh (x₀ := x₀) (S := S) (θ := θ) sparse few early t isMove).map (shown, ·)).mono
      (δ := P.averageBound B S θ σ) (by rw [averageBound, guessing, colliding, ← sub_nonneg]; ring_nf; positivity)
  cases g
  case' remask => convert pair played.2.1 t false 0 using 2
  case' remaskMoved => convert Alike.bind (unif _) fun m => pair played.2.1 (P.next t true m) false m using 2
  case' step => convert pair played.2.1 t true 0 using 2
  case' top =>
    obtain rfl : t = P.R := played.2.2
    have top := top_hides_move (x₀ := x₀) (S := S) (θ := θ) sparse few ⟨j, last⟩
    convert top.map (B := Challenge P.α P.s) (0, 0, ·) using 2
  -- These are the challenges of the games, with the coins drawn in another order.
  all_goals
    ext
    simp [Game.challenge, randomChild, freshAfter, next_mask, walk_moved played.height_le, ex_unif_pair,
      (unif (Str P.α)).ex_comm (unif (Str P.κ))]

end WalkingOut.Oracle.Shape
