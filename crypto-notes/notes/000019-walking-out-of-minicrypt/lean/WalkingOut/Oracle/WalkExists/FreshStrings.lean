import WalkingOut.Oracle.Construction.Walk
import WalkingOut.Oracle.Forest.Collisions
import WalkingOut.Oracle.WalkExists.Tests

/-!
# The height of a fresh string (Section 10.4, condition (End test))

A fresh string has the height of the root that it comes from, unless another node has the same label. So the end test
makes no error in a forest without collisions.
-/

namespace WalkingOut.Oracle.Shape
open Cryptography Forest
variable {P : Shape} {x : P.forest.Config} {t : ℕ} {σ : ℝ}

/-- The extended height `t`, which means dead if `t > R`, is at most `u` when it is measured in bits. -/
def BitsLe (P : Shape) (t u : ℕ) : Prop := t ≤ P.R ∧ P.α * t ≤ u

/-- The label `h` has the extended height `t`. -/
def HasHeight (x : P.forest.Config) (h : P.forest.Label) (t : ℕ) : Prop := ∀ u, HeightLe x h u ↔ P.BitsLe t u

/-- The extended height after one letter. A mask keeps it, the correct move `m = 0` lowers it by one, and any other move
makes it dead. -/
def next (P : Shape) (t : ℕ) : (isMove : Bool) → (m : Str P.α) → ℕ
  | false, _ => t
  | true, m => if m = 0 ∧ t ≤ P.R then t - 1 else P.R + 1

theorem next_mask (m : Str P.α) : P.next t false m = t := rfl

theorem bitsLe_next (isMove : Bool) (m : Str P.α) (u : ℕ) :
    P.BitsLe (P.next t isMove m) u ↔ (isMove → m = 0) ∧ P.BitsLe t (u + if isMove then P.α else 0) := by
  cases isMove
  · simp [next]
  by_cases correct : m = 0 <;> by_cases alive : t ≤ P.R <;> simp [next, BitsLe, correct, alive, Nat.mul_sub_one]
  omega

/-! ## The maps of the walk, as children -/

@[simp] theorem walk_fresh (j t : ℕ) (r : Str P.κ) :
    (walk x).fresh j t r = childString x (j - 1) (P.rootAt t) false r := rfl

@[simp] theorem walk_remask (j : ℕ) (Y : Str P.s) (r : Str P.κ) :
    (walk x).remask j (Y, r) = childString x j (.inr Y) false r := rfl

@[simp] theorem walk_step (j : ℕ) (Y : Str P.s) (r : Str P.κ) :
    (walk x).step j (Y, r) = childString x j (.inr Y) true r := rfl

theorem walk_moved (alive : t ≤ P.R) (j : ℕ) (m : Str P.α) (r : Str P.κ) :
    (walk x).moved j t m r = childString x (j - 1) (P.rootAt (P.next t true m)) false r := by
  by_cases correct : m = 0 <;> simp [WalkMaps.moved, walk, next, correct, alive]

/-! ## Their heights -/

theorem hasHeight_root (x : P.forest.Config) (j : Fin (P.T + 1)) (t : ℕ) : HasHeight x (j, P.rootAt t) t := fun u => by
  refine ⟨fun path => ?_, fun ⟨alive, low⟩ => .base ⟨⟨t, by omega⟩, ?_, alive, rfl⟩ low⟩
  · obtain ⟨_, ⟨_, ⟨⟩, alive, rfl⟩, low⟩ | ⟨c, -, ⟨⟩, -⟩ := path.inv
    rw [Fin.coe_clamp] at alive low
    rw [min_eq_left (by omega)] at alive low
    exact ⟨alive, low⟩
  · simpa [rootAt, Fin.ext_iff] using Nat.le_succ_of_le alive

/-- A fresh string has the height of its root, unless another node has the same label. -/
theorem hasHeight_fresh {j : Fin P.T} {r : Str P.κ} (unique : ∀ c, Reach ∅ x (P.forest.parent c) →
    child x c = child x (j, P.rootAt t, false, r) → c = (j, P.rootAt t, false, r)) :
    HasHeight x (child x (j, P.rootAt t, false, r)) t := fun u => by
  rw [heightLe_child_iff unique, ← hasHeight_root x j.castSucc t u]
  simp [IsCorrect]

/-- That is unlikely, if its cell is not fixed. -/
theorem pr_wrong_height_le (sparse : P.forest.Sparse 1 σ) {U : Finset P.forest.Cell} (x₀ : P.forest.Config)
    {j : Fin P.T} {r : Str P.κ} (new : (j, P.rootAt t, false, r) ∉ U) :
    ((outside U x₀).pr fun x => ¬HasHeight x (child x (j, P.rootAt t, false, r)) t) ≤ σ * σ := by
  refine le_trans ((unif P.forest.Config).pr_mono fun y => not_imp_comm.1 fun no_collision => ?_)
    (pr_collides_le sparse (fun j => Fixed U j.1) x₀ (Finset.card_singleton (j.castSucc, P.rootAt t)).le)
  exact hasHeight_fresh fun c reachable same => by_contra fun ne => no_collision
    ⟨(j, P.rootAt t, false, r), by simpa [Fixed] using new, trivial, .base (Finset.mem_singleton_self _),
      c, ne, reachable.mono (Finset.empty_subset _), same.symm⟩

/-- **(End test) holds without error** when there are no collisions. -/
theorem walk_ends (distinct : CollisionFree x) (moves : 0 < P.α) (steps : 0 < P.R) (clocks : 0 < P.T) :
    (walk x).Ends P.R P.T 0 := by
  let last : Fin P.T := ⟨P.T - 1, by omega⟩
  have accepts {t} (alive : t ≤ P.R) (r : Str P.κ) : (walk x).atBottom ((walk x).fresh P.T t r) = 1 ↔ t = 0 := by
    have label : (Fin.last _, .inr ((walk x).fresh P.T t r)) = child x (last, P.rootAt t, false, r) :=
      Prod.ext (Fin.ext (Nat.sub_add_cancel clocks).symm) (congrArg Sum.inr (childString_eq x last ..))
    have rooted := ((hasHeight_root x last.castSucc t _).2 ⟨alive, le_rfl⟩).reach (S := ∅)
    have height := hasHeight_fresh (j := last) (r := r) fun c reachable => distinct c _ trivial reachable rooted
    rw [← label] at height
    simpa [walk, BitsLe, alive, moves.ne'] using height 0
  exact ⟨(Law.pr_eq_zero _ fun r rejects => rejects ((accepts P.R.zero_le r).2 rfl)).le,
    (Law.pr_eq_zero _ fun r => mt (accepts le_rfl r).1 steps.ne').le⟩

end WalkingOut.Oracle.Shape
