import CoinFlipping.LongMessages.Potential

/-!
# The random coalition against a monotone function (Section 9.2)

We reserve two new messages, a smallest `⊥` and a largest `⊤`, for the random players, so that the input records who
they are. In the set `A`, where the output is `true`, these count as the smallest and the largest ordinary message. In
the set `B`, where it is `false`, both count as the largest, so that `B` does not depend on which of them is sent.
-/

noncomputable section

namespace CoinFlipping

open Finset

namespace Reserved

variable {n m : ℕ} {β : ℝ}

/-- The ordinary messages lie between the two reserved ones. -/
def ordinary (x : Fin (m + 1)) : Fin (m + 3) := ⟨x + 1, by omega⟩

/-- The paper's `y⁻`, which reads `⊥` as the smallest ordinary message and `⊤` as the largest. -/
def low (y : Fin (m + 3)) : Fin (m + 1) := ⟨min (y - 1) m, by omega⟩

/-- The paper's `y⁺`, which reads both as the largest. -/
def high (y : Fin (m + 3)) : Fin (m + 1) := low (if y = ⊥ then ⊤ else y)

theorem low_ordinary (x : Fin (m + 1)) : low (ordinary x) = x := Fin.ext (by simp [low, ordinary, x.is_le])

theorem high_ordinary (x : Fin (m + 1)) : high (ordinary x) = x := by
  rw [high, ite_eq_right fun h => x.1.succ_ne_zero (congrArg Fin.val h), low_ordinary]

theorem low_mono : Monotone (low (m := m)) := fun _ _ h => min_le_min (Nat.sub_le_sub_right h 1) (le_refl m)

theorem low_le_high (y : Fin (m + 3)) : low y ≤ high y := low_mono (by split_ifs <;> simp)

/-- A player's message: a reserved one if it is among the random players, and otherwise its ordinary message `x`. -/
def message (random : Bool) (x : Fin (m + 1)) (up : Bool) : Fin (m + 3) :=
  if random then if up then ⊤ else ⊥ else ordinary x

/-- One factor of the paper's `ν_p`. -/
def messageLaw (m : ℕ) (β p : ℝ) : Law (Fin (m + 3)) :=
  (coin β).bind fun random => (unif _).bind fun x => (coin p).map (message random x)

theorem movesDown (hβ : 0 ≤ β) (hβ' : β ≤ 1) (p q : ℝ) (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    MovesDown (β * (p - q)) (messageLaw m β p) (messageLaw m β q) := fun φ => by
  simp only [messageLaw, Law.ex_bind, Law.ex_map, ex_coin hβ hβ', message, ite_true, Bool.false_eq_true, ite_false,
    Law.ex_const]
  simp only [ex_coin hq (hqp.trans hp), ex_coin (hq.trans hqp) hp, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem map_high (p q : ℝ) : (messageLaw m β p).map high = (messageLaw m β q).map high := by
  have (random up : Bool) (x : Fin (m + 1)) : high (message random x up) = if random then low ⊤ else x := by
    cases random
    · exact high_ordinary x
    · cases up <;> simp [message, high]
  exact Law.ext' fun φ => by simp only [messageLaw, Law.ex_bind, Law.ex_map, this, Law.ex_const]

variable {read : Fin (m + 3) → Fin (m + 1)} {C : Set (Fin n → Fin (m + 1))} {H : Finset (Fin n)}

/-- The reserved messages give a coalition no new options. -/
theorem mem_stuck_read (h : ∀ x, read (ordinary x) = x) {y : Fin n → Fin (m + 3)} :
    y ∈ stuck H {z | (fun i => read (z i)) ∈ C} ↔ (fun i => read (y i)) ∈ stuck H C := by
  refine ⟨fun hy x hx => ?_, fun hy z hz => hy _ fun i hi => congrArg read (hz i hi)⟩
  have : (fun i => read (if i ∈ H then ordinary (x i) else y i)) = x :=
    funext fun i => by split_ifs with hi; exacts [h _, (hx i hi).symm]
  exact this ▸ hy (fun i => if i ∈ H then ordinary (x i) else y i) fun i hi => ite_eq_right hi

/-- Unless `H` is stuck at the other value, `H` and the random players together can force `b`. -/
theorem le_ex_pr_canForce (h : ∀ x, read (ordinary x) = x) (f : (Fin n → Fin (m + 1)) → Bool) (b : Bool) (p : ℝ) :
    1 - ((messageLaw m β p).iid _).pr (· ∈ stuck H {y | (f fun i => read (y i)) = !b}) ≤
      (randomSubset (Fin n) β).ex fun R => (unif _).pr (CanForce (H ∪ R) f b) := by
  rw [← Law.pr_not, randomSubset, Law.ex_map, unif_fun]
  simp only [Law.iid, messageLaw]
  rw [Law.pi_bind, Law.pr_bind]
  refine Law.ex_mono _ fun random => ?_
  rw [Law.pi_bind, Law.pr_bind]
  refine Law.ex_mono _ fun x => ?_
  split_ifs with forces
  · exact Law.pr_le_one _ _
  rw [Law.pi_map, Law.pr_map]
  refine (Law.pr_eq_zero _ fun up => not_not.2 ((mem_stuck_read (C := {x | f x = !b}) h).2 ?_)).le
  rw [canForce_iff_not_stuck, not_not, union_comm, ← stuck_stuck] at forces
  exact forces _ fun i hi => by simp [message, show random i = false by simpa using hi, h]

end Reserved

open Reserved in
/-- **Theorem 9.1**, for a monotone function on a grid. -/
theorem random_coalition_of_monotone {n m : ℕ} {β η : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hη : 0 < η) (hη' : η ≤ 1)
    {f : (Fin n → Fin (m + 1)) → Bool} (hf : Monotone f) :
    ∃ (b : Bool) (H : Finset (Fin n)), H.card ≤ Real.exp (600 / (η ^ 2 * √β)) ∧
      1 - η ≤ (randomSubset (Fin n) β).ex fun R => (unif _).pr (CanForce (H ∪ R) f b) := by
  let A : Set (Fin n → Fin (m + 3)) := {y | (f fun i => low (y i)) = true}
  let B : Set (Fin n → Fin (m + 3)) := {y | (f fun i => high (y i)) = false}
  have mono {x y} (le : x ≤ y) : f x = true → f y = true := hf le
  have increasing : IsUpperSet A := fun y z le => mono fun i => low_mono (le i)
  have disjoint : Disjoint A B := Set.disjoint_left.2 fun y hA hB =>
    Bool.noConfusion ((mono (fun i => low_le_high (y i)) hA).symm.trans hB)
  have steady (H : Finset (Fin n)) (p : ℝ) : ((messageLaw m β p).iid _).pr (· ∈ stuck H B) =
      (((messageLaw m β p).map high).iid _).pr (· ∈ stuck H {x | f x = false}) := by
    simp only [Law.iid]
    rw [Law.pi_map, Law.pr_map]
    exact Law.pr_congr _ fun y => mem_stuck_read (C := {x | f x = false}) high_ordinary
  obtain ⟨H, p, small, rare | rare⟩ := exists_rarely_stuck hβ hβ' hη hη' (messageLaw m β) (movesDown hβ.le hβ') disjoint
    increasing fun H p q => by rw [steady, steady, map_high p q]
  · exact ⟨false, H, small, (sub_le_sub_left rare 1).trans (le_ex_pr_canForce low_ordinary f false p)⟩
  · exact ⟨true, H, small, (sub_le_sub_left rare 1).trans (le_ex_pr_canForce high_ordinary f true p)⟩

end CoinFlipping
