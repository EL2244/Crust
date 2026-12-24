import MappingClasses.Leaf.Steady

/-!
# Walking around the puncture

We step from each basin to the next. After a few steps we have gone once around the puncture and seen every basin. Or
else one turn holds so many basins that some return is wide across two whole basins, and then its arc is fixed. This
file has the two halves of that argument, and `Survey` joins them.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T : Triangulation} {p a r r₀ r₁ s s₀ s₁ y : Cusp} {g u : Perm Cusp} {A B : Set Cusp}

/-- Up to whole turns, every arc from `p` lies in the basin of a member of `A`. -/
def Covers (T : Triangulation) (p : Cusp) (g : Perm Cusp) (A : Set Cusp) : Prop :=
  ∀ y, y ≠ p → ∃ a ∈ A, ∃ k : ℤ, (T.loop p ^ k) y ∈ basin p g a

theorem Covers.mono (h : Covers T p g A) (sub : A ⊆ B) : Covers T p g B := fun y ne =>
  let ⟨a, mem, rest⟩ := h y ne
  ⟨a, sub mem, rest⟩

theorem Fixes.fixed_loop_iff (hg : Fixes T p g) (k : ℤ) : g ((T.loop p ^ k) y) = (T.loop p ^ k) y ↔ g y = y := by
  rw [← zpow_one g, hg.zpow_loop_comm, Equiv.apply_eq_iff_eq]

/-- If the basins cover everything, then no arc is fixed. -/
theorem Covers.moved (h : Covers T p g A) (hg : Fixes T p g) (ne : y ≠ p) : g y ≠ y :=
  let ⟨_, _, k, mem⟩ := h y ne
  mt (hg.fixed_loop_iff k).2 (hg.moved_of_mem_basin mem)

/-- `y` lies in the turn that begins at `a`. -/
def InTurn (T : Triangulation) (p a y : Cusp) : Prop := ¬ Ccw p y a ∧ Ccw p y (T.loop p a)

theorem inTurn_of_floor {k : ℤ} (h : ¬ Ccw p y ((T.loop p ^ k) a) ∧ Ccw p y ((T.loop p ^ (k + 1)) a)) :
    InTurn T p a ((T.loop p ^ (-k)) y) := by
  simp only [← ((Fixes.loop T p).zpow (-k)).ccw_iff (x := y), zpow_apply_zpow] at h
  simpa only [InTurn, neg_add_cancel, neg_add_cancel_left, zpow_zero, zpow_one, Perm.one_apply] using h

/-- A walk that is taken modulo whole turns either wraps around, and then it has seen everything, or keeps climbing. -/
theorem Fixes.covers_or_climbs (hg : Fixes T p g) (x : ℕ → Cusp) (K : ℕ) (moved : ∀ k ≤ K, g (x k) ≠ x k)
    (within : ∀ k, InTurn T p (x 0) (x k)) (step : ∀ k < K, ∃ j : ℤ, Adjacent p g (x k) ((T.loop p ^ j) (x (k + 1)))) :
    Covers T p g (x '' Set.Iic K) ∨ ∀ k < K, Above p g (x k) (x (k + 1)) := by
  refine or_iff_not_imp_left.2 fun gap => ?_
  -- `Seen z` says that the basins of the walk cover everything from `x 0` up to `z`.
  let Seen (z : Cusp) : Prop :=
    ∀ y, y ≠ p → ¬ Ccw p y (x 0) → ¬ Ccw p z y → ∃ a ∈ x '' Set.Iic K, ∃ k : ℤ, (T.loop p ^ k) y ∈ basin p g a
  have next {k : ℕ} (lt : k < K) (seen : Seen (x k)) : Seen (x (k + 1)) ∧ Above p g (x k) (x (k + 1)) := by
    obtain ⟨j, adjacent⟩ := step k lt
    have further : Seen ((T.loop p ^ j) (x (k + 1))) := fun y ne lo hi => by
      by_cases new : Ccw p (x k) y
      · obtain mem | mem := hg.mem_basin_of_adjacent adjacent (moved k lt.le) new hi
        · exact ⟨_, ⟨k, lt.le, rfl⟩, 0, by simpa using mem⟩
        · exact ⟨_, ⟨k + 1, lt, rfl⟩, -j, by simpa using hg.loop_mem_basin mem (-j)⟩
      · exact seen y ne lo new
    obtain ⟨lo, hi⟩ := within (k + 1)
    have le {i j : ℤ} := (Fixes.loop T p).not_ccw_zpow (i := i) (j := j) (T.ccw_loop hi.ne₁₂.symm)
    -- The step cannot go back by a turn. If it enters the next turn, then a whole turn has been seen.
    obtain neg | rfl | pos := lt_trichotomy j 0
    · have back := le (show j + 1 ≤ 0 by omega)
      rw [← apply_zpow, zpow_zero, Perm.one_apply] at back
      exfalso
      by_picture [hi, back, (Fixes.loop T p).ccw_iff.2 adjacent.above.ccw, mt (Fixes.loop T p).ccw_iff.1 (within k).1]
    · simpa only [zpow_zero, Perm.one_apply] using And.intro further adjacent.above
    · refine absurd (fun y ne => ?_) gap
      obtain ⟨m, floor⟩ := T.exists_floor_loop (within 0).2.ne₁₂.symm ne
      obtain ⟨lo', hi'⟩ := inTurn_of_floor floor
      have wraps := le (show 1 ≤ j by omega)
      rw [zpow_one] at wraps
      obtain ⟨a, ha, n, mem⟩ := further _ hi'.ne₁₂.symm lo'
        (by by_picture [hi', mt (Fixes.loop T p).ccw_iff.1 lo, wraps, (T.ccw_loop hi.ne₁₂.symm).ne₁₃])
      exact ⟨a, ha, _, zpow_apply_zpow .. ▸ mem⟩
  have seen (k : ℕ) (le : k ≤ K) : Seen (x k) := by
    induction k with
    | zero =>
      intro y ne lo hi
      obtain rfl : y = x 0 := by by_picture [ne, lo, hi, (within 0).2.ne₁₂]
      exact ⟨_, ⟨0, le, rfl⟩, 0, by simpa using hg.mem_basin_self (moved 0 le)⟩
    | succ k ih => exact (next le (ih (by omega))).1
  exact fun k lt => (next lt (seen k lt.le)).2

/-- A return that is wide across two whole basins is fixed. -/
theorem Fixes.fixed_of_wide (hg : Fixes T p g) (wide : Wide T p r₀ r₁ s₀ s₁ u) (r_lo : Above p g r₀ r)
    (r_hi : Above p g r r₁) (s_lo : Above p g s₀ s) (s_hi : Above p g s s₁) : g (u p) = u p :=
  hg.fixed_of_shift_mem (r := r) (s := s) fun n => by
    simpa only [zpow_apply_zpow, add_neg_cancel, zpow_zero, Perm.one_apply] using hg.shift_mem_meets
      ((wide.rises (r_hi (-n)).ne₁₂.symm (s_hi (-n)).ne₁₂.symm (hg.above_zpow r_lo _).ccw.asymm (r_hi _).asymm
        (hg.above_zpow s_lo _).ccw.asymm (s_hi _).asymm).mem wide.mem) n

end MappingClasses.Leaf
