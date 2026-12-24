import MappingClasses.Groups.Polygon

/-!
# The dual polygon

If all vertices of a polygon are glued to one point, we meet its sides in a cyclic order on going around that point.
With the sides in this new order we get a second polygon, around whose vertex they are met in the old order.
-/

noncomputable section

namespace MappingClasses

open Equiv Function

namespace Fan

variable (F : Fan) {i j : ℕ}

/-- The side that is met after `k` others, on going around the vertex `0`. -/
def met (k : ℕ) : ℕ := F.glued^[k] 0

/-- The time at which the side `j` is met. -/
def time (j : ℕ) : ℕ := ((List.range F.n).map F.met).idxOf j

/-- All vertices are glued to one point. -/
def OneVertex : Prop := ∀ j < F.n, ∃ k, F.met k = j

theorem met_succ (k : ℕ) : F.met (k + 1) = F.glued (F.met k) := iterate_succ_apply' ..

theorem glued_lt (hi : i < F.n) : F.glued i < F.n := by
  have := F.opp_lt i hi
  rw [glued]
  split <;> omega

theorem glued_inj (hi : i < F.n) (hj : j < F.n) (eq : F.glued i = F.glued j) : i = j := by
  rw [← F.opp_opp i hi, ← F.opp_opp j hj]
  unfold glued at eq
  exact congrArg _ (by split_ifs at eq <;> omega)

theorem met_lt : ∀ k, F.met k < F.n
  | 0 => Nat.zero_lt_of_lt F.two_lt
  | k + 1 => F.met_succ k ▸ F.glued_lt (met_lt k)

theorem exists_met_glued_iff (hi : i < F.n) : (∃ k, F.met k = F.glued i) ↔ ∃ k, F.met k = i := by
  have := F.minimalPeriod_glued_pos
  refine ⟨fun ⟨k, eq⟩ => ⟨k + minimalPeriod F.glued 0 - 1, F.glued_inj (F.met_lt _) hi ?_⟩,
    fun ⟨k, eq⟩ => ⟨k + 1, by rw [met_succ, eq]⟩⟩
  rw [← met_succ, Nat.sub_add_cancel (by omega), ← eq]
  exact iterate_add_minimalPeriod_eq

namespace OneVertex

variable {F}

theorem exists_lt_minimalPeriod (h : F.OneVertex) (hj : j < F.n) : ∃ k < minimalPeriod F.glued 0, F.met k = j :=
  let ⟨k, eq⟩ := h j hj
  ⟨_, k.mod_lt F.minimalPeriod_glued_pos, iterate_mod_minimalPeriod_eq.trans eq⟩

/-- Every side is met once. -/
theorem minimalPeriod_eq (h : F.OneVertex) : minimalPeriod F.glued 0 = F.n := by
  have once : Set.BijOn F.met (.Iio (minimalPeriod F.glued 0)) (.Iio F.n) :=
    ⟨fun k _ => F.met_lt k, iterate_injOn_Iio_minimalPeriod, fun _ => h.exists_lt_minimalPeriod⟩
  simpa using once.ncard_eq

theorem time_lt (h : F.OneVertex) (hj : j < F.n) : F.time j < F.n := by
  simpa [time] using List.idxOf_lt_length_of_mem (l := (List.range F.n).map F.met) (a := j)
    (by simpa [h.minimalPeriod_eq] using h.exists_lt_minimalPeriod hj)

theorem met_time (h : F.OneVertex) (hj : j < F.n) : F.met (F.time j) = j := by
  have lt : F.time j < ((List.range F.n).map F.met).length := by simpa using h.time_lt hj
  have : ((List.range F.n).map F.met)[F.time j] = j := List.getElem_idxOf lt
  simpa using this

theorem time_met (h : F.OneVertex) (hi : i < F.n) : F.time (F.met i) = i :=
  have inj : Set.InjOn F.met (.Iio F.n) := h.minimalPeriod_eq ▸ iterate_injOn_Iio_minimalPeriod
  inj (h.time_lt (F.met_lt i)) hi (h.met_time (F.met_lt i))

/-- The dual polygon. -/
abbrev dual (h : F.OneVertex) : Fan where
  n := F.n
  opp i := F.time (F.opp (F.met i))
  two_lt := F.two_lt
  opp_lt i _ := h.time_lt (F.opp_lt _ (F.met_lt i))
  opp_opp i hi := by rw [h.met_time (F.opp_lt _ (F.met_lt i)), F.opp_opp _ (F.met_lt i), h.time_met hi]
  opp_ne i _ eq := F.opp_ne _ (F.met_lt i) ((h.met_time (F.opp_lt _ (F.met_lt i))).symm.trans (congrArg _ eq))

theorem dual_glued (h : F.OneVertex) (hj : j < F.n) :
    h.dual.glued (F.time j) = F.time (if j + 1 = F.n then 0 else j + 1) := by
  have step : F.met (h.dual.glued (F.time j)) = F.met (F.time (F.opp j) + 1) := by
    simp only [glued, h.met_time hj]
    split
    next eq => rw [eq, ← h.minimalPeriod_eq]; exact iterate_minimalPeriod.symm
    next => rfl
  rw [← h.time_met (h.dual.glued_lt (h.time_lt hj)), step, met_succ, h.met_time (F.opp_lt j hj), glued, F.opp_opp j hj]

theorem dual_met (h : F.OneVertex) (hj : j ≤ F.n) : h.dual.met j = F.time (if j = F.n then 0 else j) := by
  induction j with
  | zero => rw [ite_self]; exact (h.time_met (F.met_lt 0)).symm
  | succ j ih => rw [met_succ, ih (by omega), ite_eq_right (by omega), h.dual_glued hj]

theorem dual_oneVertex (h : F.OneVertex) : h.dual.OneVertex := fun i hi =>
  ⟨F.met i, (h.dual_met (F.met_lt i).le).trans (by rw [ite_eq_right (F.met_lt i).ne, h.time_met hi])⟩

/-- Around the vertex of the dual polygon, the sides are met in their old order. -/
theorem dual_loop (h : F.OneVertex) :
    h.dual.T.loop ⊤ = ((List.range F.n).map fun j => h.dual.petal (F.time j)).prod⁻¹ := by
  have met {j : ℕ} (lt : j < F.n) : h.dual.glued^[j] 0 = F.time j := (h.dual_met lt.le).trans (by rw [ite_eq_right lt.ne])
  rw [h.dual.loop_top, h.dual_oneVertex.minimalPeriod_eq,
    List.map_congr_left fun j hj => congrArg h.dual.petal (met (List.mem_range.1 hj))]

end OneVertex

end Fan

end MappingClasses
