import EKEX.DirectProduct.Runs
import Shared.Probability.Basic

/-! # Making room for uniform bits

Eve's guesses will be compared with independent uniform *target* bits. If Alice played these, more runs of a half-batch might
prescribe a body than her polynomials can carry. So, as long as one bit is too frequent, we give the opposite bit to a uniform
hidden run that has it. The result is the *actual* bits. Throughout, `S` is the set of hidden runs and `F` that of the runs with
fixed views. -/

noncomputable section
namespace EKEX.Layout
open Finset Function
variable {W : ℕ} (L : Layout W) (S F : Finset (Fin W)) (g : Bool)

/-- How many runs of the half-batch `g` prescribe a body in the rounds in which Alice relays for the bit `x`. -/
def load (t : Fin W → Bool) (x : Bool) : ℕ := #{j | L.half j = g ∧ (j ∈ F ∨ t j = x)}

/-- Those of them whose bit we may change. -/
def movable (t : Fin W → Bool) (x : Bool) : Finset (Fin W) := {j | j ∈ S ∧ j ∉ F ∧ L.half j = g ∧ t j = x}

/-- The movable runs whose bit is too frequent. -/
def crowded (t : Fin W → Bool) : Finset (Fin W) := {j | j ∈ S ∧ j ∉ F ∧ L.half j = g ∧ L.degree < L.load F g t (t j)}

def relieve (t : Fin W → Bool) : Law (Fin W → Bool) :=
  if h : (L.crowded S F g t).Nonempty then (unifOn _ h).map fun j => update t j (!t j) else .pure t

def relieveTimes : ℕ → (Fin W → Bool) → Law (Fin W → Bool)
  | 0, t => .pure t
  | n + 1, t => (L.relieve S F g t).bind (relieveTimes n)

def clip : (Fin W → Bool) → Law (Fin W → Bool) := L.relieveTimes S F g W

/-- The actual bits, for the target bits `t`. -/
def actual (t : Fin W → Bool) : Law (Fin W → Bool) :=
  (L.clip S F true t).bind fun a => (L.clip S F false t).map fun b j => if L.half j then a j else b j

variable {L S F g} {t : Fin W → Bool} {x b : Bool} {j : Fin W}

theorem mem_movable : j ∈ L.movable S F g t x ↔ j ∈ S ∧ j ∉ F ∧ L.half j = g ∧ t j = x := by simp [movable]

theorem card_half_le (L : Layout W) (g : Bool) : #{j | L.half j = g} ≤ L.size := by
  by_cases h : ∃ i, L.half i = g
  · obtain ⟨i, rfl⟩ := h
    exact (L.card_half i).le
  · simp [not_exists.mp h]

theorem load_add_load_le (L : Layout W) (F g t x) : L.load F g t x + L.load F g t (!x) ≤ L.size + #F := by
  rw [load, load, ← card_union_add_card_inter]
  refine add_le_add ((card_le_card fun j => ?_).trans (L.card_half_le g)) (card_le_card fun j => ?_) <;>
    simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and] <;> grind

theorem load_update (h : j ∈ L.movable S F g t x) : L.load F g (update t j (!x)) x + 1 = L.load F g t x := by
  rw [mem_movable] at h
  rw [load, load, ← card_insert_of_notMem (a := j) (by simp [h])]
  congr 1
  ext i
  by_cases e : i = j <;> simp [e, h]

theorem movable_update : L.movable S F g (update t j (!x)) x = (L.movable S F g t x).erase j := by
  ext i
  by_cases e : i = j <;> simp [e, mem_movable]

theorem load_insert : L.load (insert j F) g t x = L.load F g (update t j x) x :=
  congrArg card (filter_congr fun i _ => by by_cases e : i = j <;> simp [e])

theorem movable_insert : L.movable S (insert j F) g t x = (L.movable S F g t x).erase j := by
  ext i
  by_cases e : i = j <;> simp [e, mem_movable]

/-! ## The recursion for `clip` -/

theorem relieveTimes_of_empty (h : L.crowded S F g t = ∅) (n : ℕ) : L.relieveTimes S F g n t = .pure t := by
  induction n with
  | zero => rfl
  | succ n ih => simp [relieveTimes, relieve, h, ih]

theorem relieveTimes_of_le (h : ∀ x, L.load F g t x ≤ L.degree) (n : ℕ) : L.relieveTimes S F g n t = .pure t :=
  relieveTimes_of_empty (filter_eq_empty_iff.mpr fun _ _ k => (h _).not_gt k.2.2.2) n

section
variable (spare : L.size + #F ≤ 2 * L.degree)
include spare

theorem load_le_of_eq (full : L.load F g t x = L.degree) (y : Bool) : L.load F g t y ≤ L.degree := by
  have := L.load_add_load_le F g t x
  rcases Bool.eq_or_eq_not y x with rfl | rfl <;> omega

theorem clip_of_eq (full : L.load F g t x = L.degree) : L.clip S F g t = .pure t :=
  relieveTimes_of_le (load_le_of_eq spare full) _

theorem crowded_eq (overfull : L.degree < L.load F g t x) : L.crowded S F g t = L.movable S F g t x := by
  have := L.load_add_load_le F g t x
  have other : ¬L.degree < L.load F g t (!x) := by omega
  exact filter_congr fun j _ => by rcases Bool.eq_or_eq_not (t j) x with h | h <;> simp [h, overfull, other]

theorem relieveTimes_succ (overfull : L.degree < L.load F g t x) (some : (L.movable S F g t x).Nonempty) (n : ℕ) :
    L.relieveTimes S F g (n + 1) t = (unifOn _ some).bind fun j => L.relieveTimes S F g n (update t j (!x)) := by
  simp only [relieveTimes, relieve, crowded_eq spare overfull, some, dite_true, Law.map_bind]
  exact Law.bind_congr_support _ fun j hj => by rw [support_unifOn, mem_movable] at hj; rw [hj.2.2.2]

/-- When the excess is used up, the load is within the degree bound and nothing more happens. -/
theorem relieveTimes_enough (n : ℕ) (full : L.degree ≤ L.load F g t x) (enough : L.load F g t x ≤ L.degree + n)
    (quota : L.load F g t x ≤ L.degree + #(L.movable S F g t x)) :
    L.relieveTimes S F g (n + 1) t = L.relieveTimes S F g n t ∧
      ∀ a ∈ (L.relieveTimes S F g n t).support, ∀ y, L.load F g a y ≤ L.degree := by
  induction n generalizing t with
  | zero =>
    have le := load_le_of_eq spare (le_antisymm enough full)
    simp [relieveTimes_of_le le, le]
  | succ n ih =>
    rcases full.eq_or_lt with eq | overfull
    · have le := load_le_of_eq spare eq.symm
      simp [relieveTimes_of_le le, le]
    have some : (L.movable S F g t x).Nonempty := card_pos.mp (by omega)
    have next (j) (hj : j ∈ (unifOn _ some).support) :
        L.relieveTimes S F g (n + 1) (update t j (!x)) = L.relieveTimes S F g n (update t j (!x)) ∧
          ∀ a ∈ (L.relieveTimes S F g n (update t j (!x))).support, ∀ y, L.load F g a y ≤ L.degree := by
      rw [support_unifOn] at hj
      have := load_update hj
      exact ih (t := update t j (!x)) (by omega) (by omega) (by rw [movable_update, card_erase_of_mem hj]; omega)
    rw [relieveTimes_succ spare overfull some, relieveTimes_succ spare overfull some]
    exact ⟨Law.bind_congr_support _ fun j hj => (next j hj).1, fun a ha =>
      let ⟨j, hj, ha⟩ := Law.mem_support_bind.mp ha; (next j hj).2 a ha⟩

omit spare in
theorem load_le_runs : L.load F g t x ≤ L.degree + W := ((card_le_univ _).trans_eq (Fintype.card_fin W)).trans (Nat.le_add_left _ _)

theorem card_mul_ex_clip (overfull : L.degree < L.load F g t x) (quota : L.load F g t x ≤ L.degree + #(L.movable S F g t x))
    (Φ : (Fin W → Bool) → ℝ) : #(L.movable S F g t x) * (L.clip S F g t).ex Φ =
      ∑ j ∈ L.movable S F g t x, (L.clip S F g (update t j (!x))).ex Φ := by
  have pos : 0 < #(L.movable S F g t x) := by omega
  conv_lhs => rw [clip, ← (relieveTimes_enough spare W overfull.le load_le_runs quota).1,
    relieveTimes_succ spare overfull (card_pos.mp pos), Law.ex_bind, ex_unifOn]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne')

theorem load_actual_le (quota : ∀ x, L.load F g t x ≤ L.degree + #(L.movable S F g t x)) {a : Fin W → Bool}
    (ha : a ∈ (L.actual S F t).support) (y : Bool) : L.load F g a y ≤ L.degree := by
  have clipped : ∀ a ∈ (L.clip S F g t).support, ∀ y, L.load F g a y ≤ L.degree := by
    by_cases le : ∀ x, L.load F g t x ≤ L.degree
    · simp [clip, relieveTimes_of_le le, le]
    · obtain ⟨x, overfull⟩ := not_forall.mp le
      exact (relieveTimes_enough spare W (not_le.mp overfull).le load_le_runs (quota x)).2
  obtain ⟨u, hu, ha⟩ := Law.mem_support_bind.mp ha
  obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.mp ha
  cases g
  · exact (congrArg card (filter_congr fun j _ => by simp +contextual)).trans_le (clipped v hv y)
  · exact (congrArg card (filter_congr fun j _ => by simp +contextual)).trans_le (clipped u hu y)

end

theorem actual_of_le (h : ∀ g x, L.load F g t x ≤ L.degree) : L.actual S F t = .pure t := by
  simp [actual, clip, relieveTimes_of_le (h _)]

/-! ## What does not matter -/

/-- The bit of a run in the other half-batch, or of one with a fixed view, is only carried along. -/
theorem clip_update (idle : L.half j ≠ g ∨ j ∈ F) : L.clip S F g (update t j b) = (L.clip S F g t).map (update · j b) := by
  have step (t : Fin W → Bool) : L.relieve S F g (update t j b) = (L.relieve S F g t).map (update · j b) := by
    have loads (x) : L.load F g (update t j b) x = L.load F g t x :=
      congrArg card (filter_congr fun i _ => by rw [update_apply]; grind)
    have same : L.crowded S F g (update t j b) = L.crowded S F g t :=
      filter_congr fun i _ => by rw [loads, update_apply]; grind
    simp only [relieve, same]
    split_ifs
    · rw [Law.map_map]
      refine Law.map_congr_support _ fun i hi => ?_
      have ne : i ≠ j := by rw [support_unifOn, crowded, mem_filter] at hi; grind
      rw [update_of_ne ne, update_comm ne]
    · rfl
  suffices ∀ n t, L.relieveTimes S F g n (update t j b) = (L.relieveTimes S F g n t).map (update · j b) from this W t
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => simp only [relieveTimes, step, Law.map_bind, Law.bind_map, ih, implies_true]

theorem clip_insert (other : L.half j ≠ g) : L.clip S (insert j F) g = L.clip S F g := by
  have loads (t x) : L.load (insert j F) g t x = L.load F g t x := congrArg card (filter_congr fun i _ => by grind)
  have same (t) : L.crowded S (insert j F) g t = L.crowded S F g t := filter_congr fun i _ => by rw [loads]; grind
  suffices ∀ n, L.relieveTimes S (insert j F) g n = L.relieveTimes S F g n from this W
  intro n
  induction n with
  | zero => rfl
  | succ n ih => funext t; simp only [relieveTimes, relieve, same, ih]

theorem actual_update (fixed : j ∈ F) : L.actual S F (update t j b) = (L.actual S F t).map (update · j b) := by
  simp only [actual, clip_update (.inr fixed), Law.map_bind, Law.bind_map, Law.map_map]
  exact Law.bind_congr _ fun u => Law.map_congr _ fun v => funext fun i => by by_cases e : i = j <;> simp [e]

end EKEX.Layout
