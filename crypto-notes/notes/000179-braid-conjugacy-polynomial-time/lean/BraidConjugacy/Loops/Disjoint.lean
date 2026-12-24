import BraidConjugacy.Loops.Tree

/-!
# Disjoint loops are few

Each loop parts from the next one at some vertex. The sides by which it enters and leaves that vertex determine the
loop, and they form chords of a polygon that do not cross. This takes the place of the Euler characteristic in counting
disjoint loops.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- The chord from `a` to `b` is a lift of `x`, in one direction or the other. -/
def IsLift (x a b : F) : Prop := a * x = b ∨ b * x = a

variable {a b c d a' b' c' r s x : F} {n : ℕ}

theorem IsLift.symm (h : IsLift x a b) : IsLift x b a := Or.symm h

theorem isLift_mul_left (g : F) : IsLift x (g * a) (g * b) ↔ IsLift x a b := by simp [IsLift, mul_assoc]

/-- If two loops are apart, then no lift of one crosses a lift of the other. -/
theorem Apart.not_cross_lifts (h : Apart r s) (hr : IsLift r a b) (hs : IsLift s c d) : ¬Cross a b c d := by
  have key (a c : F) : ¬Cross a (a * r) c (c * s) := fun cross =>
    h (a⁻¹ * c) (by simpa [crossings, mul_assoc] using cross.mul a⁻¹)
  have swap {a b c d : F} (h : Cross a b c d) : Cross b a c d := by
    rcases h with ⟨h | h | h, h' | h' | h'⟩ | ⟨h | h | h, h' | h' | h'⟩ <;>
      (clear key hr hs; simp only [Cross, cyc_def]; grind)
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  exacts [key _ _, fun h => key _ _ (Or.symm h), fun h => key _ _ (swap h), fun h => key _ _ (Or.symm (swap h))]

/-- Two chords through the vertex `1` that begin in one direction, and do not cross, end in the opposite order. -/
theorem cross_of_dir (start : dir a = dir a') (lt : a < a') (order : Cyc (dir a) (dir b) (dir b')) :
    Cross a b a' b' := by
  have left {x y : F} (h : dir x < dir y) := lt_of_dir_lt h
  rcases order with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨.inl ⟨lt, left (start ▸ h)⟩, .inl ⟨left h, left h'⟩⟩
  · exact .inl ⟨.inr (.inr ⟨left (h.trans h'), lt⟩), .inr (.inl ⟨left h, left h'⟩)⟩
  · exact .inl ⟨.inl ⟨lt, left (start ▸ h')⟩, .inr (.inr ⟨left h, left h'⟩)⟩

/-- Chords of a polygon that do not cross are few. Each chord is the longest one from its lower end or the longest one
from its upper end, since otherwise those two would cross. -/
theorem card_le_of_not_cross {S : Finset (ℕ × ℕ)} {N : ℕ} (lt : ∀ p ∈ S, p.1 < N ∧ p.2 < N)
    (proper : ∀ p ∈ S, p.1 = p.2 → p.1 = 0) (apart : ∀ p ∈ S, ∀ q ∈ S, ¬Cross p.1 p.2 q.1 q.2) : S.card ≤ 4 * N := by
  classical
  let longest (p : ℕ × ℕ) : Prop := ∀ q ∈ S, min q.1 q.2 = min p.1 p.2 → max q.1 q.2 ≤ max p.1 p.2
  have count : (Finset.range N ×ˢ (Finset.univ : Finset (Bool × Bool))).card = 4 * N := by simp [mul_comm]
  refine (Finset.card_le_card_of_injOn (fun p => (if longest p then min p.1 p.2 else max p.1 p.2,
    decide (longest p), decide (p.1 ≤ p.2))) (fun p hp => ?_) fun p hp q hq same => ?_).trans count.le
  · have := lt p hp
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_univ _⟩
    dsimp only
    split_ifs <;> omega
  simp only [Prod.mk.injEq, decide_eq_decide] at same
  obtain ⟨ends, both, direction⟩ := same
  by_cases long : longest p
  · rw [ite_eq_left long, ite_eq_left (both.1 long)] at ends
    have := long q hq ends.symm
    have := both.1 long p hp ends
    exact Prod.ext (by omega) (by omega)
  have long' := mt both.2 long
  rw [ite_eq_right long, ite_eq_right long'] at ends
  have nested {p q : ℕ × ℕ} (hp : p ∈ S) (hq : q ∈ S) (long : ¬longest q) (ends : max p.1 p.2 = max q.1 q.2) :
      min q.1 q.2 ≤ min p.1 p.2 := not_lt.1 fun lt => long fun r hr start => not_lt.1 fun longer =>
    apart p hp r hr (by have := proper q hq; simp only [Cross, cyc_def]; omega)
  have := nested hp hq long' ends
  have := nested hq hp long ends.symm
  exact Prod.ext (by omega) (by omega)

/-- **A family of disjoint simple loops has linearly many members.** -/
theorem card_le_of_apart {X : Finset F} (mem : ∀ x ∈ X, x ∈ Fr 0 n) (apart : ∀ x ∈ X, ∀ y ∈ X, Apart x y) :
    X.card ≤ 8 * n + 5 := by
  rcases X.eq_empty_or_nonempty with rfl | nonempty
  · simp
  -- Each loop but the last parts from the next one at some vertex.
  have fork : ∀ x ∈ X.erase (X.max' nonempty), ∃ y m, y ∈ X ∧ x < y ∧ (∀ z ∈ X, x < z → y ≤ z) ∧
      Between 1 m x ∧ Between 1 m y ∧ Between x m y := fun x hx => by
    obtain ⟨ne, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨y, hy, least⟩ := (X.filter (x < ·)).exists_min_image id
      ⟨_, Finset.mem_filter.2 ⟨X.max'_mem nonempty, (X.le_max' x hx).lt_of_ne ne⟩⟩
    obtain ⟨m, hm⟩ := exists_median 1 x y
    rw [Finset.mem_filter] at hy
    exact ⟨y, m, hy.1, hy.2, fun z hz h => least z (Finset.mem_filter.2 ⟨hz, h⟩), hm⟩
  choose! next m next_mem lt_next next_le toThis toNext parts using fork
  -- The sides by which the loop enters and leaves that vertex are a chord of a polygon, which determines the loop.
  let chord (x : F) : ℕ × ℕ := (dir (m x)⁻¹, dir ((m x)⁻¹ * x))
  have trivial (x : F) (hx : x ∈ X.erase (X.max' nonempty)) (e : dir (m x)⁻¹ = dir ((m x)⁻¹ * x)) :
      x = 1 ∧ m x = 1 := by
    have same := toThis x hx (by rwa [mul_one])
    rw [← same, inv_mul_cancel, dir_one, dir_eq_zero, inv_eq_one] at e
    exact ⟨e, same ▸ e⟩
  suffices Set.InjOn chord (X.erase (X.max' nonempty) : Finset F) by
    have := card_le_of_not_cross (S := (X.erase (X.max' nonempty)).image chord) (N := 2 * n + 1)
      (Finset.forall_mem_image.2 fun x hx => ?_) (Finset.forall_mem_image.2 fun x hx e => ?_)
      (Finset.forall_mem_image.2 fun x hx => Finset.forall_mem_image.2 fun y hy cross => ?_)
    · rw [Finset.card_image_of_injOn ‹_›, Finset.card_erase_of_mem (X.max'_mem nonempty)] at this
      omega
    · have side {y : F} (hy : y ∈ Fr 0 n) : dir y < 2 * n + 1 := by have := dir_of_mem_Fr hy; omega
      have hx' := mem x (Finset.mem_of_mem_erase hx)
      have hm := inv_mem ((toThis x hx).mem_Fr hx')
      exact ⟨side hm, side (mul_mem hm hx')⟩
    · simp [chord, (trivial x hx e).2]
    · exact (apart x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)).not_cross_lifts (.inl rfl) (.inl rfl)
        (Or.imp (.imp cyc_of_cyc_dir cyc_of_cyc_dir) (.imp cyc_of_cyc_dir cyc_of_cyc_dir) cross)
  have order (x : F) (hx : x ∈ X.erase (X.max' nonempty)) (hm : m x ≠ 1) :
      Cyc (dir (m x)⁻¹) (dir ((m x)⁻¹ * x)) (dir ((m x)⁻¹ * next x)) := by
    have pos : 1 < x := (one_le_loop x).lt_of_ne fun e => hm ((toThis x hx (by rw [e])).symm.trans e.symm)
    have := cyc_dir_of_median (toThis x hx) (toNext x hx) (parts x hx) (.inl ⟨pos, lt_next x hx⟩)
    rwa [mul_one] at this
  intro x hx y hy same
  -- Two forks with the same chord are at the same vertex, or else their threads cross.
  have vertex {x y : F} (hx : x ∈ X.erase (X.max' nonempty)) (hy : y ∈ X.erase (X.max' nonempty))
      (ha : dir (m x)⁻¹ = dir (m y)⁻¹) (hb : dir ((m x)⁻¹ * x) = dir ((m y)⁻¹ * y)) : ¬(m x)⁻¹ < (m y)⁻¹ := fun lt =>
    (apart x (Finset.mem_of_mem_erase hx) _ (next_mem y hy)).not_cross_lifts (.inl rfl) (.inl rfl) <|
      cross_of_dir ha lt <| by
        rw [ha, hb]
        exact order y hy fun e => (one_le_loop _).not_gt (by simpa [e] using lt)
  simp only [chord, Prod.mk.injEq] at same
  have eq : m x = m y := inv_injective <|
    le_antisymm (not_lt.1 (vertex hy hx same.1.symm same.2.symm)) (not_lt.1 (vertex hx hy same.1 same.2))
  -- At one vertex, the loop that comes next would have to leave by the same side.
  have follow {x y : F} (hx : x ∈ X.erase (X.max' nonempty)) (hy : y ∈ X.erase (X.max' nonempty))
      (hb : dir ((m x)⁻¹ * x) = dir ((m x)⁻¹ * y)) : ¬x < y := fun lt => by
    have differ : dir ((m x)⁻¹ * x) ≠ dir ((m x)⁻¹ * next x) := fun e =>
      (lt_next x hx).ne (((parts x hx).symm e.symm).trans (parts x hx e).symm)
    have before : next x < y :=
      (next_le x hx y (Finset.mem_of_mem_erase hy) lt).lt_of_ne fun e => differ (by rw [e, hb])
    have start : dir ((m x)⁻¹ * 1) ≠ dir ((m x)⁻¹ * x) := fun e => by
      obtain ⟨one, vertex⟩ := trivial x hx (by rwa [mul_one] at e)
      rw [vertex, one, inv_one, one_mul, one_mul, dir_one, eq_comm, dir_eq_zero] at hb
      exact lt.ne (one.trans hb.symm)
    have pos : 1 < x := (one_le_loop x).lt_of_ne fun e => start (by rw [← e])
    exact not_cross_of_dir hb start differ.symm
      (Cross.mul (.inl ⟨.inl ⟨pos, lt_next x hx⟩, .inl ⟨pos.trans (lt_next x hx), before⟩⟩) _)
  exact le_antisymm (not_lt.1 (follow hy hx (by simpa [eq] using same.2.symm)))
    (not_lt.1 (follow hx hy (by simpa [eq] using same.2)))

end BraidConjugacy
