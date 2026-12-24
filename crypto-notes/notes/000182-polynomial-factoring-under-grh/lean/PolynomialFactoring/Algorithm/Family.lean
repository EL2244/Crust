import PolynomialFactoring.Definitions

/-!
# Families of sets, and their tuples

A small set over an unknown tuple of roots is really a family of small sets, one for each tuple of a class. So the
recursion is on families. Ours are subsets of the field, cut into fibers by the values of a polynomial.
-/

noncomputable section

namespace PolynomialFactoring

open Finset Polynomial Classical

variable {K : Type} {Ω : Finset K} {u v : List K} {s d W : ℕ} {x y : K}

/-- The tuples of length `s` with entries in `Ω`. -/
def words (Ω : Finset K) : ℕ → Finset (List K)
  | 0 => {[]}
  | s + 1 => (words Ω s ×ˢ Ω).image fun p => p.1 ++ [p.2]

theorem mem_words : u ∈ words Ω s ↔ u.length = s ∧ ∀ x ∈ u, x ∈ Ω := by
  induction s generalizing u with
  | zero => cases u <;> simp [words]
  | succ s ih =>
    rcases List.eq_nil_or_concat u with rfl | ⟨v, x, rfl⟩
    · simp [words]
    · simp [words, ih]
      grind

theorem sum_words_succ {M : Type} [AddCommMonoid M] (f : List K → M) :
    ∑ u ∈ words Ω (s + 1), f u = ∑ u ∈ words Ω s, ∑ x ∈ Ω, f (u ++ [x]) := by
  rw [words, sum_image fun p _ q _ h => Prod.ext_iff.2 (by simpa using h), sum_product]

theorem card_words : #(words Ω s) = #Ω ^ s := by
  induction s with
  | zero => simp [words]
  | succ s ih => rw [card_eq_sum_ones, sum_words_succ]; simp [ih, pow_succ]

/-- The tuples of length at most `W` with entries in `Ω`. -/
def wordsUpTo (Ω : Finset K) (W : ℕ) : Finset (List K) := (range (W + 1)).biUnion (words Ω)

theorem mem_wordsUpTo : u ∈ wordsUpTo Ω W ↔ u.length ≤ W ∧ ∀ x ∈ u, x ∈ Ω := by
  simp only [wordsUpTo, mem_biUnion, mem_range, mem_words]
  exact ⟨fun ⟨s, _, _, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨_, by omega, rfl, h⟩⟩

theorem card_wordsUpTo_lt (two : 2 ≤ d) (le : #Ω ≤ d) : #(wordsUpTo Ω W) < d ^ (W + 1) :=
  (card_biUnion_le.trans (sum_le_sum fun s _ => card_words.trans_le (Nat.pow_le_pow_left le s))).trans_lt
    (Nat.geomSum_lt two fun _ => mem_range.1)

/-- A set of field elements, cut into fibers on which the polynomial `base` is constant. -/
structure Family (K : Type) [Field K] where
  points : Finset K
  base : K[X]

namespace Family

variable [Field K] (F : Family K)

/-- The member of the family that contains `x`. -/
def fiber (x : K) : Finset K := F.points.filter fun y => F.base.eval y = F.base.eval x

/-- The tuples of length at most `W` whose entries lie in one fiber. -/
def tuples (W : ℕ) : Finset (List K) := F.points.biUnion fun x => wordsUpTo (F.fiber x) W

/-- Every fiber has between `2` and `d` points. -/
def HasDegree (d : ℕ) : Prop := ∀ x ∈ F.points, 2 ≤ #(F.fiber x) ∧ #(F.fiber x) ≤ d

/-- The family of those fibers that have between `2` and `d` points. -/
def smallFibers (d : ℕ) : Family K := ⟨F.points.filter fun x => 2 ≤ #(F.fiber x) ∧ #(F.fiber x) ≤ d, F.base⟩

variable {F}

theorem mem_fiber : y ∈ F.fiber x ↔ y ∈ F.points ∧ F.base.eval y = F.base.eval x := mem_filter

theorem fiber_eq (h : y ∈ F.fiber x) : F.fiber y = F.fiber x := by
  ext z
  rw [mem_fiber, mem_fiber, (mem_fiber.1 h).2]

theorem hasDegree_smallFibers : (F.smallFibers d).HasDegree d := by
  intro x hx
  have size := (mem_filter.1 hx).2
  have : (F.smallFibers d).fiber x = F.fiber x := Finset.ext fun y =>
    ⟨fun h => mem_fiber.2 ⟨(mem_filter.1 (mem_fiber.1 h).1).1, (mem_fiber.1 h).2⟩,
      fun h => mem_fiber.2 ⟨mem_filter.2 ⟨(mem_fiber.1 h).1, by rwa [fiber_eq h]⟩, (mem_fiber.1 h).2⟩⟩
  rwa [this]

theorem mem_tuples : u ∈ F.tuples W ↔ u.length ≤ W ∧ ∃ x ∈ F.points, ∀ y ∈ u, y ∈ F.fiber x := by
  simp only [tuples, mem_biUnion, mem_wordsUpTo]
  exact ⟨fun ⟨x, hx, l, h⟩ => ⟨l, x, hx, h⟩, fun ⟨l, x, hx, h⟩ => ⟨x, hx, l, h⟩⟩

theorem length_le (h : u ∈ F.tuples W) : u.length ≤ W := (mem_tuples.1 h).1

theorem mem_fiber_of_mem (h : u ∈ F.tuples W) (hx : x ∈ u) (hy : y ∈ u) : y ∈ F.fiber x := by
  obtain ⟨-, z, -, h⟩ := mem_tuples.1 h
  exact fiber_eq (h x hx) ▸ h y hy

theorem mem_tuples_of_subset (h : u ∈ F.tuples W) (sub : v ⊆ u) (le : v.length ≤ W) : v ∈ F.tuples W :=
  let ⟨_, x, hx, h⟩ := mem_tuples.1 h
  mem_tuples.2 ⟨le, x, hx, fun y hy => h y (sub hy)⟩

theorem mem_tuples_of_sublist (h : u ∈ F.tuples W) (sub : v.Sublist u) : v ∈ F.tuples W :=
  mem_tuples_of_subset h sub.subset (sub.length_le.trans (length_le h))

theorem singleton_mem_tuples (pos : 0 < W) (hx : x ∈ F.points) : [x] ∈ F.tuples W :=
  mem_tuples.2 ⟨pos, x, hx, by simp [mem_fiber, hx]⟩

/-- The number of tuples is linear in the number of points. -/
theorem card_tuples_le (h : F.HasDegree d) : #(F.tuples W) ≤ #F.points * d ^ (W + 1) :=
  card_biUnion_le.trans <| (sum_le_sum fun x hx =>
    (card_wordsUpTo_lt ((h x hx).1.trans (h x hx).2) (h x hx).2).le).trans_eq (by simp)

/-- A sum over the tuples of one length is a sum over the fibers, and so a weighted sum over the points. -/
theorem sum_tuples (pos : 0 < s) (le : s ≤ W) (unit : ∀ x ∈ F.points, (#(F.fiber x) : K) ≠ 0) (f : List K → K) :
    ∑ u ∈ (F.tuples W).filter (·.length = s), f u =
      ∑ x ∈ F.points, (#(F.fiber x) : K)⁻¹ * ∑ u ∈ words (F.fiber x) s, f u := by
  have inner (x : K) (hx : x ∈ F.points) :
      words (F.fiber x) s = ((F.tuples W).filter (·.length = s)).filter fun u => ∀ y ∈ u, y ∈ F.fiber x := by
    ext u
    simp only [mem_words, mem_filter, mem_tuples]
    exact ⟨fun h => ⟨⟨⟨by omega, x, hx, h.2⟩, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  symm
  rw [sum_congr rfl fun x hx => by rw [inner x hx, mul_sum, sum_filter], sum_comm]
  refine sum_congr rfl fun u mem => ?_
  obtain ⟨hu, rfl⟩ := mem_filter.1 mem
  obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos pos
  have owners : (F.points.filter fun x => ∀ y ∈ u, y ∈ F.fiber x) = F.fiber z := by
    ext x
    rw [mem_filter]
    exact ⟨fun h => mem_fiber.2 ⟨h.1, (mem_fiber.1 (h.2 z hz)).2.symm⟩,
      fun h => ⟨(mem_fiber.1 h).1, fun y hy => fiber_eq h ▸ mem_fiber_of_mem hu hz hy⟩⟩
  rw [← sum_filter, owners, sum_congr rfl fun x hx => by rw [fiber_eq hx], sum_const, nsmul_eq_mul,
    mul_inv_cancel_left₀ (unit z (mem_fiber.1 (mem_fiber_of_mem hu hz hz)).1)]

end Family

end PolynomialFactoring
