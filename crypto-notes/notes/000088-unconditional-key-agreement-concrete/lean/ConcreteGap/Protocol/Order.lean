import ConcreteGap.Protocol.Conversation
import ConcreteGap.Extraction.Defs
import Shared.Complexity.Math.F2

/-!
# Bob's order

Bob's order in a bucket is an affine bijection. He builds it from one involution for each coordinate `k`. That involution
fixes the earlier unit vectors, and exchanges the `k`-th with a vector outside their span. The number of such vectors is
in general not a power of two, so he draws several times, and fails with a tiny probability.
-/

namespace ConcreteGap
open Complexity Finset

variable {a : ℕ}

/-- Over `F₂`, a map is affine if it respects sums of three. -/
def IsAffineMap {V W : Type} [Add V] [Add W] (f : V → W) : Prop := ∀ x y z, f (x + y + z) = f x + f y + f z

/-- The linear form `x k` if `n k = 1`, and otherwise `x k + x i`, where `i` is the first coordinate after `k` with `n i = 1`. -/
def pivot (k : Fin a) (n : Point a) : Point a := fun i =>
  if i = k ∨ (k < i ∧ n i = 1 ∧ ∀ l, k ≤ l → l < i → n l = 0) then 1 else 0

/-- `n` is not a sum of unit vectors before the `k`-th. -/
def Outside (k : Fin a) (n : Point a) : Prop := ∃ i, k ≤ i ∧ n i = 1

theorem pivot_dotProduct {k : Fin a} {n : Point a} (h : Outside k n) : pivot k n ⬝ᵥ n = 1 := by
  obtain ⟨i, hi, least⟩ := exists_min_image {i | k ≤ i ∧ n i = 1} id (by simpa [Finset.Nonempty, Outside] using h)
  simp only [mem_filter, mem_univ, true_and, id] at hi least
  have before (l) (hk : k ≤ l) (hl : l < i) : n l = 0 := F2.ne_one_iff.1 fun one => not_le.2 hl (least l ⟨hk, one⟩)
  rw [dotProduct, sum_eq_single_of_mem i (mem_univ i) fun l _ hl => ?_]
  · rw [pivot, ite_eq_left (hi.1.eq_or_lt.imp Eq.symm fun lt => ⟨lt, hi.2, before⟩), hi.2, mul_one]
  · by_cases one : n l = 1
    · rw [pivot, ite_eq_right, zero_mul]
      rintro (rfl | ⟨lt, -, first⟩)
      · exact hl (le_antisymm hi.1 (least l ⟨le_rfl, one⟩))
      · exact absurd (hi.2.symm.trans (first i hi.1 (lt_of_le_of_ne (least l ⟨lt.le, one⟩) hl.symm))) (by decide)
    · rw [F2.ne_one_iff.1 one, mul_zero]

/-- The involution that exchanges the `k`-th unit vector with `n`. -/
def exchange (k : Fin a) (n : Point a) : Point a →ₗ[F2] Point a :=
  LinearMap.transvection (dotProductBilin F2 F2 (pivot k n)) (n + Pi.single k 1)

theorem exchange_apply (k : Fin a) (n x : Point a) : exchange k n x = x + (pivot k n ⬝ᵥ x) • (n + Pi.single k 1) := rfl

theorem exchange_involutive {k : Fin a} {n : Point a} (h : Outside k n) : Function.Involutive (exchange k n) := fun x => by
  have along : pivot k n ⬝ᵥ (n + Pi.single k 1) = 0 := by
    rw [dotProduct_add, pivot_dotProduct h, dotProduct_single, pivot, ite_eq_left (.inl rfl)]; rfl
  rw [exchange_apply, exchange_apply, dotProduct_add, dotProduct_smul, along, smul_zero, add_zero, add_assoc,
    ZModModule.add_self, add_zero]

/-- The data of an affine bijection: a shift, and a vector for each involution. -/
abbrev OrderData (a : ℕ) : Type := Point a × ∀ k : Fin a, {n // Outside k n}

/-- The product of the involutions for a list of coordinates. The last in the list is applied first. -/
def exchanges (n : ∀ k : Fin a, {n // Outside k n}) : List (Fin a) → Point a ≃ₗ[F2] Point a
  | [] => .refl _ _
  | k :: rest => exchanges n rest ≪≫ₗ LinearEquiv.ofInvolutive (exchange k (n k)) (exchange_involutive (n k).2)

/-- The affine bijection with the given data. -/
def OrderData.toEquiv (o : OrderData a) : Point a ≃ Point a :=
  (exchanges o.2 (List.finRange a)).toEquiv.trans (.addRight o.1)

/-- The first string that is not zero among `tries` consecutive strings of `h` coins, or else the first unit vector. -/
def firstNonzero (h : ℕ) : (tries : ℕ) → (coins : ℕ → F2) → ℕ → F2
  | 0, _ => fun i => if i = 0 then 1 else 0
  | tries + 1, coins => if ∀ i < h, coins i = 0 then firstNonzero h tries (skip h coins) else coins

theorem firstNonzero_ne_zero {h : ℕ} (pos : 0 < h) (tries : ℕ) (coins : ℕ → F2) :
    ∃ i < h, firstNonzero h tries coins i = 1 := by
  induction tries generalizing coins with
  | zero => exact ⟨0, pos, rfl⟩
  | succ tries ih =>
    rw [firstNonzero]
    split_ifs with zero
    · exact ih _
    · push Not at zero
      obtain ⟨i, hi, ne⟩ := zero
      exact ⟨i, hi, F2.eq_one_of_ne_zero ne⟩

/-- A vector outside the span of the first `k` unit vectors. It is uniform, up to an error of `2 ^ -W`. -/
def drawOutside (W : ℕ) (k : Fin a) (coins : ℕ → F2) : {n // Outside k n} :=
  ⟨fun i => if i < k then coins i else firstNonzero (a - k) (W / (a - k) + 1) (skip k coins) (i - k), by
    obtain ⟨i, hi, one⟩ := firstNonzero_ne_zero (Nat.sub_pos_of_lt k.2) (W / (a - k) + 1) (skip k coins)
    refine ⟨⟨k + i, by omega⟩, Fin.le_def.2 (Nat.le_add_right _ _), ?_⟩
    simpa [Fin.lt_def] using one⟩

/-- The coins for one order. -/
abbrev OrderCoins (a W : ℕ) : Type := Point a × (Fin a → Fin (a + W) → F2)

/-- The order that Bob draws. -/
def drawOrder {W : ℕ} (r : OrderCoins a W) : OrderData a := (r.1, fun k => drawOutside W k (pad (r.2 k)))

end ConcreteGap
