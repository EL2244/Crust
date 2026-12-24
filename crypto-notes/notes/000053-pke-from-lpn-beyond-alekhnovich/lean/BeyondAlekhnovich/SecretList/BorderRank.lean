import Shared.Complexity.Math.F2

/-!
# Schönhage's identity and its powers (Steps 1 to 3 of Section 15.2)

We speak of spans of matrices where the paper speaks of trilinear forms. The indeterminate `ε` is `Polynomial.X`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Polynomial

section
variable {ι T α β α' β' : Type} [Fintype T] {l : T → α → F2[X]} {r : T → β → F2[X]} {h : ℕ}

/-- Some combination of the matrices `l t ⊗ r t`, which have rank one over `F₂[ε]`, is `ε ^ h M` up to higher powers of
`ε`. -/
def InBorderSpan (l : T → α → F2[X]) (r : T → β → F2[X]) (h : ℕ) (M : α → β → F2) : Prop :=
  ∃ (c : T → F2[X]) (q : α → β → F2[X]), ∀ x y,
    ∑ t, c t * (l t x * r t y) = X ^ h * q x y ∧ constantCoeff (q x y) = M x y

theorem coeff_mul_fin (p q : F2[X]) {k : ℕ} (le : k ≤ h) :
    (p * q).coeff k = ∑ i : Fin (h + 1), p.coeff i * if i.val ≤ k then q.coeff (k - i) else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun i => p.coeff i * if i ≤ k then q.coeff (k - i) else 0)]
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun i => by simp only [Finset.mem_filter, Finset.mem_range]; omega) fun _ _ => rfl

namespace InBorderSpan

theorem submatrix {M : α → β → F2} {M' : α' → β' → F2} (span : InBorderSpan l r h M) (f : α' → α) (g : β' → β)
    (eq : ∀ x y, M (f x) (g y) = M' x y) : InBorderSpan (fun t x => l t (f x)) (fun t y => r t (g y)) h M' :=
  let ⟨c, q, span⟩ := span
  ⟨c, fun x y => q (f x) (g y), fun x y => ⟨(span _ _).1, (span _ _).2.trans (eq x y)⟩⟩

theorem sum [Fintype ι] {M : ι → α → β → F2} (span : ∀ i, InBorderSpan l r h (M i)) (a : ι → F2) :
    InBorderSpan l r h fun x y => ∑ i, a i * M i x y := by
  choose c q span using span
  refine ⟨fun t => ∑ i, C (a i) * c i t, fun x y => ∑ i, C (a i) * q i x y, fun x y => ⟨?_, ?_⟩⟩
  · simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, (span i x y).1, mul_left_comm]
  · simp only [map_sum, map_mul, fun i => (span i x y).2]
    simp

/-- Kronecker products. -/
theorem prod [Fintype ι] [DecidableEq ι] {M : ι → α → β → F2} (span : ∀ i, InBorderSpan l r h (M i)) :
    InBorderSpan (fun (t : ι → T) (x : ι → α) => ∏ i, l (t i) (x i)) (fun t (y : ι → β) => ∏ i, r (t i) (y i))
      (h * Fintype.card ι) fun x y => ∏ i, M i (x i) (y i) := by
  choose c q span using span
  refine ⟨fun t => ∏ i, c i (t i), fun x y => ∏ i, q i (x i) (y i), fun x y => ⟨?_, ?_⟩⟩
  · calc _ = ∏ i, ∑ t, c i t * (l t (x i) * r t (y i)) := by simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
      _ = _ := by
        simp only [fun i => (span i (x i) (y i)).1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]
  · simp only [map_prod, fun i => (span i (x i) (y i)).2]

/-- Bini's step from border rank to rank: the coefficients of `ε ^ i` in `l t` and of `ε ^ j` in `r t` give matrices of
rank one over `F₂` that span `M`. -/
theorem exact_span {M : α → β → F2} (span : InBorderSpan l r h M) :
    ∃ c : T × Fin (h + 1) × Fin (h + 1) → F2, ∀ x y, M x y = ∑ t, c t * ((l t.1 x).coeff t.2.1 * (r t.1 y).coeff t.2.2) := by
  obtain ⟨c, q, span⟩ := span
  refine ⟨fun t => if t.2.2.val ≤ h - t.2.1 then (c t.1).coeff (h - t.2.1 - t.2.2) else 0, fun x y => ?_⟩
  have leading : M x y = (X ^ h * q x y).coeff h := by simp [coeff_X_pow_mul', ← (span x y).2]
  simp only [leading, ← (span x y).1, finsetSum_coeff, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm, mul_assoc, coeff_mul_fin _ _ le_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left (Nat.le_of_lt_succ i.isLt), coeff_mul_fin _ _ (Nat.sub_le h i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, mul_comm]

end InBorderSpan
end

/-! ## The identity

The indices up to `b` are `Option A`, with `none` as the last. The variables `xᵢ` and `uᵢⱼ` number the rows, and the
variables `yⱼ` and `vᵢⱼ` the columns. -/

namespace Schonhage
variable {A : Type} [DecidableEq A]

/-- The coefficient of a variable in `xᵢ + ε uᵢⱼ` is a function of `i` times a function of `j`. This is the first. -/
def along : Option A ⊕ A × A → Option A → F2[X]
  | .inl i', i => if i = i' then 1 else 0
  | .inr p, i => (if i = some p.1 then X else 0) - if i = none then X else 0

/-- This is the second. -/
def across : Option A ⊕ A × A → Option A → F2[X]
  | .inl _, _ => 1
  | .inr p, j => if j = some p.2 then 1 else 0

/-- The first factors of the `b² + 1` products in (15.5): `xᵢ + ε uᵢⱼ`, and the sum of the `xᵢ`. -/
def left : Option (Option A × Option A) → Option A ⊕ A × A → F2[X]
  | some t, x => along x t.1 * across x t.2
  | none, x => if x.isLeft then 1 else 0

/-- The second factors are their mirror images. -/
def right (t : Option (Option A × Option A)) (y : Option A ⊕ A × A) : F2[X] := left (t.map Prod.swap) (y.map id Prod.swap)

/-- The row or column of the `b`-th power that has the index `i` in the place `g`, and the pairs `k` in the other
places. -/
def word (x : Option A × Option A × (A → A × A)) (p : Option A) : Option A ⊕ A × A :=
  (Equiv.swap x.2.1 none p).elim (.inl x.1) fun a => .inr (x.2.2 a)

theorem word_eq_inl {i i' g p : Option A} {k : A → A × A} : word (i', g, k) p = .inl i ↔ p = g ∧ i' = i := by
  obtain ⟨o, rfl⟩ := (Equiv.swap g none).surjective p
  have : Equiv.swap g none o = g ↔ o = none := by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  rw [this, word, Equiv.swap_apply_self]
  cases o <;> simp

/-- The copy of `Φ ⊗ Ψ ⊗ ⋯ ⊗ Ψ` that has `Φ` in the place `g` involves only the words with that `g`. -/
theorem words_match (i j g : Option A) (x y : Option A × Option A × (A → A × A)) :
    (∀ p, if p = g then word x p = .inl i ∧ word y p = .inl j else word x p = word y p ∧ (word x p).isRight) ↔
      g = x.2.1 ∧ x.1 = i ∧ y.1 = j ∧ x.2 = y.2 := by
  obtain ⟨i', g₁, k⟩ := x
  obtain ⟨j', g₂, k'⟩ := y
  constructor
  · intro h
    have here := h g
    rw [ite_eq_left rfl, word_eq_inl, word_eq_inl] at here
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := here
    refine ⟨rfl, rfl, rfl, congrArg (Prod.mk g) (funext fun a => ?_)⟩
    have there := h (Equiv.swap g none (some a))
    rw [ite_eq_right (by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; simp)] at there
    simpa [word] using there.1
  · simp only [Prod.mk.injEq]
    rintro ⟨rfl, rfl, rfl, rfl, rfl⟩ p
    split_ifs with same
    · exact ⟨word_eq_inl.2 ⟨same, rfl⟩, word_eq_inl.2 ⟨same, rfl⟩⟩
    · rcases e : Equiv.swap g none p with _ | a
      · exact (same (by rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e)).elim
      · simp [word, e]

variable [Fintype A]

/-- The summand `Φ`, an outer product. -/
theorem outer (i j : Option A) : InBorderSpan left right 2 fun x y => if x = .inl i ∧ y = .inl j then 1 else 0 := by
  refine ⟨fun t => if t = some (i, j) then X ^ 2 else 0, fun x y => left (some (i, j)) x * right (some (i, j)) y,
    fun x y => ⟨by simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true], ?_⟩⟩
  have first (i j : Option A) (x) : constantCoeff (left (some (i, j)) x) = if x = .inl i then 1 else 0 := by
    rcases x with i' | p
    · by_cases h : i = i' <;> simp [left, along, across, h, eq_comm (a := i')]
    · have : constantCoeff (along (.inr p) i) = 0 := by simp only [along]; split_ifs <;> simp
      simp only [left, map_mul, this, zero_mul, reduceCtorEq, ite_false]
  simp only [right, Option.map_some, Prod.swap_prod_mk, map_mul, first]
  by_cases h : x = .inl i <;> cases y <;> simp [h]

/-- The summand `Ψ`, an inner product. -/
theorem inner : InBorderSpan (left (A := A)) right 2 fun x y => if x = y ∧ x.isRight then 1 else 0 := by
  refine ⟨fun t => if t = none then -1 else 1, fun x y => if x = y ∧ x.isRight then 1 else 0,
    fun x y => ⟨?_, by beta_reduce; split_ifs <;> simp⟩⟩
  have split : ∑ t : Option A × Option A, left (some t) x * right (some t) y =
      (∑ i, along x i * across (y.map id Prod.swap) i) * ∑ j, along (y.map id Prod.swap) j * across x j := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [left, right, Option.map_some, Prod.swap_prod_mk]; ring
  have plain (i j : Option A) : ∑ k, along (.inl i) k * across (.inl j) k = 1 := by
    simp only [along, across, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have cancel (p : A × A) (j : Option A) : ∑ k, along (.inr p) k * across (.inl j) k = 0 := by
    simp only [along, across, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have meet (p q : A × A) : ∑ k, along (.inr p) k * across (.inr q) k = if q.2 = p.1 then X else 0 := by
    simp only [across, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [along]
  rw [Fintype.sum_option]
  simp only [ite_true, reduceCtorEq, ite_false, one_mul, split]
  rcases x with i | ⟨p, q⟩ <;> rcases y with j | ⟨p', q'⟩ <;> simp only [Sum.map_inl, Sum.map_inr, plain, cancel, meet]
  · simp [left, right]
  · simp [left, right]
  · simp [left, right]
  · by_cases h : p = p' <;> by_cases h' : q = q' <;> simp [left, right, h, h', eq_comm (a := p'), sq]

/-- The `b`-th power contains `Z ⊗ I` for every `b × b` matrix `Z` with a single one, where `I` has side
`b (b - 1) ^ (2 (b - 1))`. -/
theorem power : ∃ l r : (Option A → Option (Option A × Option A)) → Option A × Option A × (A → A × A) → F2[X],
    ∀ i j, InBorderSpan l r (2 * Fintype.card (Option A)) fun x y => if x.1 = i ∧ y.1 = j ∧ x.2 = y.2 then 1 else 0 := by
  refine ⟨fun t x => ∏ p, left (t p) (word x p), fun t y => ∏ p, right (t p) (word y p), fun i j => ?_⟩
  have factor (g p : Option A) : InBorderSpan (left (A := A)) right 2 fun x y =>
      if (if p = g then x = .inl i ∧ y = .inl j else x = y ∧ x.isRight) then 1 else 0 := by
    by_cases h : p = g
    · simpa only [ite_eq_left h] using outer i j
    · simpa only [ite_eq_right h] using inner (A := A)
  refine (InBorderSpan.sum (fun g => InBorderSpan.prod (factor g)) fun _ => 1).submatrix word word fun x y => ?_
  simp only [one_mul, Finset.prod_boole, Finset.mem_univ, forall_true_left, words_match]
  rw [Finset.sum_eq_single x.2.1 (fun g _ h => ite_eq_right fun e => h e.1) (by simp)]
  simp only [true_and]

end Schonhage

end BeyondAlekhnovich
