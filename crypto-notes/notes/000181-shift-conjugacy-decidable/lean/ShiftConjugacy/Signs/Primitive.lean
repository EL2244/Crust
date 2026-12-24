import ShiftConjugacy.Signs.Definitions
import ShiftConjugacy.Signs.Decay
/-!
# An equivalence between primitive matrices has a sign

If R is a shift equivalence over ℤ between primitive matrices, then exactly one of R and -R preserves the positive cone.
The paper reads this sign off the Perron eigenvectors. Here it comes from `Decay`, with the whole graph as one piece.
-/
namespace ShiftConjugacy
open Matrix Finset Filter Components
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {R : Matrix ι κ ℤ} {l : ℕ}

theorem EventuallyNonneg.eventually (h : EventuallyNonneg A R) (hA : Nonneg A) :
    ∀ᶠ n : ℕ in atTop, Nonneg (A ^ n * R) := by
  obtain ⟨m, h⟩ := h
  refine eventually_atTop.2 ⟨m, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, Matrix.mul_assoc]
  exact (hA.pow n).mul h

theorem eventuallyNonneg_pow (hA : Nonneg A) (hl : 0 < l) : EventuallyNonneg (A ^ l) R ↔ EventuallyNonneg A R := by
  refine ⟨fun ⟨n, h⟩ => ⟨l * n, by rwa [pow_mul]⟩, fun h => ?_⟩
  obtain ⟨n, h⟩ := eventually_atTop.1 (h.eventually hA)
  exact ⟨n, pow_mul A l n ▸ h _ (Nat.le_mul_of_pos_left n hl)⟩

variable [Fintype κ] [DecidableEq κ] {B : Matrix κ κ ℤ} {S : Matrix κ ι ℤ}

theorem EventuallyNonneg.mul {R' : Matrix κ μ ℤ} (h : EventuallyNonneg A R) (AR : A * R = R * B)
    (h' : EventuallyNonneg B R') : EventuallyNonneg A (R * R') := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  refine ⟨m + n, ?_⟩
  rw [pow_add, Matrix.mul_assoc, ← Matrix.mul_assoc _ R, pow_intertwine AR]
  simpa only [Matrix.mul_assoc] using h.mul h'

theorem RealizableBySteps.eventuallyNonneg (h : RealizableBySteps A B R) : EventuallyNonneg A R :=
  h.imp fun _ h => h.nonneg.2.2

namespace Signs

theorem neg_equivalence (e : IsShiftEquivalence A B R S l) : IsShiftEquivalence A B (-R) (-S) l := by
  constructor <;> simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, e.AR, e.BS, e.RS, e.SR]

/-- All high powers of a primitive matrix are positive. -/
theorem eventually_pow_pos (h : IsPrimitive A) : ∀ᶠ n : ℕ in atTop, ∀ i j, 0 < (A ^ n) i j := by
  obtain ⟨k, hk, paths⟩ := h.exists_pos_pow
  refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact paths
  | succ n _ ih =>
    intro i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨x, -, edge⟩ := exists_middle (pow_succ A k ▸ (paths i j).ne')
    exact (pow_apply_nonneg h.nonneg _ i j).lt_of_ne' (pow_add_ne_zero h.nonneg (ih i x).ne' (by rwa [pow_one]))

theorem rename_primitive (h : IsPrimitive A) (e : κ ≃ ι) : IsPrimitive (A.submatrix e e) :=
  ⟨fun _ _ => h.nonneg _ _, h.exists_pos_pow.imp fun _ g => ⟨g.1, fun _ _ => by rw [rename_pow]; exact g.2 _ _⟩⟩

/-- The case of `TopPiece.eventually_nonneg` in which there is nothing below the piece. -/
theorem eventuallyNonneg_of_notNegative (ha : ∀ i j, 0 < (R * S) i j) (hb : ∀ i j, 0 < (S * R) i j)
    (sign : NotNegative R univ univ) : EventuallyNonneg (R * S) R := by
  have top : TopPiece R S univ univ univ univ := ⟨fun i j => (ha i j).le, fun i j => (hb i j).le, subset_rfl, by simp,
    by simp, fun i _ j _ => (ha i j).ne', fun i _ j _ => (hb i j).ne', by simp⟩
  obtain ⟨n, h⟩ := (eventually_all.2 fun w => top.eventually_nonneg sign w (by simp)).exists
  exact ⟨n, fun i w => h w i (mem_univ i)⟩

/-- After a delay of S, all entries of RS and SR are positive. -/
theorem exists_positive_products (hA : IsPrimitive A) (hB : IsPrimitive B) (e : IsEquivalence A B R) :
    ∃ S l, 0 < l ∧ IsShiftEquivalence A B R S l ∧ (∀ i j, 0 < (R * S) i j) ∧ ∀ i j, 0 < (S * R) i j := by
  obtain ⟨S, l, e⟩ := e
  obtain ⟨n, h⟩ := eventually_atTop.1 ((eventually_pow_pos hA).and (eventually_pow_pos hB))
  have e := e.delay 0 (n + 1)
  rw [pow_zero, Matrix.one_mul] at e
  refine ⟨_, _, by omega, e, ?_⟩
  rw [e.RS, e.SR]
  exact h _ (by omega)

omit [DecidableEq ι] [DecidableEq κ] in
/-- There cannot be both a row z ≥ 0 with zR < 0 and a column x ≥ 0 with Rx > 0, because of the sign of zRx. -/
theorem notNegative_transpose_or_neg [Nonempty κ] : NotNegative Rᵀ univ univ ∨ NotNegative (-R) univ univ := by
  refine or_iff_not_imp_left.2 fun row x hx _ => ?_
  obtain ⟨z, hz, negative⟩ : ∃ z : ι → ℤ, (∀ i, 0 ≤ z i) ∧ ∀ j, (z ᵥ* R) j < 0 := by
    simpa [NotNegative, mulVec_transpose] using row
  by_contra! positive
  simp only [mem_univ, neg_mulVec, Pi.neg_apply, neg_lt_zero, forall_const] at positive
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (negative ‹Nonempty κ›.some).ne
  have pos : 0 < z ⬝ᵥ (R *ᵥ x) := sum_pos' (fun i _ => mul_nonneg (hz i) (positive i).le)
    ⟨i, mem_univ i, mul_pos ((hz i).lt_of_ne' (left_ne_zero_of_mul hi)) (positive i)⟩
  rw [dotProduct_mulVec] at pos
  exact pos.not_ge (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (negative j).le (hx j))

/-- **R or -R preserves the positive cone.** -/
theorem positive_or_negative (hA : IsPrimitive A) (hB : IsPrimitive B) (e : IsEquivalence A B R) :
    EventuallyNonneg A R ∨ EventuallyNonneg A (-R) := by
  obtain empty | _ := isEmpty_or_nonempty κ
  · exact .inl ⟨0, fun _ => empty.elim⟩
  obtain ⟨S, l, hl, e, ha, hb⟩ := exists_positive_products hA hB e
  simp only [← eventuallyNonneg_pow hA.nonneg hl, ← e.RS]
  obtain sign | sign := notNegative_transpose_or_neg (R := R)
  · obtain ⟨n, h⟩ := eventuallyNonneg_of_notNegative (R := Rᵀ) (S := Sᵀ)
      (fun i j => by rw [← transpose_mul]; exact hb j i) (fun i j => by rw [← transpose_mul]; exact ha j i) sign
    rw [← transpose_mul, ← transpose_pow, ← transpose_mul, ← pow_intertwine (IsShiftEquivalence.step R S).AR] at h
    exact .inl ⟨n, h.transpose⟩
  · have negated := eventuallyNonneg_of_notNegative (R := -R) (S := -S)
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg] at negated
    exact .inr (negated ha hb sign)

/-- They cannot both do so, since A^n R would then be 0. -/
theorem not_positive_and_negative [Nonempty ι] (hA : IsPrimitive A) (e : IsEquivalence A B R)
    (pos : EventuallyNonneg A R) : ¬ EventuallyNonneg A (-R) := fun neg => by
  obtain ⟨S, l, e⟩ := e
  obtain ⟨n, h⟩ := eventually_atTop.1
    ((pos.eventually hA.nonneg).and ((neg.eventually hA.nonneg).and (eventually_pow_pos hA)))
  have zero : A ^ n * R = 0 := by
    ext i j
    exact le_antisymm (by simpa using (h n le_rfl).2.1 i j) ((h n le_rfl).1 i j)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ((h (n + l) (by omega)).2.2 i i).ne' (by rw [pow_add, ← e.RS, ← Matrix.mul_assoc, zero, Matrix.zero_mul]; rfl)

end Signs
end ShiftConjugacy
