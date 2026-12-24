import Shared.Algebra.Counting.Independent

/-! Gaussian binomial coefficients, which count the subspaces of a given dimension. -/

open Finset Module

/-- The Gaussian binomial coefficient. For a prime power `q` it is the number of subspaces of dimension `k` in a space of
dimension `n` over the field with `q` elements (`card_submodule_finrank_eq`). -/
def gaussBinom (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussBinom q n k + q ^ (k + 1) * gaussBinom q n (k + 1)

section Numbers

variable {q n k : ℕ}

@[simp] theorem gaussBinom_zero_right : gaussBinom q n 0 = 1 := by cases n <;> rfl

theorem gaussBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → gaussBinom q n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [gaussBinom, gaussBinom_eq_zero_of_lt (by omega : n < k), gaussBinom_eq_zero_of_lt (by omega : n < k + 1)]; rfl

/-- The product formula. -/
theorem gaussBinom_mul_prod {R : Type*} [CommRing R] (q n k : ℕ) :
    (gaussBinom q n k : R) * ∏ i ∈ range k, ((q : R) ^ k - q ^ i) = ∏ i ∈ range k, ((q : R) ^ n - q ^ i) := by
  have step (n k : ℕ) : ∏ i ∈ range (k + 1), ((q : R) ^ (n + 1) - q ^ i) =
      (∏ i ∈ range k, ((q : R) ^ n - q ^ i)) * q ^ k * (q ^ (n + 1) - 1) := by
    rw [prod_range_succ', pow_zero]
    congr 1
    simp only [pow_succ, ← sub_mul, prod_mul_distrib, prod_const, card_range]
  induction n generalizing k with
  | zero => cases k <;> simp [gaussBinom, prod_range_succ']
  | succ n ih =>
    obtain _ | k := k
    · simp
    have a := ih k
    have b := ih (k + 1)
    rw [step, prod_range_succ] at b
    rw [gaussBinom, step, step]
    push_cast
    linear_combination (q : R) ^ k * (q ^ (k + 1) - 1) * a + (q : R) ^ (k + 1) * b

theorem gaussBinom_mul_independentFraction (hq : 2 ≤ q) (h : k ≤ n) :
    gaussBinom q n k * independentFraction q k k = (q : ℝ) ^ (k * (n - k)) * independentFraction q n k := by
  have h0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e (n : ℕ) : ∏ i ∈ range k, ((q : ℝ) ^ n - q ^ i) = independentFraction q n k * ((q : ℝ) ^ n) ^ k := by
    rw [independentFraction, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
  have := gaussBinom_mul_prod (R := ℝ) q n k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [e, e] at this
  apply mul_right_cancel₀ (pow_ne_zero k (pow_ne_zero k h0))
  rw [mul_assoc, this, Nat.add_sub_cancel_left]
  ring

theorem pow_le_gaussBinom (hq : 2 ≤ q) (h : k ≤ n) : q ^ (k * (n - k)) ≤ gaussBinom q n k := by
  have hr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have a := mul_le_mul_of_nonneg_left (independentFraction_mono hr le_rfl h)
    (show (0 : ℝ) ≤ (q : ℝ) ^ (k * (n - k)) by positivity)
  rw [← gaussBinom_mul_independentFraction hq h] at a
  have b := quarter_lt_independentFraction hr (le_refl k)
  exact_mod_cast le_of_mul_le_mul_right a (by linarith)

theorem gaussBinom_le (hq : 2 ≤ q) : gaussBinom q n k ≤ 4 * q ^ (k * (n - k)) := by
  obtain h | h := lt_or_ge n k
  · simp [gaussBinom_eq_zero_of_lt h]
  have hr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have a := mul_le_mul_of_nonneg_left (quarter_lt_independentFraction hr (le_refl k)).le
    (Nat.cast_nonneg (α := ℝ) (gaussBinom q n k))
  rw [gaussBinom_mul_independentFraction hq h] at a
  have b := a.trans (mul_le_of_le_one_right (by positivity) (independentFraction_le_one hr))
  have : (gaussBinom q n k : ℝ) ≤ 4 * (q : ℝ) ^ (k * (n - k)) := by linarith
  exact_mod_cast this

end Numbers

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- An independent tuple is a subspace together with a basis of it. -/
theorem card_submodule_finrank_eq (k : ℕ) :
    Nat.card {W : Submodule K V // finrank K W = k} = gaussBinom (Fintype.card K) (finrank K V) k := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain h | h := lt_or_ge (finrank K V) k
  · have : IsEmpty {W : Submodule K V // finrank K W = k} := ⟨fun W => h.not_ge (W.2 ▸ W.1.finrank_le)⟩
    simp [gaussBinom_eq_zero_of_lt h]
  have := Fintype.ofFinite {W : Submodule K V // finrank K W = k}
  let f (x : Σ W : {W : Submodule K V // finrank K W = k}, {t : Fin k → W.1 // LinearIndependent K t}) :
      {s : Fin k → V // LinearIndependent K s} := ⟨x.1.1.subtype ∘ x.2.1, x.2.2.map' _ x.1.1.ker_subtype⟩
  have span (x) : Submodule.span K (Set.range (f x).1) = x.1.1 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (x.2.1 i).2))
      (by rw [finrank_span_eq_card (f x).2, x.1.2, Fintype.card_fin])
  have hf : f.Bijective := by
    constructor
    · rintro ⟨W, t⟩ ⟨W', t'⟩ e
      obtain rfl : W = W' := Subtype.ext ((span ⟨W, t⟩).symm.trans (e ▸ span ⟨W', t'⟩))
      exact congrArg _ (Subtype.ext (funext fun i => Subtype.ext (congrFun (congrArg Subtype.val e) i)))
    · intro s
      exact ⟨⟨⟨Submodule.span K (Set.range s.1), by rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩,
        fun i => ⟨s.1 i, Submodule.subset_span ⟨i, rfl⟩⟩, .of_comp (Submodule.subtype _) s.2⟩, rfl⟩
  have e := congrArg (Nat.cast (R := ℝ)) (Nat.card_congr (Equiv.ofBijective f hf))
  rw [Nat.card_sigma, Nat.cast_sum, sum_congr rfl fun W _ => by rw [card_linearIndependent_eq_fraction, W.2],
    card_linearIndependent_eq_fraction, sum_const, card_univ, ← Nat.card_eq_fintype_card, Fintype.card_fin,
    nsmul_eq_mul] at e
  have g := gaussBinom_mul_independentFraction hq h
  have hr := two_le_cast_card K
  have p := quarter_lt_independentFraction hr (le_refl k)
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ (mul_pos (pow_pos (by linarith : (0 : ℝ) < Fintype.card K) (k * k))
    (by linarith : 0 < independentFraction (Fintype.card K) k k)).ne'
  rw [e, mul_left_comm, g, ← mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' h, Nat.mul_comm]

/-- There are at most `4 q^(k(n-k))` subspaces of dimension `k`. -/
theorem card_submodule_finrank_le (k : ℕ) :
    Nat.card {W : Submodule K V // finrank K W = k} ≤ 4 * Fintype.card K ^ (k * (finrank K V - k)) :=
  (card_submodule_finrank_eq k).trans_le (gaussBinom_le Fintype.one_lt_card)
