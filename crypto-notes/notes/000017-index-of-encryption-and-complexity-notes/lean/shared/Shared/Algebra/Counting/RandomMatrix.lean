import Shared.Algebra.Counting.Subspaces
import Shared.LinearAlgebra.Definitions.Matrices
import Shared.Probability.Definitions

/-! The dimension of the span of uniform vectors, and the rank of a uniform matrix, over a finite field. -/

open Finset Module Submodule

private theorem pr_unif_eq {Ω : Type*} [Finite Ω] [Nonempty Ω] (E : Ω → Prop) :
    (unif Ω).pr E = Nat.card {a // E a} / Nat.card Ω := by
  classical
  let := Fintype.ofFinite Ω
  simp only [Law.pr, unif, unifOn, Law.ofFinset]
  rw [← mul_sum, sum_boole, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, card_univ,
    inv_mul_eq_div]

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

local notation "q" => Fintype.card K
local notation "dim " s:max => finrank K (span K (Set.range s))

/-- A further vector keeps the dimension if it lies in the span, and raises it by one otherwise. -/
private theorem sum_succ [Fintype V] (k : ℕ) (φ : ℕ → ℝ) : ∑ s : Fin (k + 1) → V, φ (dim s) =
    ∑ t : Fin k → V, ((q : ℝ) ^ (dim t) * φ (dim t) + ((q : ℝ) ^ finrank K V - (q : ℝ) ^ (dim t)) * φ (dim t + 1)) := by
  classical
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun t _ => ?_
  have h (x : V) : φ (dim (Fin.consEquiv (fun _ => V) (x, t))) =
      φ (dim t + 1) + (if x ∈ span K (Set.range t) then 1 else 0) * (φ (dim t) - φ (dim t + 1)) := by
    rw [show Set.range (Fin.consEquiv (fun _ => V) (x, t)) = insert x (Set.range t) from Fin.range_cons x t]
    split
    next h => rw [span_insert_eq_span h]; ring
    next h =>
      let b := finBasis K (span K (Set.range t))
      have hb := b.linearIndependent.map' _ (span K (Set.range t)).ker_subtype
      have e : span K (Set.range ((span K (Set.range t)).subtype ∘ b)) = span K (Set.range t) :=
        eq_of_le_of_finrank_eq (span_le.2 (Set.range_subset_iff.2 fun i => (b i).2))
          (by rw [finrank_span_eq_card hb, Fintype.card_fin])
      have := finrank_span_eq_card (linearIndependent_finCons.2 ⟨hb, e.symm ▸ h⟩)
      rw [Fin.range_cons, span_insert, e, ← span_insert, Fintype.card_fin] at this
      rw [this]; ring
  have c : #{x | x ∈ span K (Set.range t)} = q ^ (dim t) :=
    (Fintype.card_subtype _).symm.trans (card_eq_pow_finrank (K := K) (V := span K (Set.range t)))
  rw [sum_congr rfl fun x _ => h x, sum_add_distrib, ← sum_mul, sum_boole, c, sum_const, card_univ,
    card_eq_pow_finrank (K := K) (V := V), nsmul_eq_mul]
  push_cast
  ring

private theorem sum_eq [Fintype V] (k r : ℕ) : ∑ s : Fin k → V, (if dim s = r then 1 else 0 : ℝ) =
    gaussBinom q k r * ∏ i ∈ range r, ((q : ℝ) ^ finrank K V - (q : ℝ) ^ i) := by
  induction k generalizing r with
  | zero =>
    have (s : Fin 0 → V) : dim s = 0 := finrank_span_eq_card linearIndependent_empty_type
    simp only [this]
    cases r <;> simp [gaussBinom]
  | succ k ih =>
    rw [sum_succ k fun d => if d = r then 1 else 0]
    obtain _ | r := r
    · refine .trans (sum_congr rfl fun t _ => ?_) ((ih 0).trans (by simp))
      generalize dim t = d
      by_cases h : d = 0 <;> simp [h]
    have h (d : ℕ) : (q : ℝ) ^ d * (if d = r + 1 then 1 else 0) +
        ((q : ℝ) ^ finrank K V - (q : ℝ) ^ d) * (if d + 1 = r + 1 then 1 else 0) =
        (q : ℝ) ^ (r + 1) * (if d = r + 1 then 1 else 0) +
        ((q : ℝ) ^ finrank K V - (q : ℝ) ^ r) * (if d = r then 1 else 0) := by
      by_cases a : d = r + 1 <;> by_cases b : d = r <;> simp [a, b]
    simp only [h, sum_add_distrib, ← mul_sum, ih, gaussBinom, prod_range_succ]
    push_cast
    ring

private theorem sum_le [Fintype V] (k r : ℕ) (hr : r ≤ k) : ∑ s : Fin k → V, (if dim s ≤ r then 1 else 0 : ℝ) ≤
    gaussBinom q k r * ((q : ℝ) ^ finrank K V) ^ r := by
  have hq := two_le_cast_card K
  have zero (k : ℕ) : ∑ s : Fin k → V, (if dim s ≤ 0 then 1 else 0 : ℝ) ≤
      gaussBinom q k 0 * ((q : ℝ) ^ finrank K V) ^ 0 := by
    simp only [Nat.le_zero, sum_eq]; simp
  induction k generalizing r with
  | zero => exact Nat.le_zero.1 hr ▸ zero 0
  | succ k ih =>
    obtain _ | r := r
    · exact zero _
    obtain rfl | hr := (Nat.le_of_succ_le_succ hr).eq_or_lt
    · refine (sum_le_sum (g := fun _ => 1) fun s _ => by split <;> norm_num).trans ?_
      have : (1 : ℝ) ≤ gaussBinom q (r + 1) (r + 1) := by
        simpa using pow_le_gaussBinom (Fintype.one_lt_card (α := K)) (le_refl (r + 1))
      simpa [card_eq_pow_finrank (K := K) (V := V)] using
        le_mul_of_one_le_left (b := ((q : ℝ) ^ finrank K V) ^ (r + 1)) (by positivity) this
    rw [sum_succ k fun d => if d ≤ r + 1 then 1 else 0]
    have h (d : ℕ) : (q : ℝ) ^ d * (if d ≤ r + 1 then 1 else 0) +
        ((q : ℝ) ^ finrank K V - (q : ℝ) ^ d) * (if d + 1 ≤ r + 1 then 1 else 0) ≤
        (q : ℝ) ^ (r + 1) * (if d ≤ r + 1 then 1 else 0) + (q : ℝ) ^ finrank K V * (if d ≤ r then 1 else 0) := by
      obtain a | rfl | a := lt_trichotomy d (r + 1)
      · simp [a.le, Nat.le_of_lt_succ a]
      · simp
      · simp [a.not_ge, show ¬d ≤ r by omega]
    refine (sum_le_sum fun t _ => h (dim t)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih _ hr) (by positivity))
      (mul_le_mul_of_nonneg_left (ih _ hr.le) (by positivity))).trans_eq ?_
    simp only [gaussBinom, Nat.succ_eq_add_one]
    push_cast
    ring

section Vectors

variable [Finite V] {ι : Type*} [Fintype ι] {r : ℕ}

private theorem pr_eq_sum [Fintype V] (P : ℕ → Prop) [DecidablePred P] : (unif (ι → V)).pr (fun s => P (dim s)) =
    (∑ s : Fin (Fintype.card ι) → V, if P (dim s) then 1 else 0) / ((q : ℝ) ^ finrank K V) ^ Fintype.card ι := by
  have e : {s : ι → V // P (dim s)} ≃ {s : Fin (Fintype.card ι) → V // P (dim s)} :=
    ((Fintype.equivFin ι).arrowCongr (.refl V)).subtypeEquiv fun s => by
      rw [show Set.range ((Fintype.equivFin ι).arrowCongr (.refl V) s) = Set.range s from
        (Fintype.equivFin ι).symm.surjective.range_comp s]
  rw [pr_unif_eq, Nat.card_congr e, Nat.card_fun, sum_boole]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_pow_finrank (K := K) (V := V), Nat.cast_pow]

/-- The law of the dimension that uniform vectors span. -/
theorem pr_finrank_span_eq (hk : r ≤ Fintype.card ι) (hn : r ≤ finrank K V) :
    (unif (ι → V)).pr (fun s => finrank K (span K (Set.range s)) = r) =
      independentFraction q (Fintype.card ι) r * independentFraction q (finrank K V) r / independentFraction q r r /
        (q : ℝ) ^ ((Fintype.card ι - r) * (finrank K V - r)) := by
  have := Fintype.ofFinite V
  have hq := two_le_cast_card K
  have h0 : (q : ℝ) ≠ 0 := by linarith
  have p := quarter_lt_independentFraction hq (le_refl r)
  have g := gaussBinom_mul_independentFraction (Fintype.one_lt_card (α := K)) hk
  have e (n : ℕ) : ∏ i ∈ range r, ((q : ℝ) ^ n - (q : ℝ) ^ i) = independentFraction q n r * ((q : ℝ) ^ n) ^ r := by
    rw [independentFraction, ← card_range r, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
  rw [pr_eq_sum (· = r), sum_eq, e, div_div, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ h0))
    (mul_ne_zero (by linarith) (pow_ne_zero _ h0))]
  generalize Fintype.card ι = k at *
  generalize finrank K V = n at *
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left] at g ⊢
  linear_combination independentFraction q (r + b) r * ((q : ℝ) ^ (r + b)) ^ r * (q : ℝ) ^ (a * b) * g

/-- `k` uniform vectors in dimension `n` span at most `r` dimensions with probability at most `4 q^(-(k-r)(n-r))`. -/
theorem pr_finrank_span_le (r : ℕ) : (unif (ι → V)).pr (fun s => finrank K (span K (Set.range s)) ≤ r) ≤
    4 / (q : ℝ) ^ ((Fintype.card ι - r) * (finrank K V - r)) := by
  have := Fintype.ofFinite V
  have h0 : (0 : ℝ) < q := by linarith [two_le_cast_card K]
  by_cases h : (Fintype.card ι - r) * (finrank K V - r) = 0
  · rw [h, pr_unif_eq]
    exact (div_le_one_of_le₀ (Nat.cast_le.2 (Nat.card_le_card_of_injective _ Subtype.val_injective))
      (Nat.cast_nonneg _)).trans (by norm_num)
  rw [Nat.mul_eq_zero] at h
  have hk : r ≤ Fintype.card ι := by omega
  have hn : r ≤ finrank K V := by omega
  have g : (gaussBinom q (Fintype.card ι) r : ℝ) ≤ 4 * (q : ℝ) ^ (r * (Fintype.card ι - r)) := by
    exact_mod_cast gaussBinom_le (Fintype.one_lt_card (α := K))
  rw [pr_eq_sum (· ≤ r), div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right ((sum_le _ r hk).trans (mul_le_mul_of_nonneg_right g (by positivity)))
    (by positivity)).trans_eq ?_
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hn
  simp only [ha, hb, Nat.add_sub_cancel_left]
  ring

theorem pr_linearIndependent :
    (unif (ι → V)).pr (fun s => LinearIndependent K s) = independentFraction q (finrank K V) (Fintype.card ι) := by
  have h0 : (q : ℝ) ≠ 0 := by linarith [two_le_cast_card K]
  rw [pr_unif_eq, card_linearIndependent_eq_fraction, Nat.card_fun, natCard_eq_pow_finrank (K := K) (V := V)]
  simp only [Nat.card_eq_fintype_card, Nat.cast_pow, ← pow_mul]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ h0)

theorem pr_span_eq_top :
    (unif (ι → V)).pr (fun s => span K (Set.range s) = ⊤) = independentFraction q (Fintype.card ι) (finrank K V) := by
  have hq := two_le_cast_card K
  have e (s : ι → V) : span K (Set.range s) = ⊤ ↔ dim s = finrank K V :=
    ⟨fun h => by rw [h, finrank_top], eq_top_of_finrank_eq⟩
  simp only [e]
  obtain h | h := lt_or_ge (Fintype.card ι) (finrank K V)
  · have : IsEmpty {s : ι → V // dim s = finrank K V} := ⟨fun s => h.not_ge (s.2.ge.trans (finrank_range_le_card s.1))⟩
    simp [pr_unif_eq, independentFraction_eq_zero hq h]
  · have p := quarter_lt_independentFraction hq (le_refl (finrank K V))
    rw [pr_finrank_span_eq h le_rfl, mul_div_cancel_right₀ _ (by linarith)]
    simp

private theorem pr_not_eq {α : Type*} (μ : Law α) (E : α → Prop) : μ.pr (fun a => ¬E a) = 1 - μ.pr E := by
  rw [eq_sub_iff_add_eq, Law.pr, Law.pr, μ.ex_eq_sum_support, μ.ex_eq_sum_support, ← sum_add_distrib]
  exact (sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]).trans μ.sum_support_mass

theorem one_sub_independentFraction_le_div {x : ℝ} (hx : 2 ≤ x) (n k : ℕ) :
    1 - independentFraction x n k ≤ x ^ k / x ^ n := by
  have : 0 < x := by linarith
  exact (one_sub_independentFraction_le hx).trans (div_le_div₀ (by positivity) (by linarith) (by positivity)
    (le_mul_of_one_le_left (by positivity) (by linarith)))

theorem pr_not_linearIndependent_le :
    (unif (ι → V)).pr (fun s => ¬LinearIndependent K s) ≤ (q : ℝ) ^ Fintype.card ι / (q : ℝ) ^ finrank K V := by
  rw [pr_not_eq, pr_linearIndependent]
  exact one_sub_independentFraction_le_div (two_le_cast_card K) _ _

theorem pr_span_ne_top_le :
    (unif (ι → V)).pr (fun s => span K (Set.range s) ≠ ⊤) ≤ (q : ℝ) ^ finrank K V / (q : ℝ) ^ Fintype.card ι := by
  rw [pr_not_eq _ fun s : ι → V => span K (Set.range s) = ⊤, pr_span_eq_top]
  exact one_sub_independentFraction_le_div (two_le_cast_card K) _ _

end Vectors

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}

/-- The rank of a uniform matrix is the dimension that its uniform columns span. -/
theorem pr_rank (P : ℕ → Prop) : (unif (Matrix m n K)).pr (fun A => P A.rank) =
    (unif (n → m → K)).pr fun s => P (finrank K (span K (Set.range s))) := by
  let e : Matrix m n K ≃ (n → m → K) := ⟨fun A => A.col, fun s => (of s)ᵀ, fun _ => rfl, fun _ => rfl⟩
  rw [pr_unif_eq, pr_unif_eq, Nat.card_congr e]
  congr 2
  exact Nat.card_congr (e.subtypeEquiv fun A => by rw [rank, range_mulVecLin]; rfl)

/-- The law of the rank of a uniform matrix. -/
theorem pr_rank_eq (hm : r ≤ Fintype.card m) (hn : r ≤ Fintype.card n) :
    (unif (Matrix m n K)).pr (fun A => A.rank = r) =
      independentFraction q (Fintype.card m) r * independentFraction q (Fintype.card n) r / independentFraction q r r /
        (q : ℝ) ^ ((Fintype.card m - r) * (Fintype.card n - r)) := by
  rw [pr_rank (· = r), pr_finrank_span_eq hn (by simpa), finrank_fintype_fun_eq_card, mul_comm, Nat.mul_comm]

/-- A uniform `m × n` matrix has rank at most `r` with probability at most `4 q^(-(m-r)(n-r))`. -/
theorem pr_rank_le (r : ℕ) : (unif (Matrix m n K)).pr (fun A => A.rank ≤ r) ≤
    4 / (q : ℝ) ^ ((Fintype.card m - r) * (Fintype.card n - r)) := by
  rw [pr_rank (· ≤ r), Nat.mul_comm, ← finrank_fintype_fun_eq_card K (η := m)]
  exact pr_finrank_span_le r

theorem le_pr_rank_eq (hm : r ≤ Fintype.card m) (hn : r ≤ Fintype.card n) :
    1 / 4 / (q : ℝ) ^ ((Fintype.card m - r) * (Fintype.card n - r)) ≤ (unif (Matrix m n K)).pr fun A => A.rank = r := by
  have hq := two_le_cast_card K
  have p := quarter_lt_independentFraction hq (le_refl r)
  rw [pr_rank_eq hm hn]
  refine div_le_div_of_nonneg_right ((le_div_iff₀' (by linarith)).2 ?_) (by positivity)
  exact mul_le_mul (independentFraction_mono hq le_rfl hm) (quarter_lt_independentFraction hq hn).le (by norm_num)
    (independentFraction_nonneg hq)

/-- The probability of full row rank. -/
theorem pr_rank_eq_card_height (h : Fintype.card m ≤ Fintype.card n) :
    (unif (Matrix m n K)).pr (fun A => A.rank = Fintype.card m) =
      independentFraction q (Fintype.card n) (Fintype.card m) := by
  have p := quarter_lt_independentFraction (two_le_cast_card K) (le_refl (Fintype.card m))
  rw [pr_rank_eq le_rfl h, mul_div_cancel_left₀ _ (by linarith)]
  simp

/-- The probability of full column rank. -/
theorem pr_rank_eq_card_width (h : Fintype.card n ≤ Fintype.card m) :
    (unif (Matrix m n K)).pr (fun A => A.rank = Fintype.card n) =
      independentFraction q (Fintype.card m) (Fintype.card n) := by
  have p := quarter_lt_independentFraction (two_le_cast_card K) (le_refl (Fintype.card n))
  rw [pr_rank_eq h le_rfl, mul_div_cancel_right₀ _ (by linarith)]
  simp

private theorem pr_not_le {α : Type*} [Finite α] [Nonempty α] {E : α → Prop} {a b : ℕ}
    (h : a ≤ b → (unif α).pr E = independentFraction q b a) :
    (unif α).pr (fun x => ¬E x) ≤ (q : ℝ) ^ a / (q : ℝ) ^ b := by
  have hq := two_le_cast_card K
  rw [pr_not_eq]
  obtain g | g := le_total a b
  · rw [h g]; exact one_sub_independentFraction_le_div hq _ _
  · exact (sub_le_self _ (by rw [pr_unif_eq]; positivity)).trans
      ((one_le_div (pow_pos (by linarith) _)).2 (pow_le_pow_right₀ (by linarith) g))

/-- A uniform `m × n` matrix has full row rank except with probability `q^(m-n)`. -/
theorem pr_rank_ne_card_height_le : (unif (Matrix m n K)).pr (fun A => A.rank ≠ Fintype.card m) ≤
    (q : ℝ) ^ Fintype.card m / (q : ℝ) ^ Fintype.card n := pr_not_le pr_rank_eq_card_height

/-- A uniform `m × n` matrix has full column rank except with probability `q^(n-m)`. -/
theorem pr_rank_ne_card_width_le : (unif (Matrix m n K)).pr (fun A => A.rank ≠ Fintype.card n) ≤
    (q : ℝ) ^ Fintype.card n / (q : ℝ) ^ Fintype.card m := pr_not_le pr_rank_eq_card_width

theorem pr_isUnit [DecidableEq n] :
    (unif (Matrix n n K)).pr IsUnit = independentFraction q (Fintype.card n) (Fintype.card n) := by
  rw [← pr_rank_eq_card_height le_rfl]
  congr 1
  ext A
  have e : IsUnit A ↔ Function.Surjective A.mulVec := by
    constructor
    · intro h y
      obtain ⟨B, hB⟩ := h.exists_right_inv
      exact ⟨B *ᵥ y, by rw [mulVec_mulVec, hB, one_mulVec]⟩
    · intro h
      choose f hf using h
      exact IsUnit.of_mul_eq_one (of fun i j => f (fun l => (1 : Matrix n n K) l j) i)
        (Matrix.ext fun i j => congrFun (hf _) i)
  rw [e, ← coe_mulVecLin, ← LinearMap.range_eq_top, rank,
    ← finrank_fintype_fun_eq_card K (η := n)]
  exact ⟨fun h => by rw [h, finrank_top], eq_top_of_finrank_eq⟩

/-- More than a quarter of the square matrices are invertible. -/
theorem quarter_lt_pr_isUnit [DecidableEq n] : 1 / 4 < (unif (Matrix n n K)).pr IsUnit :=
  (quarter_lt_independentFraction (two_le_cast_card K) le_rfl).trans_eq pr_isUnit.symm

theorem pr_not_isUnit_le [DecidableEq n] : (unif (Matrix n n K)).pr (fun A => ¬IsUnit A) ≤ 1 / ((q : ℝ) - 1) := by
  have hq := two_le_cast_card K
  have h : (0 : ℝ) < (q : ℝ) ^ Fintype.card n := pow_pos (by linarith) _
  rw [pr_not_eq, pr_isUnit]
  refine (one_sub_independentFraction_le hq).trans ?_
  rw [div_le_div_iff₀ (mul_pos (by linarith) h) (by linarith)]
  nlinarith

end Matrix
