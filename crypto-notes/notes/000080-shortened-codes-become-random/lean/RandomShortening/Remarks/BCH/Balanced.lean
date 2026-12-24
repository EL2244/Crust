import Shared.Algebra.Codes.Dual
import Shared.LinearAlgebra.Rank
import RandomShortening.Statements
import RandomShortening.Remarks.BCH.Stepanov

/-!
# Duals of BCH codes are balanced

Over the field with `q = 2 ^ m` elements, the dual of the BCH code of designed distance `δ` consists of the words
`α ↦ Tr (a₀ α + a₁ α³ + ⋯)` with `t = ⌊δ / 2⌋` terms. By the Carlitz–Uchiyama bound their bias is `O(t / √q)`. In particular
they are all different, so the dimension is `k₀ = m t`. If `q ≥ k₀⁶`, the bias is therefore `O(1 / m)` times `1 / k₀²`.
The constant is `28`, which is just good enough, since `2 ^ m ≥ k₀⁶ ≥ m⁶` forces `m ≥ 30`.
-/

noncomputable section

namespace RandomShortening

open Complexity Finset Matrix Module Polynomial

namespace BCH

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F2 K] {t : ℕ}

variable (K) in
/-- The word `α ↦ Tr (a₀ α + a₁ α³ + ⋯)`. -/
def traceWord (t : ℕ) : (Fin t → K) →ₗ[F2] (Kˣ → F2) where
  toFun a α := Algebra.trace F2 K (∑ i, a i * (α : K) ^ (2 * (i : ℕ) + 1))
  map_add' a b := by ext; simp [add_mul, sum_add_distrib]
  map_smul' c a := by ext; simp [mul_sum]

/-! ## The trace words are the dual of the BCH code -/

/-- The BCH check with exponent `j`. -/
def check (c : Kˣ → F2) (j : ℕ) : K := ∑ α : Kˣ, c α • (α : K) ^ j

/-- The checks with even exponents follow from the others by squaring. -/
theorem checks_iff_odd (c : Kˣ → F2) (δ : ℕ) :
    (∀ j ∈ Ico 1 δ, check c j = 0) ↔ ∀ i < δ / 2, check c (2 * i + 1) = 0 := by
  simp only [mem_Ico]
  refine ⟨fun all i hi => all _ (by omega), fun odd j => ?_⟩
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  intro hj
  obtain ⟨i, rfl | rfl⟩ := j.even_or_odd'
  · have : CharP K 2 := charP_of_injective_algebraMap' F2 2
    rw [← zero_pow two_ne_zero, ← ih i (by omega) (by omega), check, check, CharTwo.sum_sq]
    exact sum_congr rfl fun α _ => by rw [_root_.smul_pow, ZMod.pow_card, pow_mul']
  · exact odd i (by omega)

theorem traceWord_dotProduct (a : Fin t → K) (c : Kˣ → F2) :
    traceWord K t a ⬝ᵥ c = Algebra.trace F2 K (∑ i, a i * check c (2 * i + 1)) := by
  simp only [check, mul_sum, mul_smul_comm]
  rw [sum_comm, map_sum]
  exact sum_congr rfl fun α _ => by rw [← smul_sum, map_smul, mul_comm]; rfl

theorem mem_dual_traceWords (c : Kˣ → F2) :
    c ∈ LinearCode.dual (LinearMap.range (traceWord K t)) ↔ ∀ i < t, check c (2 * i + 1) = 0 := by
  constructor
  · refine fun orthogonal i hi => FiniteField.eq_of_forall_trace_mul_eq (K := F2) fun x => ?_
    have := orthogonal _ ⟨Pi.single ⟨i, hi⟩ x, rfl⟩
    rw [traceWord_dotProduct] at this
    simpa [Pi.single_apply, mul_comm x] using this
  · rintro odd _ ⟨a, rfl⟩
    simp [traceWord_dotProduct, odd]

theorem traceWords_mono {s : ℕ} (le : s ≤ t) : LinearMap.range (traceWord K s) ≤ LinearMap.range (traceWord K t) :=
  LinearCode.dual_le_dual_iff.1 fun c hc =>
    (mem_dual_traceWords c).2 fun i hi => (mem_dual_traceWords c).1 hc i (hi.trans_le le)

/-- The first term alone gives the code dimension `m`. -/
theorem finrank_le_finrank_traceWords (pos : 0 < t) : finrank F2 K ≤ finrank F2 (LinearMap.range (traceWord K t)) := by
  have injective : Function.Injective (traceWord K 1) := fun a a' same => _root_.funext fun i => by
    refine FiniteField.eq_of_forall_trace_mul_eq (K := F2) fun x => ?_
    rcases eq_or_ne x 0 with rfl | ne
    · simp
    · simpa [traceWord, Fin.eq_zero i] using congrFun same (Units.mk0 x ne)
  simpa [LinearMap.finrank_range_of_inj injective, finrank_pi_fintype] using
    Submodule.finrank_mono (traceWords_mono (K := K) (s := 1) pos)

/-! ## Their bias -/

/-- No symbol fills much more than half of a trace word. -/
theorem card_traceWord_eq_le (large : 2 ≤ finrank F2 K) {a : Fin t → K} (ha : a ≠ 0) (b : F2) :
    #{α | traceWord K t a α = b} ≤ Fintype.card K / 2 + 14 * t * √(Fintype.card K) := by
  obtain ⟨i, degree⟩ := exists_degree_sum_eq (P := fun i : Fin t => (X : K[X]) ^ (2 * (i : ℕ) + 1))
    (fun _ => pow_ne_zero _ X_ne_zero) (fun i j same => Fin.ext (by simpa using same)) ha
  replace degree := (natDegree_eq_of_degree_eq degree).trans (natDegree_X_pow _)
  refine le_trans (Nat.cast_le.2 ?_) ((card_trace_eq_le large (by rw [degree]; omega) b).trans ?_)
  · exact card_le_card_of_injOn Units.val (fun α hα => by simpa [traceWord, eval_finsetSum] using hα)
      Units.val_injective.injOn
  · rw [degree]
    gcongr _ + ?_ * _
    norm_cast
    omega

/-- While that bound says anything at all, different coefficients give different words. -/
theorem finrank_traceWords (large : 2 ≤ finrank F2 K) (few : 28 * t * √(Fintype.card K) + 2 < Fintype.card K) :
    finrank F2 (LinearMap.range (traceWord K t)) = t * finrank F2 K := by
  have injective : Function.Injective (traceWord K t) := by
    refine (injective_iff_map_eq_zero _).2 fun a zero => by_contra fun ha => ?_
    have zeros := card_traceWord_eq_le large ha 0
    have length : (Fintype.card K : ℝ) = Fintype.card Kˣ + 1 := by exact_mod_cast Fintype.card_eq_card_units_add_one K
    rw [filter_true_of_mem fun α _ => show traceWord K t a α = 0 from congrFun zero α, card_univ] at zeros
    linarith
  simp [LinearMap.finrank_range_of_inj injective, finrank_pi_fintype]

/-- If the dimension `k₀` is well below `√q`, then it is at least `t m`. (If there were more than `k₀` terms, the first
`k₀` of them would already give too many words.) -/
theorem mul_finrank_le {k₀ : ℕ} (large : 2 ≤ finrank F2 K) (dim : finrank F2 (LinearMap.range (traceWord K t)) = k₀)
    (pos : 0 < k₀) (few : 28 * k₀ * √(Fintype.card K) + 2 < Fintype.card K) : t * finrank F2 K ≤ k₀ := by
  have le := (Submodule.finrank_mono (traceWords_mono (min_le_left t k₀))).trans_eq dim
  rw [finrank_traceWords large (few.trans_le' (by gcongr; exact min_le_right _ _))] at le
  have := Nat.mul_le_mul_left (min t k₀) large
  rwa [min_eq_left (by omega)] at le

/-- A trace word with a nonzero coefficient has bias at most about `28 t / √q`. -/
theorem abs_zeros_sub_ones_le (large : 2 ≤ finrank F2 K) {a : Fin t → K} (ha : a ≠ 0) :
    |(#{α | traceWord K t a α = 0} : ℝ) - #{α | traceWord K t a α = 1}| ≤ 28 * t * √(Fintype.card K) + 1 := by
  have bound := card_traceWord_eq_le large ha
  have total : (#{α | traceWord K t a α = 0} : ℝ) + #{α | traceWord K t a α = 1} + 1 = Fintype.card K := by
    simp only [(by decide : ∀ b : F2, b = 1 ↔ ¬b = 0), Fintype.card_eq_card_units_add_one K]
    exact_mod_cast congrArg Nat.succ (card_filter_add_card_filter_not _)
  exact abs_le.2 ⟨by linarith [bound 1], by linarith [bound 0]⟩

/-- The arithmetic, with `R = √q`. -/
theorem small_of_cube_le {k₀ R : ℝ} (large : 30 ≤ k₀) (cube : k₀ ^ 3 ≤ R) :
    28 * k₀ * R + 2 < R * R ∧ ∀ t, t * 30 ≤ k₀ → k₀ ^ 2 * (28 * t * R + 1) + 1 ≤ R * R := by
  have square : 30 * k₀ ^ 2 ≤ R := by linarith [mul_le_mul_of_nonneg_right large (sq_nonneg k₀)]
  have linear : 900 * k₀ ≤ R := by linarith [mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ k₀)]
  have R_nonneg : 0 ≤ R := by linarith
  have := mul_le_mul_of_nonneg_right (by linarith : 1000 ≤ R) R_nonneg
  refine ⟨by linarith [mul_le_mul_of_nonneg_right linear R_nonneg], fun t few => ?_⟩
  linarith [mul_le_mul_of_nonneg_right few (mul_nonneg (sq_nonneg k₀) R_nonneg), mul_le_mul_of_nonneg_right cube R_nonneg]

end BCH

open BCH in
/-- The dual of a BCH code is balanced if its length is at least the sixth power of its dimension. -/
theorem dualBCHIsBalanced : DualBCHIsBalanced := by
  intro K _ _ _ _ δ k₀ A dim dual long x hx
  have pos : 0 < k₀ := (Function.ne_iff.1 hx).choose.pos
  -- In dimension one, every code is balanced.
  obtain rfl | two_le : k₀ = 1 ∨ 2 ≤ k₀ := by omega
  · refine abs_sub_le_of_nonneg_of_le ?_ ?_ ?_ ?_ <;> simp [card_le_univ]
  have same : code A = LinearMap.range (traceWord K (δ / 2)) := LinearCode.dual_injective <| Submodule.ext fun c =>
    (dual c).trans ((checks_iff_odd c δ).trans (mem_dual_traceWords c).symm)
  have nonzero : A *ᵥ x ≠ 0 :=
    ((rank_eq_card_width_iff_injective.1 (dim.trans (Fintype.card_fin k₀).symm)).ne_iff' A.mulVec_zero).2 hx
  replace dim : finrank F2 (LinearMap.range (traceWord K (δ / 2))) = k₀ := same ▸ dim
  obtain ⟨a, (word : traceWord K (δ / 2) a = A *ᵥ x)⟩ := same.le ⟨x, rfl⟩
  have ha : a ≠ 0 := ne_zero_of_map (word ▸ nonzero)
  have card := Fintype.card_eq_card_units_add_one K
  have degree_le : finrank F2 K ≤ k₀ := (finrank_le_finrank_traceWords (Function.ne_iff.1 ha).choose.pos).trans_eq dim
  have degree : 30 ≤ finrank F2 K := by
    have size := Module.card_eq_pow_finrank (K := F2) (V := K)
    rw [ZMod.card] at size
    have := (by decide : ∀ m < 30, 2 ^ m ≤ 2 ^ 6 ∨ 2 ^ m ≤ m ^ 6) (finrank F2 K)
    have := Nat.pow_le_pow_left two_le 6
    have := Nat.pow_le_pow_left degree_le 6
    omega
  obtain ⟨nontrivial, enough⟩ := small_of_cube_le (k₀ := k₀) (R := √(Fintype.card K)) (mod_cast degree.trans degree_le)
    (Real.le_sqrt_of_sq_le (by rw [← pow_mul, card]; exact_mod_cast Nat.le_succ_of_le long))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at nontrivial enough
  have few_terms : δ / 2 * 30 ≤ k₀ := (Nat.mul_le_mul_left _ degree).trans (mul_finrank_le (by omega) dim pos nontrivial)
  rw [← word]
  refine (abs_zeros_sub_ones_le (by omega) ha).trans ?_
  rw [one_div, le_inv_mul_iff₀ (by positivity)]
  have : (Fintype.card K : ℝ) = Fintype.card Kˣ + 1 := mod_cast card
  linarith [enough (δ / 2 : ℕ) (mod_cast few_terms)]

open BCH in
/-- There are such codes over every field with `2 ^ 30` elements or more: any `t` with `(t m)⁶ < 2 ^ m` gives one of designed
distance `2 t` and dimension `t m`. -/
theorem exists_dualBCH (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra F2 K] (degree : 30 ≤ finrank F2 K) {t : ℕ}
    (pos : 0 < t) (long : (t * finrank F2 K) ^ 6 < 2 ^ finrank F2 K) :
    ∃ A : Matrix Kˣ (Fin (t * finrank F2 K)) F2, (code A).dim = t * finrank F2 K ∧
      (∀ c, c ∈ (code A).dual ↔ ∀ j ∈ Ico 1 (2 * t), ∑ α : Kˣ, c α • (α : K) ^ j = 0) ∧
      (t * finrank F2 K) ^ 6 ≤ Fintype.card Kˣ := by
  have size : Fintype.card K = 2 ^ finrank F2 K := by rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
  have large : 30 ≤ t * finrank F2 K := degree.trans (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨nontrivial, -⟩ := small_of_cube_le (k₀ := (t * finrank F2 K : ℕ)) (R := √(Fintype.card K)) (mod_cast large)
    (Real.le_sqrt_of_sq_le (by rw [← pow_mul, size]; exact_mod_cast long.le))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at nontrivial
  have dim := finrank_traceWords (K := K) (t := t) (by omega)
    (nontrivial.trans_le' (by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨basis, -, spans⟩ := (LinearMap.range (traceWord K t)).exists_linearIndependent_span_eq dim
  refine ⟨(of basis)ᵀ, ?_⟩
  rw [show code (of basis)ᵀ = LinearMap.range (traceWord K t) from (range_mulVecLin _).trans spans]
  refine ⟨dim, fun c => (mem_dual_traceWords c).trans ?_, ?_⟩
  · simpa [check] using (checks_iff_odd c (2 * t)).symm
  · rw [Fintype.card_units, size]
    exact Nat.le_sub_one_of_lt long

/-- The largest such `t` makes the length polynomial in the dimension. -/
theorem exists_short_dualBCH (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra F2 K] (degree : 30 ≤ finrank F2 K) :
    ∃ (δ k₀ : ℕ) (A : Matrix Kˣ (Fin k₀) F2), (code A).dim = k₀ ∧
      (∀ c, c ∈ (code A).dual ↔ ∀ j ∈ Ico 1 δ, ∑ α : Kˣ, c α • (α : K) ^ j = 0) ∧
      k₀ ^ 6 ≤ Fintype.card Kˣ ∧ Fintype.card Kˣ < 64 * k₀ ^ 6 := by
  have size : Fintype.card K = 2 ^ finrank F2 K := by rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
  have first {m : ℕ} (hm : 30 ≤ m) : m ^ 6 < 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have : (10 * (m + 1)) ^ 6 ≤ (11 * m) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      rw [mul_pow, mul_pow] at this
      omega
  have ends : ∃ t, 2 ^ finrank F2 K ≤ ((t + 1) * finrank F2 K) ^ 6 := ⟨2 ^ finrank F2 K,
    le_trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_self_pow (by decide) _)⟩
  have last := Nat.find_spec ends
  have pos : 0 < Nat.find ends := (Nat.find_pos ends).2 (by simpa using first degree)
  have long := Nat.find_min ends (Nat.sub_one_lt pos.ne')
  rw [Nat.sub_add_cancel pos, not_le] at long
  obtain ⟨A, dim, dual, length⟩ := exists_dualBCH K degree pos long
  refine ⟨_, _, A, dim, dual, length, ?_⟩
  have double := Nat.pow_le_pow_left
    (Nat.mul_le_mul_right (finrank F2 K) (by omega : Nat.find ends + 1 ≤ 2 * Nat.find ends)) 6
  rw [mul_assoc, mul_pow 2] at double
  have := Fintype.card_eq_card_units_add_one K
  omega

end RandomShortening
