import LatticeGap.LatticeAlgorithms.Exchange
/-!
# The LLL algorithm

Exchanges are made until no squared Gram–Schmidt length is less than `2/3` of the one before. The product of the minors
shrinks with each exchange and is bounded below, so polynomially many steps are enough. The usual constant is `1/2`; the
better one leaves an exponential margin, which makes the Gaussian sampler simple.
-/
noncomputable section
namespace LatticeGap.LLL
open Matrix Finset

variable {n : ℕ} {G : RatMatrix n} {U : Matrix (Fin n) (Fin n) ℤ}

/-- No two neighbours are in the wrong order. -/
def IsReduced (G : RatMatrix n) : Prop := ∀ i j, ¬ IsDescent G i j

/-- The first pair of neighbours that are in the wrong order. -/
def findDescent (G : RatMatrix n) : Option (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).find? fun p => IsDescent G p.1 p.2

/-- One step, on the basis whose coordinates are the rows of `U`. -/
def step (G : RatMatrix n) (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  match findDescent (rebase G U) with
  | none => U
  | some p => exchange (rebase G U) p.1 p.2 * U

theorem step_cases (G : RatMatrix n) (U : Matrix (Fin n) (Fin n) ℤ) : IsReduced (rebase G U) ∧ step G U = U ∨
    ∃ i j, IsDescent (rebase G U) i j ∧ step G U = exchange (rebase G U) i j * U := by
  unfold step
  cases h : findDescent (rebase G U) with
  | none => exact .inl ⟨fun i j => by simpa using List.find?_eq_none.1 h (i, j) (by simp), rfl⟩
  | some p => exact .inr ⟨p.1, p.2, by simpa using List.find?_some h, rfl⟩

/-- The product of the minors. -/
def potential (G : RatMatrix n) : ℚ := ∏ k : Fin n, minor G k

/-- A common denominator of the entries. -/
def denominator (G : RatMatrix n) : ℕ := ∏ i, ∏ j, (G i j).den

/-- A bound on the number of exchanges. -/
def stepCount (G : RatMatrix n) : ℕ := 8 * (⌈((denominator G : ℚ) ^ n) ^ n * potential G⌉.toNat.log2 + 1)

/-- The coordinates of an LLL-reduced basis. -/
def reduce (G : RatMatrix n) : Matrix (Fin n) (Fin n) ℤ := (step G)^[stepCount G] 1

/-- What holds after `t` steps. -/
structure Invariant (G : RatMatrix n) (t : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unimodular : IsUnit U.det
  minor_le : ∀ k ≤ n, minor (rebase G U) k ≤ minor G k
  progress : IsReduced (rebase G U) ∨ potential (rebase G U) ≤ (11 / 12) ^ t * potential G

/-- A bound on the squared length of every basis vector that an exchange produces. -/
def lengthBound (G : RatMatrix n) : ℚ := ∑ k : Fin n, 2 ^ 2 * (denominator G ^ n * minor G (k + 1))

namespace IsGram
variable (hG : IsGram G)
include hG

theorem potential_exchange_le {i j : Fin n} (h : IsDescent G i j) :
    potential (LLL.rebase G (exchange G i j)) ≤ 11 / 12 * potential G := by
  have new := hG.rebase (hG.isUnit_det_exchange i j)
  refine (prod_le_prod₀ (g := fun k => (if k = j then 11 / 12 else 1) * minor G k)
    (fun k _ => (new.minor_pos k.val k.2.le).le) fun k _ => ?_).trans_eq (by rw [prod_mul_distrib]; simp [potential])
  split_ifs with eq
  · simpa only [eq] using hG.minor_exchange_lt h
  · simpa using hG.minor_exchange_le h k.2.le

theorem invariant (t : ℕ) : Invariant G t ((step G)^[t] 1) := by
  induction t with
  | zero => exact ⟨by simp, by simp [rebase_one], by simp [rebase_one]⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize (step G)^[t] 1 = U at ih
    have hU := hG.rebase ih.unimodular
    obtain ⟨reduced, eq⟩ | ⟨i, j, descent, eq⟩ := step_cases G U <;> rw [eq]
    · exact ⟨ih.unimodular, ih.minor_le, .inl reduced⟩
    · refine ⟨?_, fun k le => ?_, .inr ?_⟩
      · rw [det_mul]
        exact (hU.isUnit_det_exchange i j).mul ih.unimodular
      · rw [rebase_mul]
        exact (hU.minor_exchange_le descent le).trans (ih.minor_le k le)
      · rw [rebase_mul, pow_succ]
        linarith [hU.potential_exchange_le descent, ih.progress.resolve_left fun reduced => reduced i j descent]

/-- In every basis, the minors are positive integers once the denominators are cleared. -/
theorem one_le_minor (hU : IsUnit U.det) {k : ℕ} (le : k ≤ n) : 1 ≤ denominator G ^ n * minor (LLL.rebase G U) k := by
  have pos : 0 < denominator G := prod_pos fun i _ => prod_pos fun j _ => (G i j).den_pos
  have integral (i j : Fin n) : ∃ z : ℤ, denominator G * G i j = z := by
    obtain ⟨c, hc⟩ : (G i j).den ∣ denominator G := (dvd_prod_of_mem (fun j => (G i j).den) (mem_univ j)).trans
      (dvd_prod_of_mem (fun i => ∏ j, (G i j).den) (mem_univ i))
    refine ⟨(G i j).num * c, ?_⟩
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  choose Z hZ using integral
  have eq : (denominator G : ℚ) • leading (LLL.rebase G U) k = toRat (.of fun i j =>
      if i.val < k then ∑ a, U i a * ∑ b, Z a b * U j b else if i = j then denominator G else 0) := by
    ext i j
    simp only [toRat, map_apply, leading, LLL.rebase, of_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
      ofInt_apply]
    push_cast
    simp only [← hZ, mul_ite, Finset.mul_sum, mul_one, mul_zero, mul_assoc, mul_left_comm (denominator G : ℚ)]
  have positive := mul_pos (pow_pos (Nat.cast_pos.2 pos) n) ((hG.rebase hU).minor_pos k le)
  have dets := congrArg det eq
  rw [det_smul, Fintype.card_fin, det_toRat, ← minor] at dets
  rw [dets] at positive ⊢
  exact_mod_cast Int.cast_pos.1 positive

/-- **LLL terminates** with a reduced basis. -/
theorem isReduced : IsReduced (LLL.rebase G (reduce G)) := by
  have inv : Invariant G _ (reduce G) := hG.invariant (stepCount G)
  refine inv.progress.resolve_right fun small => ?_
  have large : 1 ≤ ((denominator G : ℚ) ^ n) ^ n * potential (LLL.rebase G (reduce G)) := by
    simpa [prod_mul_distrib, potential] using
      prod_le_prod₀ (s := univ) (fun (k : Fin n) _ => zero_le_one) fun k _ => hG.one_le_minor inv.unimodular k.2.le
  have nonneg : 0 ≤ ((denominator G : ℚ) ^ n) ^ n := by positivity
  rw [stepCount, pow_mul] at small
  generalize ((denominator G : ℚ) ^ n) ^ n = D at *
  have lt : D * potential G < 2 ^ (⌈D * potential G⌉.toNat.log2 + 1) := (Int.le_ceil _).trans_lt <| by
    exact_mod_cast (Int.self_le_toNat _).trans_lt (Int.ofNat_lt.2 (Nat.lt_log2_self (n := ⌈D * potential G⌉.toNat)))
  generalize ⌈D * potential G⌉.toNat.log2 + 1 = m at *
  have halved : ((11 / 12 : ℚ) ^ 8) ^ m * 2 ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have pos : 0 < ((11 / 12 : ℚ) ^ 8) ^ m := by positivity
  generalize ((11 / 12 : ℚ) ^ 8) ^ m = r at *
  linarith [mul_le_mul_of_nonneg_left small nonneg, mul_lt_mul_of_pos_left lt pos]

theorem isUnit_det_reduce : IsUnit (reduce G).det := (hG.invariant _).unimodular

/-- Every Gram–Schmidt length is at least `(2/3) ^ (n/2)` times the length of the first vector. -/
theorem first_le_sqLength_reduce (k : Fin n) :
    (2 / 3) ^ n * normSq G (ofInt (reduce G ⟨0, k.pos⟩)) ≤ sqLength (LLL.rebase G (reduce G)) k := by
  have hR := hG.rebase hG.isUnit_det_reduce
  let first : Fin n := ⟨0, k.pos⟩
  have chain (m : ℕ) (lt : m < n) :
      (2 / 3) ^ m * sqLength (LLL.rebase G (reduce G)) first ≤ sqLength (LLL.rebase G (reduce G)) ⟨m, lt⟩ := by
    induction m with
    | zero => simp [first]
    | succ m ih =>
      have next := not_lt.1 fun h => hG.isReduced ⟨m, Nat.lt_of_succ_lt lt⟩ ⟨m + 1, lt⟩ ⟨rfl, h⟩
      rw [pow_succ]
      linarith [ih (by omega)]
  refine le_trans ?_ (chain k k.2)
  rw [← show sqLength _ first = normSq G (ofInt (reduce G first)) from hR.sqLength_first rfl]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) k.2.le) (hR.sqLength_pos _).le

/-- **The guarantee of LLL:** every Gram–Schmidt length is at least `(2/3) ^ (n/2) λ₁`. -/
theorem le_sqLength_reduce (k : Fin n) :
    ∃ y : Fin n → ℤ, y ≠ 0 ∧ (2 / 3) ^ n * normSq G (ofInt y) ≤ sqLength (LLL.rebase G (reduce G)) k :=
  ⟨_, fun zero => hG.isUnit_det_reduce.ne_zero (det_eq_zero_of_row_eq_zero _ (congrFun zero)),
    hG.first_le_sqLength_reduce k⟩

/-! ## The numbers stay short -/

theorem normSq_nonneg (x : Fin n → ℚ) : 0 ≤ normSq G x := hG.posSemidef.dotProduct_mulVec_nonneg x

/-- A short vector has small coordinates. -/
theorem abs_le_normSq (x : Fin n → ℚ) (j : Fin n) : |x j| ≤ normSq G x + normSq G (G⁻¹ j) := by
  have unit : IsUnit G.det := (isUnit_iff_isUnit_det G).1 hG.isUnit
  have row : G⁻¹ j ᵥ* G = (1 : RatMatrix n) j := congrFun (nonsing_inv_mul G unit) j
  have left : G⁻¹ j ⬝ᵥ G *ᵥ x = x j := by
    rw [dotProduct_mulVec, row]
    simp [dotProduct, Matrix.one_apply]
  have right : x ⬝ᵥ G *ᵥ G⁻¹ j = x j := by rw [dotProduct_mulVec, ← mulVec_transpose, hG.symm, dotProduct_comm, left]
  have sum := hG.normSq_nonneg (x + G⁻¹ j)
  have difference := hG.normSq_nonneg (x - G⁻¹ j)
  simp only [normSq, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, left,
    right] at sum difference ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem normSq_exchange_le {t : ℕ} (inv : Invariant G t U) (i j k : Fin n) :
    normSq G (ofInt ((exchange (LLL.rebase G U) i j * U) k)) ≤ lengthBound G := by
  have hU := hG.rebase inv.unimodular
  refine le_of_eq_of_le (congrFun₂ (rebase_mul (G := G) (T := exchange (LLL.rebase G U) i j) (U := U)) k k) <|
    (hU.normSq_sizeReduce_le (Equiv.swap i j k)).trans
      (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc sqLength (LLL.rebase G U) l
      ≤ denominator G ^ n * minor (LLL.rebase G U) l * sqLength (LLL.rebase G U) l :=
        le_mul_of_one_le_left (hU.sqLength_pos l).le (hG.one_le_minor inv.unimodular l.2.le)
    _ ≤ denominator G ^ n * minor G (l + 1) := by
        rw [mul_assoc, ← hU.minor_succ]
        exact mul_le_mul_of_nonneg_left (inv.minor_le _ l.2) (by positivity)

/-- All through the algorithm, the coordinates of the basis have a bound that is computed from the input. -/
theorem abs_iterate_le (t : ℕ) (k l : Fin n) :
    |((step G)^[t] 1 k l : ℚ)| ≤ max 1 (lengthBound G + normSq G (G⁻¹ l)) := by
  induction t with
  | zero => exact le_max_of_le_left (by by_cases h : k = l <;> simp [Matrix.one_apply, h])
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨-, eq⟩ | ⟨i, j, -, eq⟩ := step_cases G ((step G)^[t] 1) <;> rw [eq]
    · exact ih
    · exact le_max_of_le_right ((hG.abs_le_normSq (ofInt _) l).trans
        (add_le_add (hG.normSq_exchange_le (hG.invariant t) i j k) le_rfl))

end IsGram
end LatticeGap.LLL
