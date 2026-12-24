import Mathlib
/-! Vanishing orders v_i = m+s-1-2i of Hasse-jet combinations. -/
open Finset
namespace VanishingOrders
variable {F : Type*} [Field F]

/-- Hasse derivative of a power series: T^e ↦ C(e,j) T^(e-j). -/
noncomputable def hasse (j : ℕ) (g : PowerSeries F) : PowerSeries F :=
  PowerSeries.mk fun n => ((n + j).choose j : F) * PowerSeries.coeff (n + j) g

/-- agrees with Polynomial.hasseDeriv on polynomials. -/
theorem hasse_coe (j : ℕ) (g : Polynomial F) :
    hasse j (g : PowerSeries F) = (Polynomial.hasseDeriv j g : Polynomial F) := by
  ext n
  simp [hasse, Polynomial.hasseDeriv_coeff]

/-- binomial expansion step: constants c with c_i = 1 and
∑_{i≤j<s} c_j C(e,j) = 0 for m ≤ e ≤ m+s-2-i. -/
theorem exists_coeffs (m s i : ℕ) (him : i < m) (his : i < s)
    (hch : ∀ n : ℕ, 0 < n → n ≤ m + s - 2 → (n : F) ≠ 0) :
    ∃ c : ℕ → F, c i = 1 ∧ ∀ e, m ≤ e → e < m + s - 1 - i →
      ∑ j ∈ Ico i s, c j * (e.choose j : F) = 0 := by
  classical
  set S : Finset ℕ := range i ∪ Ico m (m + s - 1 - i) with hS
  set P : Polynomial F := ∏ a ∈ S, (Polynomial.X - Polynomial.C (a : F)) with hP
  have hdeg : P.natDegree < s := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    have : #S ≤ _ := card_union_le (range i) (Ico m (m + s - 1 - i))
    simp only [card_range, Nat.card_Ico] at this
    omega
  have hzero : ∀ a ∈ S, P.eval (a : F) = 0 := by
    intro a ha
    rw [hP, Polynomial.eval_prod]
    exact prod_eq_zero ha (by simp)
  have hi : P.eval (i : F) ≠ 0 := by
    rw [hP, Polynomial.eval_prod, prod_ne_zero_iff]
    intro a ha
    simp only [hS, mem_union, mem_range, mem_Ico] at ha
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rcases ha with h | h
    · have := hch (i - a) (by omega) (by omega)
      rwa [Nat.cast_sub h.le] at this
    · have := hch (a - i) (by omega) (by omega)
      rw [Nat.cast_sub (by omega)] at this
      intro h0; apply this; linear_combination -h0
  set D : ℕ → F := fun j => (fwdDiff (1 : F))^[j] P.eval 0 with hD
  have hlow : ∀ j ≤ i, D j = if j = i then P.eval (i : F) else 0 := by
    intro j hj
    simp only [hD, fwdDiff_iter_eq_sum_shift, zero_add, nsmul_eq_mul, mul_one]
    rw [sum_range_succ, sum_eq_zero]
    · split_ifs with h
      · simp [h]
      · rw [hzero j (by simp [hS]; omega)]; simp
    · intro k hk
      rw [mem_range] at hk
      rw [hzero k (by simp [hS]; omega)]; simp
  have hhigh : ∀ j, s ≤ j → D j = 0 := by
    intro j hj
    simp only [hD]
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]; rfl
  refine ⟨fun j => D j / P.eval (i : F), by simp [hlow i le_rfl, hi], ?_⟩
  intro e h1 h2
  have he := shift_eq_sum_fwdDiff_iter (1 : F) P.eval e 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at he
  rw [hzero e (by simp [hS]; omega)] at he
  have : ∑ j ∈ Ico i s, D j * (e.choose j : F) = ∑ k ∈ range (e + 1), (e.choose k : F) * D k := by
    rw [sum_subset (s₂ := range (e + s + 1)), sum_subset (s₁ := range (e + 1)) (s₂ := range (e + s + 1))]
    · exact sum_congr rfl fun _ _ => mul_comm _ _
    · intro x; simp; omega
    · intro x _ hx
      rw [Nat.choose_eq_zero_of_lt (by simpa using hx)]; simp
    · intro x; simp; omega
    · intro x _ hx
      simp only [mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hx | hx
      · rw [hlow x hx.le, ite_eq_right hx.ne]; simp
      · rw [hhigh x hx]; simp
  have h3 : ∑ j ∈ Ico i s, D j * (e.choose j : F) = 0 := by rw [this]; exact he.symm
  calc _ = (∑ j ∈ Ico i s, D j * (e.choose j : F)) / P.eval (i : F) := by
        rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h3, zero_div]

/-- **Vanishing orders.** i < min(m,s), 1..m+s-2 nonzero in F. There are c_j (i ≤ j < s, c_i = 1) with
T^(m+s-1-2i) ∣ ∑_j c_j T^(j-i) g^[j] for every g ∈ T^m F[[T]]. -/
theorem vanishing_orders (m s i : ℕ) (him : i < m) (his : i < s)
    (hch : ∀ n : ℕ, 0 < n → n ≤ m + s - 2 → (n : F) ≠ 0) :
    ∃ c : ℕ → F, c i = 1 ∧ ∀ g : PowerSeries F, PowerSeries.X ^ m ∣ g →
      PowerSeries.X ^ (m + s - 1 - 2 * i) ∣
        ∑ j ∈ Ico i s, PowerSeries.C (c j) * (PowerSeries.X ^ (j - i) * hasse j g) := by
  obtain ⟨c, hc1, hc⟩ := exists_coeffs m s i him his hch
  refine ⟨c, hc1, fun g hg => ?_⟩
  rw [PowerSeries.X_pow_dvd_iff] at hg ⊢
  intro n hn
  have : PowerSeries.coeff n
      (∑ j ∈ Ico i s, PowerSeries.C (c j) * (PowerSeries.X ^ (j - i) * hasse j g))
      = (∑ j ∈ Ico i s, c j * ((n + i).choose j : F)) * PowerSeries.coeff (n + i) g := by
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · have : n - (j - i) + j = n + i := by omega
      simp only [hasse, PowerSeries.coeff_mk, this]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [this]
  by_cases h : n + i < m
  · rw [hg _ h, mul_zero]
  · rw [hc _ (by omega) (by omega), zero_mul]

/-- The same over F_p (or any field of characteristic p) with m+s-2 < p. -/
theorem hasse_vanish_charP (p : ℕ) [CharP F p] (m s i : ℕ) (him : i < m) (his : i < s)
    (hp : m + s - 2 < p) :
    ∃ c : ℕ → F, c i = 1 ∧ ∀ g : PowerSeries F, PowerSeries.X ^ m ∣ g →
      PowerSeries.X ^ (m + s - 1 - 2 * i) ∣
        ∑ j ∈ Ico i s, PowerSeries.C (c j) * (PowerSeries.X ^ (j - i) * hasse j g) :=
  vanishing_orders m s i him his fun n h0 h1 h => by
    rw [CharP.cast_eq_zero_iff F p] at h
    have := Nat.le_of_dvd h0 h
    omega

/-- non-vacuity at the parameters p = 65521, m = 48, s = 150, i = 10 (order 177 > m - i = 38). -/
example : haveI : Fact (Nat.Prime 65521) := ⟨by norm_num⟩
    ∃ c : ℕ → ZMod 65521, c 10 = 1 ∧ ∀ g : PowerSeries (ZMod 65521), PowerSeries.X ^ 48 ∣ g →
      PowerSeries.X ^ 177 ∣
        ∑ j ∈ Ico 10 150, PowerSeries.C (c j) * (PowerSeries.X ^ (j - 10) * hasse j g) :=
  haveI : Fact (Nat.Prime 65521) := ⟨by norm_num⟩
  hasse_vanish_charP 65521 48 150 10 (by norm_num) (by norm_num) (by norm_num)

/-- the characteristic hypothesis cannot be dropped: over F_2, m = s = 2, i = 0 (m+s-2 = p),
no c works (g = T^2 has g^[1] = 0). -/
example : ¬ ∃ c : ℕ → ZMod 2, c 0 = 1 ∧ ∀ g : PowerSeries (ZMod 2), PowerSeries.X ^ 2 ∣ g →
      PowerSeries.X ^ 3 ∣
        ∑ j ∈ Ico 0 2, PowerSeries.C (c j) * (PowerSeries.X ^ (j - 0) * hasse j g) := by
  rintro ⟨c, h0, h⟩
  have := PowerSeries.X_pow_dvd_iff.1 (h _ dvd_rfl) 2 (by norm_num)
  simp [sum_range_succ, h0, hasse, PowerSeries.coeff_X_pow, PowerSeries.coeff_succ_X_mul] at this
  have h2 : (1 + 1 : ZMod 2) = 0 := rfl
  rw [h2] at this
  simp at this

#print axioms hasse_vanish_charP
#print axioms hasse_coe
end VanishingOrders
