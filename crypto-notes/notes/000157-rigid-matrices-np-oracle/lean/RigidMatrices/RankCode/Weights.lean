import Shared.Algebra.Polynomial.Lagrange

/-!
# Reading coefficients from values

The tests of the rank-metric code multiply by Vandermonde matrices whose rows and columns are scaled. These take the
place of the Fourier matrix and its inverse.
-/

noncomputable section

namespace RigidMatrices.RankCode

open Finset Polynomial

variable {L : Type} [Field L] {ω : L} {S S' m : ℕ} {μ : ℕ → L}

/-- Each coefficient of a polynomial is a weighted sum of its values. -/
theorem exists_weights {ι : Type} (U : Finset ι) (x : ι → L) (distinct : Set.InjOn x U) (m : ℕ) :
    ∃ μ : ι → L, ∀ i < #U, ∑ u ∈ U, μ u * x u ^ i = if i = m then 1 else 0 := by
  classical
  refine ⟨fun u => (Lagrange.basis U x u).coeff m, fun i hi => ?_⟩
  have := Lagrange.coeff_eq_sum_basis (f := (X ^ i : L[X])) distinct (by rw [degree_X_pow]; exact_mod_cast hi) m
  simpa [coeff_X_pow, mul_comm, eq_comm] using this

/-- The first `S` powers of `ω` are distinct. -/
def DistinctPowers (ω : L) (S : ℕ) : Prop := ∀ i < S, ∀ j < S, ω ^ i = ω ^ j → i = j

/-- So are the first `S / D` powers of `ω ^ D`. -/
theorem DistinctPowers.injOn (h : DistinctPowers ω S) {D : ℕ} (pos : 0 < D) (le : D * S' ≤ S) :
    Set.InjOn (fun u => ω ^ (D * u)) (range S' : Finset ℕ) := fun _ hu _ hv e =>
  Nat.eq_of_mul_eq_mul_left pos <| h _ ((Nat.mul_lt_mul_of_pos_left (mem_range.1 hu) pos).trans_le le) _
    ((Nat.mul_lt_mul_of_pos_left (mem_range.1 hv) pos).trans_le le) e

/-- On the points `ω ^ u`, the weights `μ` read off coefficient `m` of a polynomial of degree at most `m`. -/
def Detects (ω : L) (S m : ℕ) (μ : ℕ → L) : Prop := ∀ i ≤ m, ∑ u ∈ range S, μ u * ω ^ (u * i) = if i = m then 1 else 0

/-- There are such weights on the first `m + 1` multiples of `D`. -/
theorem DistinctPowers.exists_detects (h : DistinctPowers ω S) {D : ℕ} (pos : 0 < D) (le : D * (m + 1) ≤ S) :
    ∃ μ, Detects ω S m μ ∧ ∀ u, μ u ≠ 0 → D ∣ u ∧ u ≤ D * m := by
  obtain ⟨μ, hμ⟩ := exists_weights (range (m + 1)) _ (h.injOn pos le) m
  refine ⟨fun u => ∑ w ∈ range (m + 1), if D * w = u then μ w else 0, fun i hi => ?_, fun u ne => ?_⟩
  · rw [← hμ i (by rw [card_range]; omega)]
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w hw => ?_
    rw [sum_ite_eq, ite_eq_left (mem_range.2 ((Nat.mul_lt_mul_of_pos_left (mem_range.1 hw) pos).trans_le le)), pow_mul]
  · obtain ⟨w, hw, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain rfl : D * w = u := not_not.1 fun h => ne (ite_eq_right h)
    exact ⟨⟨w, rfl⟩, Nat.mul_le_mul_left D (Nat.le_of_lt_succ (mem_range.1 hw))⟩

/-- The matrix of the powers `η ^ (u v)`, with its rows scaled by `p` and its columns by `q`. -/
def scaledVandermonde (η : L) (p q : ℕ → L) : Matrix ℕ ℕ L := .of fun u v => p u * η ^ (u * v) * q v

theorem scaledVandermonde_apply (η : L) (p q : ℕ → L) (u v : ℕ) :
    scaledVandermonde η p q u v = p u * η ^ (u * v) * q v := rfl

/-- The parity checks of the Reed–Solomon code of dimension `C`. -/
theorem Detects.low_degree (detects : Detects ω S (S - 1) μ) (powers : DistinctPowers ω S) {C : ℕ} {g : ℕ → L}
    (checks : ∀ x, x + C < S → ∑ u ∈ range S, ω ^ (x * u) * μ u * g u = 0) :
    ∃ c : ℕ → L, ∀ u < S, g u = ∑ i ∈ range C, c i * ω ^ (u * i) := by
  obtain ⟨p, degree, values⟩ := exists_mem_degreeLT_eval_eq (powers.injOn Nat.one_pos (Nat.one_mul S).le) g
  simp only [card_range, mem_range, one_mul] at degree values
  by_cases zero : p = 0
  · exact ⟨0, fun u hu => by simp [← values u hu, zero]⟩
  have lt := natDegree_lt_of_mem_degreeLT degree zero
  have low : p.natDegree < C := by
    by_contra high
    -- One of the checks would read off the leading coefficient.
    refine leadingCoeff_ne_zero.2 zero (Eq.trans ?_ (checks (S - 1 - p.natDegree) (by omega)))
    calc p.leadingCoeff
      _ = ∑ i ∈ range (p.natDegree + 1), p.coeff i * ∑ u ∈ range S, μ u * ω ^ (u * (S - 1 - p.natDegree + i)) := by
        rw [sum_range_succ, sum_eq_zero fun i hi => by
          have := mem_range.1 hi
          rw [detects _ (by omega), ite_eq_right (by omega), mul_zero]]
        rw [detects _ (by omega), ite_eq_left (by omega), zero_add, mul_one, leadingCoeff]
      _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun u hu => ?_
        rw [← values u (mem_range.1 hu), eval_eq_sum_range, mul_sum]
        exact sum_congr rfl fun i _ => by ring
  exact ⟨p.coeff, fun u hu => by simp only [← values u hu, eval_eq_sum_range' low, pow_mul]⟩

end RigidMatrices.RankCode
