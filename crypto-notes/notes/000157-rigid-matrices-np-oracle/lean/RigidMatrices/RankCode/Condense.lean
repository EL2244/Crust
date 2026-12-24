import RigidMatrices.RankCode.Words
import RigidMatrices.RankCode.Weights

/-!
# Condensing the norm form

The norm form of `D` codewords of degree `z` has degree `D z`, but its leading exponents are multiples of `D`. Two fixed
matrices keep only the exponents of this kind, and leave a matrix of order `4 z` that does not grow with `D`. That
matrix is triangular, and its outermost nonzero diagonal lists the values of a polynomial of degree less than `z`. So
its rank is high. This is Roth's argument, and for `D = 1` it gives the distance of the code.
-/

noncomputable section

namespace RigidMatrices.RankCode

open Finset Polynomial

variable {L : Type} [Field L] {ω a : L} {S D z i j : ℕ} {μ : ℕ → L} {M : Matrix ℕ ℕ L}

/-- The counterpart of the paper's map `Υ`. -/
def condense (ω : L) (S D : ℕ) (μ : ℕ → L) (M : Matrix ℕ ℕ L) : Matrix ℕ ℕ L :=
  mulBelow S (scaledVandermonde (ω ^ D) 1 μ)
    (mulBelow S M (scaledVandermonde (ω ^ D) (fun v => if v % D = 0 then 1 else 0) 1))

/-- The weights that `condense` needs, for a result of order `4 z`. -/
def Condenses (ω : L) (S D z : ℕ) (μ : ℕ → L) : Prop :=
  Detects ω S (D * (3 * z)) μ ∧ ∀ u < S, μ u = 0 ∨ u % D = 0 ∧ u + D * z ≤ S

/-- There are such weights, if the window is large enough. -/
theorem DistinctPowers.exists_condenses (powers : DistinctPowers ω S) (hD : 0 < D) (hz : 0 < z)
    (size : 5 * (D * D * z) ≤ S) : ∃ μ, Condenses ω S D z μ := by
  have h₁ : D * z ≤ D * D * z := Nat.mul_le_mul_right z (Nat.le_mul_self D)
  have h₂ : D ≤ D * z := Nat.le_mul_of_pos_right D hz
  have h₃ : D * (D * (3 * z)) = 3 * (D * D * z) := by ring
  obtain ⟨μ, detects, support⟩ := powers.exists_detects hD (m := D * (3 * z)) (by rw [Nat.mul_succ]; omega)
  refine ⟨μ, detects, fun u _ => or_iff_not_imp_left.2 fun ne => ?_⟩
  obtain ⟨dvd, le⟩ := support u ne
  exact ⟨Nat.mod_eq_zero_of_dvd dvd, by omega⟩

theorem condense_add (M M' : Matrix ℕ ℕ L) (x y : ℕ) :
    condense ω S D μ (M + M') x y = condense ω S D μ M x y + condense ω S D μ M' x y := by
  simp only [condense, mulBelow_apply, Matrix.add_apply, add_mul, sum_add_distrib, mul_add]

/-- A monomial reaches the antidiagonal `x + y + i = 3 z` only if it is `x ^ (D i) y ^ (D j)` for some `j`. -/
theorem Condenses.pauli (h : Condenses ω S D z μ) (hD : 0 < D) {p q x y : ℕ} (hp : p ≤ D * i) (hq : q < D * z)
    (le : x + y + i ≤ 3 * z) : condense ω S D μ (a • pauli ω p q) x y =
      if x + y + i = 3 * z ∧ p = D * i ∧ q % D = 0 then a * ω ^ (D * q * y) else 0 := by
  have bound : D * (x + y) + D * i ≤ D * (3 * z) := by rw [← mul_add]; exact Nat.mul_le_mul_left D le
  have top : D * (x + y) + D * i = D * (3 * z) ↔ x + y + i = 3 * z := by
    rw [← mul_add]; exact Nat.mul_right_inj hD.ne'
  calc _ = (if q % D = 0 then a * ω ^ (D * q * y) else 0) * ∑ u ∈ range S, μ u * ω ^ (u * (D * (x + y) + p)) := by
        rw [condense, mulBelow_apply, mul_sum]
        refine sum_congr rfl fun u hu => ?_
        obtain zero | ⟨dvd, room⟩ := h.2 u (mem_range.1 hu)
        · simp [scaledVandermonde_apply, zero]
        rw [mulBelow_pauli_left (by omega)]
        simp only [scaledVandermonde_apply, Pi.one_apply, show (u + q) % D = q % D by simp [Nat.add_mod u, dvd]]
        split_ifs <;> ring
    _ = _ := by
        rw [h.1 _ (by omega)]
        grind

/-- The terms before `x ^ (D i) y ^ (D j)` leave a polynomial of degree less than `j` on that antidiagonal. -/
theorem Condenses.earlier (h : Condenses ω S D z μ) (hD : 0 < D) (word : Word ω S (Before (D * z) (D * i) (D * j)) M) :
    ∃ f ∈ degreeLT L j, ∀ x y, x + y + i ≤ 3 * z →
      condense ω S D μ M x y = if x + y + i = 3 * z then f.eval (ω ^ (D * D * y)) else 0 := by
  induction word with
  | zero => exact ⟨0, zero_mem _, by simp [condense, mulBelow_apply]⟩
  | add _ _ ih ih' =>
    obtain ⟨f, hf, e⟩ := ih
    obtain ⟨f', hf', e'⟩ := ih'
    refine ⟨f + f', add_mem hf hf', fun x y le => ?_⟩
    rw [condense_add, e x y le, e' x y le]
    split_ifs <;> simp
  | congr _ same ih =>
    obtain ⟨f, hf, e⟩ := ih
    refine ⟨f, hf, fun x y le => Eq.trans ?_ (e x y le)⟩
    exact mulBelow_congr (fun _ _ => rfl) fun u hu => mulBelow_congr (same u hu) fun _ _ => rfl
  | @term a p q e =>
    have hp : p ≤ D * i := by have := e.2; omega
    by_cases kept : p = D * i ∧ q % D = 0
    · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero kept.2
      have lt : q < j := Nat.lt_of_mul_lt_mul_left (a := D) (by have := e.2; omega)
      refine ⟨monomial q a, mem_degreeLT_of_natDegree_lt ((natDegree_monomial_le a).trans_lt lt), fun x y le => ?_⟩
      rw [h.pauli hD hp e.1 le, eval_monomial]
      exact if_congr (and_iff_left kept) (by ring) rfl
    · refine ⟨0, zero_mem _, fun x y le => ?_⟩
      rw [h.pauli hD hp e.1 le, ite_eq_right fun h => kept h.2, eval_zero, ite_self]

/-- So the whole matrix leaves a polynomial of degree exactly `j` there. -/
theorem Leading.antidiagonal (lead : Leading ω S (D * z) (D * i) (D * j) a M) (ha : a ≠ 0) (h : Condenses ω S D z μ)
    (hD : 0 < D) : ∃ g : L[X], g ≠ 0 ∧ g.natDegree ≤ j ∧ ∀ x y, x + y + i ≤ 3 * z →
      condense ω S D μ M x y = if x + y + i = 3 * z then g.eval (ω ^ (D * D * y)) else 0 := by
  obtain ⟨f, low, earlier⟩ := h.earlier hD lead.rest
  rw [mem_degreeLT_iff_coeff] at low
  refine ⟨f + monomial j a, fun zero => ha (by simpa [low j le_rfl] using congrArg (coeff · j) zero),
    natDegree_le_iff_coeff_eq_zero.2 fun k hk => by simp [low k hk.le, coeff_monomial, hk.ne], fun x y le => ?_⟩
  rw [← sub_add_cancel M (a • pauli ω (D * i) (D * j)), condense_add, earlier x y le, h.pauli hD le_rfl lead.lt le]
  simp only [Nat.mul_mod_right, and_true, eval_add, eval_monomial]
  split_ifs <;> ring

/-- If a matrix vanishes above an antidiagonal, then each nonzero entry on it adds to the rank. -/
theorem card_le_rank_window {m : ℕ} {Y : Finset ℕ} (lt : m < S) (above : ∀ x y, x + y < m → M x y = 0)
    (nonzero : ∀ y ∈ Y, y ≤ m ∧ M (m - y) y ≠ 0) : #Y ≤ (window S M).rank := by
  rw [← Fintype.card_coe Y]
  refine Matrix.card_le_rank_of_triangular (fun y => ⟨m - y.1, by omega⟩)
    (fun y => ⟨y.1, (nonzero y y.2).1.trans_lt lt⟩) (fun y => y.1) (fun y => (nonzero y y.2).2) fun y y' ne entry => ?_
  have := (nonzero y y.2).1
  have : y.1 ≠ y'.1 := fun e => ne (Subtype.ext e)
  by_contra ge
  exact entry (above (m - y.1) y'.1 (by omega))

/-- **The condensed matrix has high rank**, if the leading exponents are multiples of `D`. -/
theorem Leading.rank_condense (lead : Leading ω S (D * z) (D * i) (D * j) a M) (ha : a ≠ 0) (hi : i < z) (hj : j < z)
    (h : Condenses ω S D z μ) (powers : DistinctPowers ω S) (hD : 0 < D) (size : 5 * (D * D * z) ≤ S) :
    z < (window (4 * z) (condense ω S D μ M)).rank := by
  classical
  obtain ⟨g, ne, degree, entry⟩ := lead.antidiagonal ha h hD
  have roots := card_filter_eval_comp_eq_zero_le ne
    (powers.injOn (S' := 2 * z) (Nat.mul_pos hD hD) (by rw [mul_left_comm]; omega))
  have total := card_filter_add_card_filter_not (s := range (2 * z)) fun y => g.eval (ω ^ (D * D * y)) = 0
  rw [card_range] at total
  calc z < #{y ∈ range (2 * z) | ¬g.eval (ω ^ (D * D * y)) = 0} := by omega
    _ ≤ _ := card_le_rank_window (m := 3 * z - i) (by omega)
      (fun x y _ => by rw [entry x y (by omega), ite_eq_right (by omega)]) fun y hy => by
        have := mem_range.1 (mem_filter.1 hy).1
        rw [entry _ _ (by omega), ite_eq_left (by omega)]
        exact ⟨by omega, (mem_filter.1 hy).2⟩

/-- **Rank distance.** A codeword of degree `z` that does not vanish has rank more than `z`. -/
theorem Word.rank_distance (word : Codeword ω S z M) (ne : ¬VanishesBelow S M) (powers : DistinctPowers ω S)
    (size : 5 * z ≤ S) : z < (window S M).rank := by
  obtain ⟨i, hi, j, a, ha, lead⟩ := word.exists_leading ne
  obtain ⟨μ, h⟩ := powers.exists_condenses (z := z) Nat.one_pos (by omega) (by omega)
  have high := Leading.rank_condense (M := M) (by simpa using lead) ha hi lead.lt h powers Nat.one_pos (by omega)
  have product (A B : Matrix ℕ ℕ L) : window (4 * z) (mulBelow S A (mulBelow S M B)) =
      A.submatrix (@Fin.val (4 * z)) (@Fin.val S) * (window S M * B.submatrix (@Fin.val S) (@Fin.val (4 * z))) := by
    ext x y
    simp only [window, Matrix.submatrix_apply, mulBelow_apply, Matrix.mul_apply, sum_range]
  rw [condense, product] at high
  exact high.trans_le ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _))

end RigidMatrices.RankCode
