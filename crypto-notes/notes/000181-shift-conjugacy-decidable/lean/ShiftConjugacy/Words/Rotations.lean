import ShiftConjugacy.Words.Weights
import ShiftConjugacy.Words.RelativeGroups.Symbols
import ShiftConjugacy.PolynomialGraphs.Linearization
/-!
# Closed words, rotations and exchanges

A word over 𝒮 is closed if its value tends to I. The four letters w_ij(a, b) of (9.5), called `transfer`, carry a loop
ab from one vertex to another. Their value depends only on ab, so carrying a loop over by one factorization and back by
another is a closed word. It rotates the orbit, and modulo t^k it is the commutator κ_k.
-/
namespace ShiftConjugacy
open PowerSeries Matrix WordGroups
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j l : ι} {d : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {a b v : R}

theorem inEL_transfer (h : i ≠ j) : InEL (transfer i j a b v) := by unfold transfer; in_EL

theorem map_transfer (f : R →+* R') : (transfer i j a b v).map f = transfer i j (f a) (f b) (f v) := by
  simp only [transfer, Matrix.map_mul, letter_map, map_neg, map_mul]

/-- The value of w_ij(a, b) depends only on ab. -/
theorem transfer_eq_diagonal (h : i ≠ j) (hv : (1 - a * b) * v = 1) :
    transfer i j a b v = diagonal fun k => if k = i then v else if k = j then 1 - a * b else 1 := by
  refine Matrix.ext fun k m => ?_
  simp only [transfer, Matrix.mul_assoc, letter_mul_apply, letter_apply, diagonal_apply, h, h.symm, ite_true, ite_false,
    true_and, false_and]
  grind

end

variable [Radius] {P Q : Matrix ι ι 𝒮}

/-- The value of a closed word: an element of 𝒦. -/
structure Closed (P : Matrix ι ι 𝒮) : Prop where
  word : InEL P
  lim : P.map 𝒮.lim = 1

theorem Closed.one : Closed (1 : Matrix ι ι 𝒮) := ⟨.one, map_one_matrix _⟩

theorem Closed.mul (hP : Closed P) (hQ : Closed Q) : Closed (P * Q) :=
  ⟨hP.word.mul hQ.word, by rw [Matrix.map_mul, hP.lim, hQ.lim, mul_one]⟩

theorem Closed.inv (h : Closed P) : Closed P⁻¹ := ⟨h.word.inv, by rw [map_inv_word _ h.word, h.lim, inv_one]⟩

theorem Closed.pow (h : Closed P) (n : ℕ) : Closed (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- A closed word is congruent to I modulo every power of t. -/
theorem Closed.map_mod (h : Closed P) (k : ℕ) : P.map (𝒮.mod k) = 1 := by
  rw [← map_one_matrix (𝒮.mod k)]
  refine Matrix.ext fun i j => sub_eq_zero.1 ?_
  have same : 𝒮.lim (P i j) = 𝒮.lim ((1 : Matrix ι ι 𝒮) i j) := congrFun₂ (h.lim.trans (map_one_matrix 𝒮.lim).symm) i j
  rw [Matrix.map_apply, Matrix.map_apply, ← map_sub, 𝒮.mod_eq_zero, map_sub, same, sub_self]
  exact dvd_zero _

/-- A sequence of polynomials that tends to 1 / (1 - t^d). -/
def 𝒮.star (d : ℕ) : 𝒮 := Classical.epsilon fun v => 𝒮.lim v = geomSeries (X ^ d)

theorem 𝒮.lim_star (hd : 1 ≤ d) : 𝒮.lim (𝒮.star d) = geomSeries (X ^ d) :=
  Classical.epsilon_spec (𝒮.exists_lift ((normLE_X_pow d).geomSeries (const_of_dvd dvd_rfl hd)
    (pow_lt_one₀ Radius.pos.le Radius.lt_one (by omega))).mem)

theorem 𝒮.mul_lim_star (hd : 1 ≤ d) : (1 - X ^ d) * 𝒮.lim (𝒮.star d) = 1 := by
  rw [𝒮.lim_star hd, mul_geomSeries (const_of_dvd dvd_rfl hd)]

/-- w_ij[d] carries a loop of length `d` from place `i` to place `j`. -/
def carry (i j : ι) (d : ℕ) : Matrix ι ι 𝒮 := transfer i j 1 (𝒮.t ^ d) (𝒮.star d)

/-- γ_d, the word (9.7), carries the loop over with its starting point advanced by one step, and then carries it
back. -/
def rotation (i j : ι) (d : ℕ) : Matrix ι ι 𝒮 := (carry i j d)⁻¹ * transfer i j 𝒮.t (𝒮.t ^ (d - 1)) (𝒮.star d)

/-- The loops at `i` and `j` change places by way of `l`. -/
def exchange (i j l : ι) (d : ℕ) : Matrix ι ι 𝒮 := carry l j d * carry j i d * carry i l d

theorem closed_rotation (hij : i ≠ j) (hd : 1 ≤ d) : Closed (rotation i j d) := by
  have w : InEL (carry i j d) := inEL_transfer hij
  have e : (X * X ^ (d - 1) : Series) = X ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have same : (transfer i j 𝒮.t (𝒮.t ^ (d - 1)) (𝒮.star d)).map 𝒮.lim = (carry i j d).map 𝒮.lim := by
    simp only [carry, map_transfer, map_pow, map_one, 𝒮.lim_t]
    rw [transfer_eq_diagonal hij (by rw [e, 𝒮.mul_lim_star hd]),
      transfer_eq_diagonal hij (by rw [one_mul, 𝒮.mul_lim_star hd]), e, one_mul]
  exact ⟨w.inv.mul (inEL_transfer hij),
    by rw [rotation, Matrix.map_mul, same, ← Matrix.map_mul, w.inv_mul, map_one_matrix]⟩

/-- **Modulo EL(t^(k+1)), the rotation γ_(k+1) is the commutator κ_(k+1) = [e_ij(t), e_ji(t^k)].** -/
theorem rotation_eq_symbol {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G} {k : ℕ} (hφ : WordHom φ)
    (hk : Kills φ (𝒮.mod (k + 1) · = 0)) (hij : i ≠ j) : φ (rotation i j (k + 1)) = symbol φ i j 𝒮.t (𝒮.t ^ k) := by
  have hji := hij.symm
  -- The factor 1 / (1 - t^(k+1)) is congruent to 1, so each half of the trip is a commutator.
  have drop (a : 𝒮) : 𝒮.mod (k + 1) (a * 𝒮.star (k + 1) - a) = 0 :=
    𝒮.mod_eq_zero.2 ⟨𝒮.lim a * 𝒮.lim (𝒮.star (k + 1)), by
      rw [map_sub, map_mul]; linear_combination 𝒮.lim a * 𝒮.mul_lim_star (Nat.le_add_left 1 k)⟩
  have four (a b : 𝒮) : φ (transfer i j a b (𝒮.star (k + 1))) = symbol φ i j a b := by
    rw [transfer, hφ.mul (by in_EL) (by in_EL), hφ.mul (by in_EL) (by in_EL), hφ.mul (by in_EL) (by in_EL),
      hφ.neg hij, hφ.neg hji, hφ.congr hk hij (drop a), hφ.congr hk hji (drop b)]
    rfl
  rw [rotation, carry, hφ.mul (inEL_transfer hij).inv (inEL_transfer hij), hφ.inv (inEL_transfer hij), four, four,
    symbol_eq_one (b := 𝒮.t ^ (k + 1)) hk hij (.inr (𝒮.mod_eq_zero.2 (by simp))), inv_one, one_mul, Nat.add_sub_cancel]

end
end ShiftConjugacy
