import Tanner.Definitions

/-!
# Truncated polynomials

An element of `F[z] / (z ^ (m + 1))` is given by its coefficients at `1, z, …, z ^ m`, which multiply like those of a
polynomial. Both the hypergraphs of large girth and the group of the appendices consist of matrices over this ring.
-/

noncomputable section

namespace Tanner.Truncated
open Finset Polynomial

variable {F : Type} [Field F] {m n : ℕ} {x y : Truncated F m}

/-- The coefficient of `z ^ n`. It is `0` for `n > m`. -/
def coeff (n : ℕ) : Truncated F m →ₗ[F] F := (lcoeff F n).comp (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1)))

theorem coeff_mk (hn : n ≤ m) (p : F[X]) : coeff n (AdjoinRoot.mk _ p : Truncated F m) = p.coeff n := by
  have dvd : X ^ (m + 1) ∣ p %ₘ X ^ (m + 1) - p :=
    AdjoinRoot.mk_eq_mk.1 (AdjoinRoot.mk_leftInverse (monic_X_pow (m + 1)) (AdjoinRoot.mk _ p))
  have := X_pow_dvd_iff.1 dvd n (by omega)
  rwa [coeff_sub, sub_eq_zero] at this

theorem coeff_of_lt (hn : m < n) (x : Truncated F m) : coeff n x = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt p (monic_X_pow (m + 1))).trans_le ?_)
  rw [degree_X_pow]
  exact_mod_cast hn

theorem ext (h : ∀ n ≤ m, coeff n x = coeff n y) : x = y := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
  refine AdjoinRoot.mk_eq_mk.2 (X_pow_dvd_iff.2 fun n hn => ?_)
  have hn : n ≤ m := by omega
  rw [coeff_sub, ← coeff_mk hn, ← coeff_mk hn, h n hn, sub_self]

theorem coeff_mul (hn : n ≤ m) (x y : Truncated F m) :
    coeff n (x * y) = ∑ i ∈ range (n + 1), coeff i x * coeff (n - i) y := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [← map_mul, coeff_mk hn, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [coeff_mk (by omega), coeff_mk (by omega)]

theorem coeff_zero_mul (x y : Truncated F m) : coeff 0 (x * y) = coeff 0 x * coeff 0 y := by
  simp [coeff_mul]

theorem z_pow (k : ℕ) : (z : Truncated F m) ^ k = AdjoinRoot.mk _ (X ^ k) := (map_pow (AdjoinRoot.mk _) X k).symm

theorem coeff_z_pow (hn : n ≤ m) (k : ℕ) : coeff n (z ^ k : Truncated F m) = if n = k then 1 else 0 := by
  rw [z_pow, coeff_mk hn, coeff_X_pow]

theorem coeff_one (n : ℕ) : coeff n (1 : Truncated F m) = if n = 0 then 1 else 0 := by
  obtain hn | hn := Nat.lt_or_ge m n
  · rw [coeff_of_lt hn, ite_eq_right (by omega)]
  · rw [← pow_zero z, coeff_z_pow hn]

/-- The truncated polynomial with the coefficients `c 0, …, c m`. -/
def ofCoeffs (m : ℕ) (c : ℕ → F) : Truncated F m := ∑ k ∈ range (m + 1), c k • z ^ k

theorem coeff_ofCoeffs (hn : n ≤ m) (c : ℕ → F) : coeff n (ofCoeffs m c) = c n := by
  simp [ofCoeffs, coeff_z_pow hn, Nat.lt_succ_of_le hn]

theorem z_pow_dvd_iff {k : ℕ} : z ^ k ∣ x ↔ ∀ n < k, coeff n x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ n hn
    obtain hm | hm := Nat.lt_or_ge m n
    · exact coeff_of_lt hm _
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [z_pow, ← map_mul, coeff_mk hm, X_pow_dvd_iff.1 (dvd_mul_right _ p) n hn]
  · intro h
    rw [z_pow, ← AdjoinRoot.mk_leftInverse (monic_X_pow (m + 1)) x]
    exact _root_.map_dvd _ (X_pow_dvd_iff.2 h)

/-- An element with constant term `1` differs from `1` by a nilpotent, so it is invertible. -/
theorem isUnit_of_coeff_zero_eq_one (h : coeff 0 x = 1) : IsUnit x := by
  have nilpotent : (1 - x) ^ (m + 1) = 0 := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [coeff_mk m.zero_le] at h
    rw [← map_one (AdjoinRoot.mk _), ← map_sub, ← map_pow, AdjoinRoot.mk_eq_zero]
    exact pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp [h])) _
  simpa using IsNilpotent.isUnit_one_sub ⟨_, nilpotent⟩

end Tanner.Truncated
