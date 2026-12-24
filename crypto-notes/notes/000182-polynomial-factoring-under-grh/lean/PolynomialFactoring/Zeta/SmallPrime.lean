import PolynomialFactoring.Zeta.Comparison
import PolynomialFactoring.Zeta.Roots

/-!
# A small prime modulo which `p` is not a power

If `p` is an `r`th power modulo `l`, then `Xʳ - p` has as many roots modulo `l` as `Xʳ - 1`. But the first polynomial is
irreducible and the second has two factors, so on average the first has one root and the second has two. By hypothesis
the small primes are enough to show the difference. This is a case of the effective Chebotarev theorem of Lagarias and
Odlyzko.
-/

namespace PolynomialFactoring

open Polynomial

variable {p r l : ℕ}

theorem log_mul_le (hp : p ≠ 0) (hr : r ≠ 0) : Real.log (r * p : ℕ) ≤ r + Nat.log 2 p := by
  have first := Real.log_le_sub_one_of_pos (x := r) (by positivity)
  have second := Real.log_le_log (x := p) (by positivity) (Nat.cast_le.2 (Nat.lt_pow_succ_log_self one_lt_two p).le)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_succ, Nat.cast_two] at second
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  nlinarith [Real.log_two_lt_d9, (Nat.log 2 p).cast_nonneg (α := ℝ)]

/-- The field of an irreducible factor of `Xʳ - 1` or of `Xʳ - p`. -/
theorem exists_radicalField {f : ℤ[X]} {a : ℕ} (hp : p ≠ 0) (hr : 2 ≤ r) (ha : a ∣ p) (monic : f.Monic)
    (irreducible : Irreducible (f.map (algebraMap ℤ ℚ))) (dvd : f ∣ X ^ r - C (a : ℤ)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), fieldSize K ≤ (r + Nat.log 2 p) ^ 3 ∧
      ∀ l, l.Prime → ¬ l ∣ r * p → idealCount K l = {x : ZMod l | aeval x f = 0}.ncard := by
  have pos : 0 < r := by omega
  have mem : ((r * p : ℕ) : ℤ[X]) ∈ Ideal.span {f, derivative f} := by
    obtain ⟨b, rfl⟩ := ha
    obtain ⟨g, eq⟩ := dvd
    have derived : (r : ℤ[X]) * X ^ (r - 1) = derivative f * g + f * derivative g := by
      simpa [derivative_X_pow] using congrArg derivative eq
    rw [← pow_sub_one_mul pos.ne', C_eq_natCast] at eq
    refine Ideal.mem_span_pair.2 ⟨(b : ℤ[X]) * (X * derivative g - (r : ℤ[X]) * g), (b : ℤ[X]) * X * g, ?_⟩
    push_cast
    linear_combination (b * r : ℤ[X]) * eq - (b : ℤ[X]) * X * derived
  obtain ⟨K, _, _, size, count⟩ := exists_numberField monic irreducible (by positivity) mem
  have degree : f.natDegree ≤ r := (natDegree_le_of_dvd dvd (X_pow_sub_C_ne_zero pos _)).trans natDegree_X_pow_sub_C.le
  have two : (2 : ℝ) ≤ r + Nat.log 2 p := mod_cast Nat.le_add_right_of_le hr
  have := Real.log_natCast_nonneg (r * p)
  refine ⟨K, _, ‹_›, size.trans ?_, count⟩
  calc _ ≤ (r + Nat.log 2 p : ℝ) * (1 + (r + Nat.log 2 p)) + 1 := by
        gcongr
        exacts [mod_cast Nat.le_add_right_of_le degree, log_mul_le hp pos.ne']
    _ ≤ _ := by
        generalize (r + Nat.log 2 p : ℝ) = S at two
        nlinarith [mul_nonneg (sub_nonneg.2 two) (sq_nonneg S)]

theorem irreducible_X_pow_sub_prime (hp : p.Prime) (hr : r.Prime) : Irreducible (X ^ r - C (p : ℚ)) :=
  X_pow_sub_C_irreducible_of_prime hr fun x eq => by
    have := Fact.mk hp
    have one : r * padicValRat p x = 1 := by rw [← padicValRat.pow, eq, padicValRat.self hp.one_lt]
    exact hr.not_dvd_one (Int.natCast_dvd_natCast.1 (Dvd.intro _ one))

/-- The `r`th roots of a nonzero `r`th power correspond to the roots of unity, which are the primitive ones and `1`. -/
theorem ncard_roots_pow {F : Type} [Field F] [Finite F] (hr : r.Prime) (ne : (r : F) ≠ 0) {y : F} (hy : y ≠ 0) :
    {x | x ^ r = y ^ r}.ncard = {x : F | aeval x (cyclotomic r ℤ) = 0}.ncard + 1 := by
  have := Fact.mk hr
  rw [← Set.ncard_insert_of_notMem (a := 1) (by simpa [cyclotomic_prime]),
    ← Set.ncard_preimage_of_injective_subset_range (mul_right_injective₀ hy) fun x _ => mul_left_surjective₀ hy x]
  congr 1
  ext x
  have unity : x ^ r = 1 ↔ x = 1 ∨ ∑ i ∈ Finset.range r, x ^ i = 0 := by
    rw [← sub_eq_zero, ← mul_geom_sum, mul_eq_zero, sub_eq_zero]
  simpa [mul_pow, hy, cyclotomic_prime] using unity

/-- **All that is used of the hypothesis.** A prime `p` fails to be an `r`th power modulo some prime
that is polynomial in `r` and `log p`. -/
theorem ZeroFreeHalfPlane.exists_small_prime (free : ZeroFreeHalfPlane) : ∃ c : ℕ, ∀ p r : ℕ, p.Prime → r.Prime →
    ∃ l ≤ (r + Nat.log 2 p) ^ c, l.Prime ∧ ∀ x : ZMod l, x ^ r ≠ p := by
  obtain ⟨c, differ⟩ := free.exists_prime_idealCount_ne
  refine ⟨3 * c, fun p r hp hr => ?_⟩
  obtain ⟨K, _, _, sizeK, countK⟩ := exists_radicalField hp.ne_zero hr.two_le dvd_rfl
    (monic_X_pow_sub_C (p : ℤ) hr.ne_zero) (by simpa using irreducible_X_pow_sub_prime hp hr) dvd_rfl
  obtain ⟨L, _, _, sizeL, countL⟩ := exists_radicalField hp.ne_zero hr.two_le (one_dvd p) (cyclotomic.monic r ℤ)
    (by simpa using cyclotomic.irreducible_rat hr.pos) (by simpa using cyclotomic.dvd_X_pow_sub_one r ℤ)
  obtain ⟨M, _, _, sizeM, countM⟩ := exists_radicalField hp.ne_zero hr.two_le (one_dvd p) (monic_X_sub_C 1)
    (by simpa using irreducible_X_sub_C (1 : ℚ)) (by simpa using sub_one_dvd_pow_sub_one (X : ℤ[X]) r)
  obtain ⟨l, prime, good, small, ne⟩ := differ K L M (r * p) _ (mul_ne_zero hr.ne_zero hp.ne_zero)
    ((log_mul_le hp.ne_zero hr.ne_zero).trans (le_self_pow₀ (mod_cast Nat.le_add_right_of_le hr.one_le) three_ne_zero))
    sizeK sizeL sizeM
  refine ⟨l, by rw [pow_mul]; exact_mod_cast small, prime, fun y power => ne ?_⟩
  have := Fact.mk prime
  obtain ⟨r_ne, p_ne⟩ : (r : ZMod l) ≠ 0 ∧ (p : ZMod l) ≠ 0 := by
    rwa [← mul_ne_zero_iff, ← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
  rw [countK l prime good, countL l prime good, countM l prime good]
  simpa [sub_eq_zero, power] using ncard_roots_pow hr r_ne (ne_zero_pow hr.ne_zero (power.trans_ne p_ne))

end PolynomialFactoring
