import PolynomialFactoring.Zeta.Series

/-!
# The von Mangoldt function of a number field

It gives the weight `log N(P)` to the norm of each power of each prime ideal `P`. By unique factorization of ideals, its
Dirichlet series is `-ζ'/ζ`.
-/

noncomputable section

namespace PolynomialFactoring

open Finset Module NumberField UniqueFactorizationMonoid
open Ideal (absNorm)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {P I : Ideal (𝓞 K)} {s : ℂ}

theorem isPrimePow_absNorm (prime : Prime P) : IsPrimePow (absNorm P) := by
  have := (Ideal.isPrime_of_prime prime).isMaximal prime.ne_zero
  obtain ⟨l, m, pos, -, hl, eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  exact ⟨l, m, hl.prime, pos, eq.symm⟩

theorem finite_primePowers : {x : Ideal (𝓞 K) × ℕ | Prime x.1 ∧ absNorm x.1 ^ (x.2 + 1) = n}.Finite :=
  ((Ideal.finite_setOfPred_absNorm_le n).prod (Set.finite_le_nat n)).subset fun _ ⟨prime, eq⟩ =>
    ⟨(Nat.le_self_pow (Nat.succ_ne_zero _) _).trans eq.le,
      (Nat.le_succ _).trans ((Nat.lt_pow_self (isPrimePow_absNorm prime).one_lt).le.trans eq.le)⟩

variable (K) in
/-- The pairs `(P, m)` such that the prime power `P ^ (m + 1)` has norm `n`. -/
def primePowers (n : ℕ) : Finset (Ideal (𝓞 K) × ℕ) := (finite_primePowers (n := n)).toFinset

@[simp] theorem mem_primePowers {x : Ideal (𝓞 K) × ℕ} :
    x ∈ primePowers K n ↔ Prime x.1 ∧ absNorm x.1 ^ (x.2 + 1) = n := Set.Finite.mem_toFinset _

variable (K) in
/-- The von Mangoldt function of `K`. -/
def mangoldt (n : ℕ) : ℝ := ∑ x ∈ primePowers K n, Real.log (absNorm x.1)

theorem mangoldt_nonneg : 0 ≤ mangoldt K n := sum_nonneg fun _ _ => Real.log_natCast_nonneg _

theorem mangoldt_eq_zero (h : ¬ IsPrimePow n) : mangoldt K n = 0 :=
  sum_eq_zero fun x hx => by
    obtain ⟨prime, rfl⟩ := mem_primePowers.1 hx
    exact (h ((isPrimePow_absNorm prime).pow x.2.succ_ne_zero)).elim

/-- At a prime it counts the ideals of that norm. -/
theorem mangoldt_prime (prime : n.Prime) : mangoldt K n = idealCount K n * Real.log n := by
  have finite := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
  have count : idealCount K n = #finite.toFinset := Nat.card_eq_card_finite_toFinset finite
  have only : primePowers K n = finite.toFinset ×ˢ {0} := by
    ext ⟨P, m⟩
    have (h : absNorm P = n) : Prime P := (Ideal.irreducible_of_irreducible_absNorm (h.symm ▸ prime)).prime
    simp +contextual [prime.pow_eq_iff, this, -product_singleton]
  rw [mangoldt, only, sum_product, count, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul (by simp +contextual)

/-- The prime ideals that contribute at `n` all divide `n`, whose norm is `n ^ [K : ℚ]`. -/
theorem mangoldt_le : mangoldt K n ≤ finrank ℚ K * Real.log n := by
  classical
  obtain rfl | pos := n.eq_zero_or_pos
  · simp [mangoldt_eq_zero not_isPrimePow_zero]
  have inj : Set.InjOn Prod.fst (primePowers K n : Set (Ideal (𝓞 K) × ℕ)) := fun x hx y hy eq => by
    rw [mem_coe, mem_primePowers] at hx hy
    exact Prod.ext eq (Nat.succ_injective (Nat.pow_right_injective (isPrimePow_absNorm hx.1).two_le
      (hx.2.trans (eq ▸ hy.2.symm))))
  have divides : ∏ P ∈ (primePowers K n).image Prod.fst, P ∣ Ideal.span {(n : 𝓞 K)} := by
    refine prod_primes_dvd _ (forall_mem_image.2 fun _ hx => (mem_primePowers.1 hx).1)
      (forall_mem_image.2 fun x hx => ?_)
    rw [Ideal.dvd_span_singleton, ← (mem_primePowers.1 hx).2, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ x.1.absNorm_mem _ x.2.succ_pos
  have := map_dvd absNorm divides
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, prod_image inj, map_prod] at this
  have norm_pos (x) (hx : x ∈ primePowers K n) : (0 : ℝ) < absNorm x.1 :=
    Nat.cast_pos.2 (isPrimePow_absNorm (mem_primePowers.1 hx).1).pos
  rw [mangoldt, ← Real.log_prod fun x hx => (norm_pos x hx).ne', ← Real.log_pow]
  exact Real.log_le_log (prod_pos norm_pos) (mod_cast Nat.le_of_dvd (pow_pos pos _) this)

open Classical in
theorem log_absNorm (ne : I ≠ 0) : Real.log (absNorm I) =
    ∑ P ∈ (normalizedFactors I).toFinset, ∑ _ ∈ range ((normalizedFactors I).count P), Real.log (absNorm P) := by
  conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self ne, prod_multiset_count]
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · simp
  · simp [Ideal.absNorm_eq_zero_iff, show P ≠ ⊥ from ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hP)]

open Classical in
theorem lt_count_normalizedFactors (ne : I ≠ 0) (prime : Prime P) {m : ℕ} :
    m < (normalizedFactors I).count P ↔ P ^ (m + 1) ∣ I := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors prime.irreducible ne, normalize_eq,
    Nat.cast_le, Nat.add_one_le_iff]

/-- **Chebyshev's identity.** Both sides count the ways to take a prime power out of an ideal of norm `n`. -/
theorem sum_mangoldt_mul_idealCount (ne : n ≠ 0) :
    ∑ d ∈ n.divisorsAntidiagonal, mangoldt K d.1 * idealCount K d.2 = Real.log n * idealCount K n := by
  classical
  let ideals (n : ℕ) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset
  have mem {I n} : I ∈ ideals n ↔ absNorm I = n := Set.Finite.mem_toFinset _
  have count (a : ℝ) (n : ℕ) : a * idealCount K n = ∑ _ ∈ ideals n, a := by
    rw [sum_const, nsmul_eq_mul', ← Nat.card_eq_card_finite_toFinset]
    rfl
  have nonzero {I : Ideal (𝓞 K)} (h : absNorm I = n) : I ≠ 0 := fun zero => ne (by rw [← h, zero, map_zero])
  rw [count, sum_congr rfl fun I (h : I ∈ ideals n) => mem.1 h ▸ log_absNorm (nonzero (mem.1 h))]
  simp only [count, mangoldt, sum_sigma']
  refine sum_nbij (fun ⟨_, J, P, m⟩ => ⟨P ^ (m + 1) * J, P, m⟩) ?_ ?_ ?_ fun _ _ => rfl
  all_goals simp only [Set.InjOn, Set.SurjOn, Set.subset_def, Set.mem_image, mem_coe, mem_sigma, mem, mem_range,
    mem_primePowers, Nat.mem_divisorsAntidiagonal, Multiset.mem_toFinset]
  · rintro ⟨⟨a, b⟩, J, P, m⟩ ⟨⟨eq, -⟩, rfl : absNorm J = b, prime, rfl : absNorm P ^ (m + 1) = a⟩
    have norm : absNorm (P ^ (m + 1) * J) = n := by rwa [map_mul, map_pow]
    have lt := (lt_count_normalizedFactors (nonzero norm) prime).2 (dvd_mul_right _ J)
    exact ⟨norm, Multiset.count_pos.1 lt.pos, lt⟩
  · rintro ⟨⟨a, b⟩, J, P, m⟩ ⟨-, rfl : absNorm J = b, prime, rfl : absNorm P ^ (m + 1) = a⟩
      ⟨⟨a, b⟩, J', P', m'⟩ ⟨-, rfl : absNorm J' = b, -, rfl : absNorm P' ^ (m' + 1) = a⟩ eq
    obtain rfl : P = P' := congrArg (·.2.1) eq
    obtain rfl : m = m' := congrArg (·.2.2) eq
    obtain rfl : J = J' := mul_left_cancel₀ (pow_ne_zero (m + 1) prime.ne_zero) (congrArg (·.1) eq)
    rfl
  · rintro ⟨I, P, m⟩ ⟨norm, factor, lt⟩
    have prime : Prime P := prime_of_normalized_factor _ factor
    obtain ⟨J, rfl⟩ : P ^ (m + 1) ∣ I := (lt_count_normalizedFactors (nonzero norm) prime).1 lt
    exact ⟨⟨(absNorm P ^ (m + 1), absNorm J), J, P, m⟩, ⟨⟨by simpa using norm, ne⟩, rfl, prime, rfl⟩, rfl⟩

theorem abscissa_mangoldt_lt (hs : 1 < s.re) : LSeries.abscissaOfAbsConv (fun n => mangoldt K n) < s.re := by
  refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy => ?_).trans_lt (mod_cast hs)
  obtain ⟨x, one, lt⟩ := _root_.exists_between hy
  refine LSeriesSummable_of_le_const_mul_rpow (x := x) lt ⟨finrank ℚ K / (x - 1), fun n _ => ?_⟩
  rw [Complex.norm_of_nonneg mangoldt_nonneg, div_mul_eq_mul_div, mul_div_assoc]
  grw [mangoldt_le, Real.log_natCast_le_rpow_div n (sub_pos.2 one)]

/-- The series of the von Mangoldt function is `-ζ'/ζ`. -/
theorem hasDerivAt_dedekindZeta (hs : 1 < s.re) :
    HasDerivAt (dedekindZeta K) (-(LSeries (fun n => mangoldt K n) s * dedekindZeta K s)) s := by
  refine (LSeries_hasDerivAt (abscissa_idealCount_lt K hs)).congr_deriv (congrArg Neg.neg ?_)
  refine (LSeries_congr (fun {n} ne => ?_) s).trans (LSeries_convolution'
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_mangoldt_lt hs)) (lseriesSummable_idealCount K hs))
  simpa [LSeries.convolution_def, LSeries.logMul, idealCount] using
    congrArg Complex.ofReal (sum_mangoldt_mul_idealCount (K := K) ne).symm

end PolynomialFactoring
