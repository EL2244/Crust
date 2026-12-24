import Theorems.Sp80056b.Keys
import Theorems.Sp80056b.Recovery
import Theorems.Sp80056b.Strength

/-! 6.4.1: with an exact primality test, the methods of validation accept exactly the valid key pairs. -/
namespace Standards.Sp80056b
open Fips186 (Test)
open Rfc8017 (Positive PublicKey)
variable {test : Test} {nBits e d p q s : ℕ} {P : PublicKey}

private theorem refuse {c : Prop} [Decidable c] {x : IfEnds Bool} :
    (if c then pure false else x) = some true ↔ ¬c ∧ x = some true := by split <;> simp [*]

private theorem refuse' {x y : IfEnds Bool} :
    (x >>= fun b => if ¬b then pure false else y) = some true ↔ x = some true ∧ y = some true := by
  rcases x with _ | _ | _ <;> simp

private theorem accept {c : Prop} [Decidable c] : (pure (decide c) : IfEnds Bool) = some true ↔ c := by simp

/-- 6.4.1.2.1, 3b and 3c: the length of a modulus is positive. -/
theorem checkLength_iff {n : ℕ} : checkLength nBits n ↔ len n = nBits ∧ nBits % 2 = 0 := by
  have : 0 < len n := Nat.succ_pos _
  simp [checkLength]; omega

/-- 6.4.1.2.1, steps 5 and 6: criteria 3 and 4 of 6.2.1. -/
theorem checkFactors_iff (h : 0 < nBits ∧ nBits % 2 = 0) (he : inRange e) :
    checkFactors test nBits e d p q = some true ↔
      test p = some true ∧ test q = some true ∧ criteria nBits e d p q := by
  obtain ⟨k, rfl⟩ : ∃ k, nBits = 2 * (k + 1) := ⟨nBits / 2 - 1, by omega⟩
  have range (r : ℕ) : ¬(r ^ 2 < 2 * (2 ^ k) ^ 2 ∨ r > 2 ^ (k + 1) - 1) ↔
      2 ^ (2 * (k + 1) - 1) < r ^ 2 ∧ r < 2 ^ (k + 1) := by
    have := (lower_bound (p := r) k).2.2
    have := Nat.two_pow_pos (k + 1)
    rw [show 2 * (k + 1) - 1 = k * 2 + 1 by omega, pow_succ' 2 (k * 2), pow_mul]
    omega
  rw [criteria_iff, show 2 * (k + 1) / 2 = k + 1 by omega, ← range, ← range]
  simp only [checkFactors, show 2 * (k + 1) / 2 = k + 1 by omega, Nat.add_sub_cancel, he,
    refuse, refuse', accept, not_not]
  tauto

/-- A test that passes the primes and nothing else. -/
def Exact (test : Test) : Prop := ∀ w, test w = some true ↔ w.Prime

private theorem check_iff (hT : Exact test) (he : inRange P.e) : P.n = p * q ∧ checkLength nBits P.n ∧
    checkFactors test nBits P.e d p q = some true ↔ len P.n = nBits ∧ Valid P.n P.e d p q := by
  rw [checkLength_iff, valid_iff]
  refine ⟨fun ⟨a, ⟨b, c⟩, h⟩ => ?_, fun ⟨b, a, hp, hq, c, h⟩ => ?_⟩ <;> subst b
  · obtain ⟨hp, hq, h⟩ := (checkFactors_iff ⟨Nat.succ_pos _, c⟩ he).1 h
    exact ⟨rfl, a, (hT p).1 hp, (hT q).1 hq, c, h⟩
  · exact ⟨a, ⟨rfl, c⟩, (checkFactors_iff ⟨Nat.succ_pos _, c⟩ he).2 ⟨(hT p).2 hp, (hT q).2 hq, h⟩⟩

private theorem Valid.inRange {n} (h : Valid n e d p q) : inRange e := (criteria_iff.1 h.2).1

/-- 6.4.1.4.2. -/
theorem prime_factor_pkv_iff (hT : Exact test) {K : PrimeFactor} : prime_factor_pkv ℝ test s nBits P K = some true ↔
    adequate ℝ s nBits ∧ len P.n = nBits ∧ KeyPair P K.p K.q (.primeFactor K) := by
  by_cases he : inRange P.e
  · simp only [prime_factor_pkv, PrimeFactor.check, KeyPair, ← check_iff hT he, he, refuse, not_not, true_and]
  · simpa [prime_factor_pkv, KeyPair, he, refuse] using fun _ _ h => he h.inRange

private theorem exponent_iff {dP l : ℕ} (he : 1 < e ∧ e < p - 1) (dvd : p - 1 ∣ l) (h : 1 = d * e % l) :
    (1 < dP ∧ dP < p - 1) ∧ 1 = dP * e % (p - 1) ↔ dP = d % (p - 1) := by
  have one : 1 % (p - 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have h : e * d ≡ 1 [MOD p - 1] := by rw [mul_comm, Nat.ModEq, ← Nat.mod_mod_of_dvd _ dvd, ← h]
  rw [← Rfc8017.exponent_eq (by omega) h, Nat.ModEq, one, mul_comm e]
  refine ⟨fun h => ⟨by omega, h.2.symm⟩, fun ⟨a, b⟩ => ⟨?_, b.symm⟩⟩
  have : dP ≠ 0 := by rintro rfl; simp at b
  have : dP ≠ 1 := by rintro rfl; rw [one_mul, Nat.mod_eq_of_lt he.2] at b; omega
  have : dP ≠ p - 1 := by rintro rfl; simp at b
  omega

/-- 6.4.1.2.3, step 7: for a valid key pair of an adequate length, the checks hold for the components of 6.2.2 only. -/
theorem components_iff {n dP dQ qInv : ℕ} (h : Valid n e d p q) (l : 516 ≤ len n) :
    (1 < dP ∧ dP < p - 1) ∧ (1 < dQ ∧ dQ < q - 1) ∧ (1 < qInv ∧ qInv < p) ∧
      1 = dP * e % (p - 1) ∧ 1 = dQ * e % (q - 1) ∧ 1 = qInv * q % p ↔
    dP = d % (p - 1) ∧ dQ = d % (q - 1) ∧ inv q p = some qInv := by
  obtain ⟨⟨-, ne, ⟨-, op⟩, ⟨-, oq⟩, even⟩, h⟩ := h
  obtain ⟨he, hp, hq, -, -, -, h⟩ := criteria_iff.1 h
  simp only [inRange, decide_eq_true_eq] at he
  have big {r k : ℕ} (hr : 2 ^ (len n - 1) < r ^ 2) (hk : k + 1 ≤ 257) : 2 ^ k * 2 < r :=
    lt_of_pow_lt_pow_left₀ 2 r.zero_le (by
      rw [← pow_succ, ← pow_mul]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans_lt hr)
  have := big hp.1 le_rfl; have := big hq.1 le_rfl
  have lt : q < 2 * p := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by
    have := Nat.pow_lt_pow_left hq.2 two_ne_zero
    rw [← pow_mul, show len n / 2 * 2 = len n - 1 + 1 by omega, pow_succ 2] at this
    rw [mul_pow]; omega)
  have : 1 = qInv * q % p → 1 < qInv := fun h => by
    have : qInv ≠ 0 := by rintro rfl; simp at h
    have : qInv ≠ 1 := by
      rintro rfl
      rcases lt_or_ge q p with c | c
      · rw [one_mul, Nat.mod_eq_of_lt c] at h; omega
      · rw [one_mul, Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)] at h; omega
    omega
  rw [← exponent_iff (by omega) (Nat.dvd_lcm_left ..) h, ← exponent_iff (by omega) (Nat.dvd_lcm_right ..) h,
    inv_eq_some, mul_comm q]
  tauto

/-- 6.4.1.4.3: the exponent in the private key is not looked at. -/
theorem crt_pkv_iff (hT : Exact test) {K : CRT} : crt_pkv ℝ test s nBits P K = some true ↔
    adequate ℝ s nBits ∧ len P.n = nBits ∧ KeyPair P K.p K.q (.crt {K with e := P.e}) := by
  by_cases he : inRange P.e
  on_goal 2 => simpa [crt_pkv, KeyPair, he] using fun _ _ _ h => absurd h.inRange he
  have : CRT.check test nBits P.e P K = some true ↔ K.n = P.n ∧ (P.n.val = K.p * K.q ∧ checkLength nBits P.n ∧
      checkFactors test nBits P.e K.d K.p K.q = some true) ∧ (1 < K.dP ∧ K.dP < K.p - 1) ∧ (1 < K.dQ ∧ K.dQ < K.q - 1) ∧
      (1 < K.qInv ∧ K.qInv < K.p) ∧ 1 = K.dP * P.e % (K.p - 1) ∧ 1 = K.dQ * P.e % (K.q - 1) ∧
      1 = K.qInv * K.q % K.p := by
    simp only [CRT.check, refuse, refuse', accept, not_not, not_or, eq_comm (a := K.n)]
    tauto
  simp only [crt_pkv, KeyPair, he, refuse, not_not, true_and, this, check_iff hT he]
  refine and_congr_right fun a => ?_
  have := adequate.le a
  exact ⟨fun ⟨a, ⟨b, c⟩, d⟩ => ⟨b, a, c, (components_iff c (by omega)).1 d⟩,
    fun ⟨b, a, c, d⟩ => ⟨a, ⟨b, c⟩, (components_iff c (by omega)).2 d⟩⟩

/-- 6.4.1.4.1: a valid key pair is refused only if its factors are not found. -/
theorem basic_pkv_iff (hT : Exact test) {K : Basic} {method} : basic_pkv ℝ test s nBits P K method = some true ↔
    adequate ℝ s nBits ∧ len P.n = nBits ∧
      ∃ p q, RecoverPrimeFactors P.n P.e K.d method = some (p, q) ∧ KeyPair P p q (.basic K) := by
  by_cases he : inRange P.e
  on_goal 2 => simpa [basic_pkv, KeyPair, he] using fun _ _ _ _ _ _ h => he h.inRange
  have {p q} := check_iff (nBits := nBits) (d := K.d) (p := p) (q := q) hT he
  simp only [basic_pkv, Basic.check, KeyPair, refuse, not_not, he, eq_comm (a := K.n)]
  rcases RecoverPrimeFactors P.n P.e K.d method with _ | ⟨p, q⟩ <;> simp only [refuse] <;> grind

/-- 6.4.1.4.1 with C.2. -/
theorem basic_pkv_deterministic (hT : Exact test) {K : Basic} :
    basic_pkv ℝ test s nBits P K .deterministic = some true ↔
      adequate ℝ s nBits ∧ len P.n = nBits ∧ ∃ p q, KeyPair P p q (.basic K) := by
  rw [basic_pkv_iff hT]
  refine and_congr_right fun a => and_congr_right fun e => ⟨fun ⟨p, q, h⟩ => ⟨p, q, h.2⟩, fun ⟨p, q, hn, h⟩ => ?_⟩
  refine ⟨_, _, h.deterministic_eq (by have := adequate.le a; omega), hn, ?_⟩
  rcases le_total p q with c | c <;> simp only [c, max_eq_left, max_eq_right, min_eq_left, min_eq_right]
  exacts [h.symm, h]

/-- 6.4.1.4.1 with C.1. -/
theorem basic_pkv_probabilistic (hT : Exact test) {K : Basic} {g} :
    basic_pkv ℝ test s nBits P K (.probabilistic g) = some true ↔ adequate ℝ s nBits ∧ len P.n = nBits ∧
      (∃ p q, KeyPair P p q (.basic K)) ∧ (probabilistic P.n P.e K.d g).isSome := by
  rw [basic_pkv_iff hT]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨p, q, e, h⟩ => ⟨⟨p, q, h⟩, Option.isSome_of_eq_some e⟩,
    fun ⟨⟨p, q, hn, h⟩, e⟩ => ?_⟩
  obtain ⟨⟨p', q'⟩, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨a, hp, hq, -⟩ := valid_iff.1 h
  obtain ⟨⟨⟩⟩ | ⟨⟨⟩⟩ := probabilistic_eq hp hq a e
  exacts [⟨_, _, e, hn, h⟩, ⟨_, _, e, hn, h.symm⟩]

/-- Trial division is such a test, but for 0 and 1. -/
theorem exact_trialDivision : Exact fun w => some (2 ≤ w ∧ Fips186.trialDivision w) := fun w => by
  simp only [Option.some.injEq, decide_eq_true_eq]
  exact ⟨fun h => (Fips186.trialDivision_iff h.1).1 h.2, fun h => ⟨h.two_le, (Fips186.trialDivision_iff h.two_le).2 h⟩⟩

section
variable {R : Type} [Sub R] [Mul R] [Div R] [NatCast R] [Pow R Nat] [Sp80090b.Functions R]

/-- 6.4.1.2: the family adds that the exponents are the fixed one. -/
theorem rsakpv1_iff :
    (∀ K method, rsakpv1_basic R test s nBits e P K method = some true ↔
      P.e = e ∧ basic_pkv R test s nBits P K method = some true) ∧
    (∀ K, rsakpv1_prime_factor R test s nBits e P K = some true ↔
      P.e = e ∧ prime_factor_pkv R test s nBits P K = some true) ∧
    (∀ K, rsakpv1_crt R test s nBits e P K = some true ↔
      P.e = e ∧ K.e = P.e ∧ crt_pkv R test s nBits P K = some true) := by
  simp only [rsakpv1_basic, rsakpv1_prime_factor, rsakpv1_crt, basic_pkv, prime_factor_pkv, crt_pkv,
    refuse]
  grind

/-- 6.4.1.3: the family adds that the exponent has the intended length. -/
theorem rsakpv2_iff {eBits : ℕ} :
    (∀ K method, rsakpv2_basic R test s nBits eBits P K method = some true ↔
      len P.e = eBits ∧ basic_pkv R test s nBits P K method = some true) ∧
    (∀ K, rsakpv2_prime_factor R test s nBits eBits P K = some true ↔
      len P.e = eBits ∧ prime_factor_pkv R test s nBits P K = some true) ∧
    (∀ K, rsakpv2_crt R test s nBits eBits P K = some true ↔
      len P.e = eBits ∧ K.e = P.e ∧ crt_pkv R test s nBits P K = some true) := by
  have : inRange P.e ↔ P.e.val % 2 = 1 ∧ 17 ≤ len P.e ∧ len P.e ≤ 256 := by
    have := Nat.le_log2 P.e.2.ne' (k := 16); have := Nat.log2_lt P.e.2.ne' (k := 256)
    simp only [inRange, len, decide_eq_true_eq]; omega
  simp only [rsakpv2_basic, rsakpv2_prime_factor, rsakpv2_crt, basic_pkv, prime_factor_pkv, crt_pkv,
    refuse]
  grind

end

private theorem passes (hT : Exact test) (a : adequate ℝ s nBits) (l : len P.n = nBits) :
    (∀ K, (∃ p q, KeyPair P p q (.basic K)) → basic_pkv ℝ test s nBits P K .deterministic = some true) ∧
    (∀ K, (∃ p q, KeyPair P p q (.primeFactor K)) → prime_factor_pkv ℝ test s nBits P K = some true) ∧
    (∀ K, (∃ p q, KeyPair P p q (.crt K)) → K.e = P.e ∧ crt_pkv ℝ test s nBits P K = some true) :=
  ⟨fun _ h => (basic_pkv_deterministic hT).2 ⟨a, l, h⟩,
    fun _ ⟨_, _, h⟩ => (prime_factor_pkv_iff hT).2 ⟨a, l, rfl, rfl, h.1 ▸ h.2.1 ▸ h.2.2⟩,
    fun _ ⟨_, _, n, e, hp, hq, h⟩ => ⟨e, (crt_pkv_iff hT).2 ⟨a, l, n, rfl, rfl, rfl, hp ▸ hq ▸ h⟩⟩⟩

/-- 6.3.1, 6.4.1.2: the key pairs of a generator pass the method of validation that corresponds to it. -/
theorem rsakpv1_rsakpg1 (hT : Exact test) {primes : Primes} {m even} (hp : primes.Sound nBits e) :
    (∀ K, rsakpg1_basic ℝ s nBits e primes m even = some (some (P, K)) →
      rsakpv1_basic ℝ test s nBits e P K .deterministic = some true) ∧
    (∀ K, rsakpg1_prime_factor ℝ s nBits e primes m even = some (some (P, K)) →
      rsakpv1_prime_factor ℝ test s nBits e P K = some true) ∧
    (∀ K, rsakpg1_crt ℝ s nBits e primes m even = some (some (P, K)) →
      rsakpv1_crt ℝ test s nBits e P K = some true) := by
  by_cases a : adequate ℝ s nBits
  on_goal 2 => simp [rsakpg1_basic, rsakpg1_prime_factor, rsakpg1_crt, rsakpg1, a]
  have ⟨v₁, v₂, v₃⟩ := rsakpg1_valid (R := ℝ) (s := s) (m := m) (even := even) (P := P) hp
  exact ⟨fun K h => have ⟨l, e, k⟩ := v₁ K h; (rsakpv1_iff.1 ..).2 ⟨e, (passes hT a l).1 K k⟩,
    fun K h => have ⟨l, e, k⟩ := v₂ K h; (rsakpv1_iff.2.1 _).2 ⟨e, (passes hT a l).2.1 K k⟩,
    fun K h => have ⟨l, e, k⟩ := v₃ K h; (rsakpv1_iff.2.2 _).2 ⟨e, (passes hT a l).2.2 K k⟩⟩

/-- 6.3.2, 6.4.1.3. -/
theorem rsakpv2_rsakpg2 (hT : Exact test) {eBits RBG} {primes : ℕ → Primes} {m even}
    (hp : ∀ e, (primes e).Sound nBits e) :
    (∀ K, rsakpg2_basic ℝ s nBits eBits RBG primes m even = some (some (P, K)) →
      rsakpv2_basic ℝ test s nBits eBits P K .deterministic = some true) ∧
    (∀ K, rsakpg2_prime_factor ℝ s nBits eBits RBG primes m even = some (some (P, K)) →
      rsakpv2_prime_factor ℝ test s nBits eBits P K = some true) ∧
    (∀ K, rsakpg2_crt ℝ s nBits eBits RBG primes m even = some (some (P, K)) →
      rsakpv2_crt ℝ test s nBits eBits P K = some true) := by
  by_cases a : adequate ℝ s nBits
  on_goal 2 => simp [rsakpg2_basic, rsakpg2_prime_factor, rsakpg2_crt, rsakpg2, a]
  have ⟨v₁, v₂, v₃⟩ := rsakpg2_valid (R := ℝ) (s := s) (RBG := RBG) (m := m) (even := even) (P := P) hp
  exact ⟨fun K h => have ⟨l, e, k⟩ := v₁ K h; (rsakpv2_iff.1 ..).2 ⟨e, (passes hT a l).1 K k⟩,
    fun K h => have ⟨l, e, k⟩ := v₂ K h; (rsakpv2_iff.2.1 _).2 ⟨e, (passes hT a l).2.1 K k⟩,
    fun K h => have ⟨l, e, k⟩ := v₃ K h; (rsakpv2_iff.2.2 _).2 ⟨e, (passes hT a l).2.2 K k⟩⟩

/-- 6.3: the hypotheses on the generators hold together. -/
theorem witness_generators : ∃ (P : PublicKey) (K : CRT) (primes : ℕ → Primes) (RBG : Exponents (len P.e)) (even : _),
    (∀ e, (primes e).Sound (len P.n) e) ∧ ∀ m,
      rsakpg1_crt ℝ 112 (len P.n) P.e (primes P.e) m even = some (some (P, K)) ∧
      rsakpg2_crt ℝ 112 (len P.n) (len P.e) RBG primes m even = some (some (P, K)) := by
  obtain ⟨P, p, q, -, -, K, l, e, -, -, h⟩ := KeyPair.witness
  have a : adequate ℝ 112 (len P.n) := l ▸ adequate_iff.2 ⟨le_rfl, by omega, le_ES_iff.2 (by omega)⟩
  refine ⟨P, K, fun e _ => some (if e = P.e then some (p, q) else none), fun _ => some ⟨P.e, by rw [e]; decide⟩,
    by omega, fun e' _ p' q' h' => ?_,
    fun m => ⟨(rsakpg1_complete a (by simp)).2.2 K h, (rsakpg2_complete a rfl (by simp)).2.2 K h⟩⟩
  obtain ⟨rfl, ⟨⟩⟩ : e' = P.e ∧ (p, q) = (p', q') := by simpa using h'
  have ⟨a, b, _, c, _⟩ := Fips186.keyPair_iff.1 (valid_iff_Fips186.2 ⟨h.valid.2, rfl, l.ge⟩)
  exact ⟨a, b, c⟩

end Standards.Sp80056b
