import Standards.Sp80056b
import Theorems.Fips186.Keys
import Theorems.Rfc8017.Keys

/-! 3.2, Appendix B, 6.2 and 6.3: what a valid key pair is, and that the generators give one. -/
namespace Standards.Sp80056b
open Rfc8017 (Positive PublicKey I2OSP OS2IP)
variable {n e d p q nBits : ℕ}

/-! ## Symbols and conversions -/

/-- 3.2: the length of the shortest string of bits, which is not empty, that represents `x`. -/
theorem len_least (x : ℕ) : IsLeast {l | 0 < l ∧ x < 2 ^ l} (len x) :=
  ⟨⟨Nat.succ_pos _, Nat.lt_log2_self⟩, fun l h => by
    rcases eq_or_ne x 0 with rfl | hx
    exacts [h.1, (Nat.log2_lt hx).2 h.2]⟩

/-- 3.2: the lengths in FIPS 186-5 and RFC 8017. -/
theorem len_eq {x : ℕ} (h : x ≠ 0) : len x = Fips186.len x ∧ len x = Rfc8017.modBits x ∧ nLen x = Rfc8017.k x :=
  ⟨by simp [len, Fips186.len, h], rfl, rfl⟩

/-- 3.2. -/
theorem inv_eq_some {x y : ℕ} : inv x n = some y ↔ y < n ∧ 1 = x * y % n := by
  rw [inv, Fips186.inverse_eq_some, Nat.mod_mul_mod, eq_comm]
  refine ⟨fun h => h.2.2, fun h => ⟨Nat.pos_of_ne_zero fun z => ?_, Nat.mod_lt _ (by omega), h⟩⟩
  rw [← Nat.mod_mul_mod, z] at h; simp at h

/-- 3.2: the inverse is defined if `x` is prime to `n`, and `n > 1`. -/
theorem inv_isSome {x : ℕ} : (inv x n).isSome ↔ 1 < n ∧ x.Coprime n := by
  simp only [Option.isSome_iff_exists, inv_eq_some]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨h, c⟩ => (Nat.exists_mul_mod_eq_one_of_coprime c h).imp fun _ h => ⟨h.1, h.2.symm⟩⟩
  have : 1 < n := h ▸ Nat.mod_lt _ (by omega)
  exact ⟨this, Nat.coprime_of_mul_modEq_one y (h.symm.trans (Nat.mod_eq_of_lt this).symm)⟩

/-- 3.1, 3.2: the examples. -/
theorem examples : Nat.lcm 2 3 = 6 ∧ Nat.gcd 12 16 = 4 ∧ Nat.lcm 4 6 = 12 ∧ len 0 = 1 := by decide

/-- B.2: OS2IP of RFC 8017. -/
theorem BS2I_eq (S : Bytes) (h) : BS2I S h = OS2IP S := by
  simp only [BS2I, List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure, natOfBitsMsb_bitsMsb, OS2IP, natOfBytesBE,
    natOfBytesLE, List.foldr_reverse]
  congr; funext x b; omega

private theorem OS2IP_for : ∀ i J : ℕ, OS2IP (Sp80056a.integerToByteString.for i J) = J % 256 ^ i
  | 0, J => (Nat.mod_one J).symm
  | i + 1, J => by
    have := OS2IP_for i (J / 256)
    simp only [OS2IP, natOfBytesBE, natOfBytesLE] at this
    simp only [Sp80056a.integerToByteString.for, OS2IP, natOfBytesBE, natOfBytesLE, Vector.toList_push,
      List.reverse_concat, List.foldr_cons, this, pow_succ', Nat.mod_mul, BitVec.toNat_ofNatLT]
    omega

/-- B.1: I2OSP of RFC 8017. -/
theorem I2BS_eq (X l h) : I2OSP X l = some (I2BS X l h) :=
  Rfc8017.I2OSP_eq_some.2 ((OS2IP_for ..).trans (Nat.mod_eq_of_lt (by rwa [pow_mul] at h)))

/-- B.1, B.2: the conversions undo each other. -/
theorem I2BS_eq_iff {X l h} {S : Vector Byte l} (hS) : I2BS X l h = S ↔ BS2I S hS = X := by
  rw [BS2I_eq, ← Rfc8017.I2OSP_eq_some, I2BS_eq X l h, Option.some_inj]

/-! ## 6.2 -/

/-- 6.2.1, 3a and 3b, and 6.4.1.2.1, 5a and 5b: the bounds in real numbers. -/
theorem lower_bound (k : ℕ) : (2 ^ (2 * (k + 1) - 1) < p ^ 2 ↔ (2 : ℝ) ^ ((2 * (k + 1) - 1 : ℝ) / 2) < p) ∧
    (p ^ 2 < 2 * (2 ^ k) ^ 2 ↔ p < √2 * 2 ^ k) ∧ p ^ 2 ≠ 2 * (2 ^ k) ^ 2 := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [← pow_lt_pow_iff_left₀ (b := (p : ℝ)) (n := 2) (by positivity) (by positivity) two_ne_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le, show (2 * (k + 1) - 1 : ℝ) / 2 * (2 : ℕ) = (2 * (k + 1) - 1 : ℕ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  · rw [← pow_lt_pow_iff_left₀ (a := (p : ℝ)) (n := 2) (by positivity) (by positivity) two_ne_zero, mul_pow,
      Real.sq_sqrt two_pos.le]
    exact_mod_cast Iff.rfl
  · have := congrArg (·.factorization 2) h
    simp [Nat.prime_two.factorization_self] at this; omega

/-- 6.2.1, 3c. -/
theorem apart_iff : apart nBits p q ↔ |(p - q : ℝ)| > 2 ^ ((nBits / 2 : ℕ) - 100 : ℤ) := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, gt_iff_lt, div_lt_iff₀ (by positivity), apart, decide_eq_true_eq, gt_iff_lt,
    ← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_natAbs]
  push_cast; norm_num

/-- 6.2.1: the criteria, with 3d and 4b as the methods of validation check them. -/
theorem criteria_iff : criteria nBits e d p q ↔ inRange e ∧ (2 ^ (nBits - 1) < p ^ 2 ∧ p < 2 ^ (nBits / 2)) ∧
    (2 ^ (nBits - 1) < q ^ 2 ∧ q < 2 ^ (nBits / 2)) ∧ apart nBits p q ∧ ((p - 1).gcd e = 1 ∧ (q - 1).gcd e = 1) ∧
    (2 ^ (nBits / 2) < d ∧ d < (p - 1).lcm (q - 1)) ∧ 1 = d * e % (p - 1).lcm (q - 1) := by
  simp only [criteria, decide_eq_true_eq, inv_eq_some, mul_comm e d]
  refine ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, ⟨?_, ?_⟩, f, g.2⟩,
    fun ⟨a, b, c, d, _, f, g⟩ => ⟨a, b, c, d, ?_, f, f.2, g⟩⟩
  · exact (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left ..) e).symm
  · exact (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right ..) e).symm
  · exact (inv_isSome.1 (Option.isSome_of_eq_some (inv_eq_some.2 ⟨f.2, by rwa [mul_comm]⟩))).2

/-- 6.2.1: the other criteria imply that the primes are distinct and odd. -/
theorem valid_iff : Valid n e d p q ↔ n = p * q ∧ p.Prime ∧ q.Prime ∧ len n % 2 = 0 ∧ criteria (len n) e d p q := by
  simp only [Valid, isPrime_iff]
  refine ⟨fun ⟨⟨a, _, b, c, d⟩, e⟩ => ⟨a, b.1, c.1, d, e⟩, fun ⟨a, b, c, d, e⟩ => ?_⟩
  obtain ⟨-, hp, hq, h, -⟩ := criteria_iff.1 e
  have odd {r : ℕ} (hr : r.Prime) (h : 2 ^ (len n - 1) < r ^ 2 ∧ r < 2 ^ (len n / 2)) : r % 2 = 1 := by
    refine hr.eq_two_or_odd.resolve_left ?_
    rintro rfl
    have := (Nat.pow_lt_pow_iff_right one_lt_two).1 h.1
    have := (Nat.pow_lt_pow_iff_right (n := 1) one_lt_two).1 h.2
    omega
  exact ⟨⟨a, by rintro rfl; simp [apart] at h, ⟨b, odd b hp⟩, ⟨c, odd c hq⟩, d⟩, e⟩

/-- 6.2.1: the order of the factors does not matter. -/
theorem Valid.symm (h : Valid n e d p q) : Valid n e d q p := by
  obtain ⟨a, b, c, d, e⟩ := valid_iff.1 h
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := criteria_iff.1 e
  refine valid_iff.2 ⟨by rw [a, mul_comm], c, b, d, criteria_iff.2 ⟨e₁, e₃, e₂, ?_, e₅.symm, by rwa [Nat.lcm_comm]⟩⟩
  rw [apart_iff] at *; rwa [abs_sub_comm]

/-- 3.2: `λ(n)`. -/
theorem Valid.lambda (h : Valid n e d p q) : ArithmeticFunction.carmichael n = (p - 1).lcm (q - 1) := by
  obtain ⟨⟨a, b, c, d, -⟩, -⟩ := h
  rw [← Rfc8017.Factors.lambda_eq (r := [p, q]) ⟨by simp, by simp [b], by simp [c, d], by simp [a]⟩]
  simp [Rfc8017.lambda]

/-- 6.2.1, the remark on 4a. -/
theorem lt_of_le_lcm {l b : ℕ} (he : 1 < e) (h : inv e l = some d) (hl : l ≥ e * b) : b < d ∧ d < l := by
  obtain ⟨lt, h⟩ := inv_eq_some.1 h
  refine ⟨lt_of_mul_lt_mul_left (hl.trans_lt ?_) e.zero_le, lt⟩
  by_contra c
  rcases (not_lt.1 c).eq_or_lt with c | c
  · simp [c] at h
  · rw [Nat.mod_eq_of_lt c, eq_comm, mul_eq_one] at h; omega

/-- 6.2.1: the criteria are those of FIPS 186-5, which adds a least length. -/
theorem valid_iff_Fips186 : Fips186.KeyPair nBits n e d p q ↔ Valid n e d p q ∧ len n = nBits ∧ 2048 ≤ nBits := by
  have range {k x : ℕ} : Fips186.InRange (2 * (k + 1) / 2) x ↔
      2 ^ (2 * (k + 1) - 1) < x ^ 2 ∧ x < 2 ^ (2 * (k + 1) / 2) := by
    have := Nat.two_pow_pos (k + 1)
    rw [Fips186.InRange, Fips186.floorRoot_lt_iff, show 2 * (k + 1) / 2 = k + 1 by omega,
      show 2 * (k + 1) - 1 = k * 2 + 1 by omega, pow_succ' 2 (k * 2), pow_mul, Nat.add_sub_cancel]
    omega
  have far {k : ℕ} (h : 2048 ≤ 2 * (k + 1)) : ¬Fips186.close (2 * (k + 1)) p q ↔ apart (2 * (k + 1)) p q := by
    simp only [Fips186.close, apart, decide_eq_true_eq, not_le, gt_iff_lt]
    rw [← Nat.mul_lt_mul_right (Nat.two_pow_pos 100), ← pow_add, Nat.sub_add_cancel (by omega)]
  have exponent : Fips186.validExponent e ↔ inRange e := by simp [Fips186.validExponent, inRange, Nat.succ_le_iff]
  constructor
  · intro h
    have l := h.len_eq
    obtain ⟨hp, hq, rfl, ⟨a, b, c, d, e⟩, f, g, h'⟩ := Fips186.keyPair_iff.1 h
    rw [← (len_eq (mul_ne_zero hp.ne_zero hq.ne_zero)).1] at l
    simp only [Fips186.validLength, decide_eq_true_eq] at a
    obtain ⟨k, rfl⟩ : ∃ k, nBits = 2 * (k + 1) := ⟨nBits / 2 - 1, by omega⟩
    exact ⟨valid_iff.2 ⟨rfl, hp, hq, by omega, l ▸ criteria_iff.2
      ⟨exponent.1 b, range.1 d.1, range.1 d.2, (far a.2).1 e, c, ⟨f, g⟩, by rw [mul_comm, h']⟩⟩, l, a.2⟩
  · rintro ⟨h, l, m⟩
    obtain ⟨rfl, hp, hq, even, h⟩ := valid_iff.1 h
    obtain ⟨k, rfl⟩ : ∃ k, nBits = 2 * (k + 1) := ⟨nBits / 2 - 1, by omega⟩
    obtain ⟨a, b, c, d, e, f, g⟩ := criteria_iff.1 (l ▸ h)
    exact Fips186.keyPair_iff.2 ⟨hp, hq, rfl, ⟨by simp [Fips186.validLength, m], exponent.2 a, e,
      ⟨range.2 b, range.2 c⟩, (far m).2 d⟩, f.1, f.2, by rw [mul_comm, ← g]⟩

/-- 6.2.1: raising to `e` and then to `d`, or the other way, gives back every residue. -/
theorem Valid.pow_pow (h : Valid n e d p q) (m : ℕ) : (m ^ e) ^ d ≡ m [MOD n] ∧ (m ^ d) ^ e ≡ m [MOD n] := by
  have ne := h.1.2.1
  obtain ⟨rfl, hp, hq, -, h⟩ := valid_iff.1 h
  obtain ⟨-, -, -, -, -, ⟨_, _⟩, h⟩ := criteria_iff.1 h
  have := Nat.two_pow_pos (len (p * q) / 2)
  have h' : d * e ≡ 1 [MOD (p - 1).lcm (q - 1)] := h.symm.trans (Nat.mod_eq_of_lt (by omega)).symm
  have pos : 0 < d * e := Nat.pos_of_ne_zero fun z => by simp [z] at h
  rw [← pow_mul, ← pow_mul, mul_comm e d, and_self]
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).2 ne)).1
    ⟨Rfc8017.pow_modEq hp (h'.of_dvd (Nat.dvd_lcm_left ..)) pos m,
      Rfc8017.pow_modEq hq (h'.of_dvd (Nat.dvd_lcm_right ..)) pos m⟩

/-- 6.2.2: the private exponent in each format. -/
def PrivateKey.exponent : PrivateKey → Positive
  | basic K => K.d
  | primeFactor K => K.d
  | crt K => K.d

/-- 6.2.2. -/
theorem KeyPair.valid {P K} (h : KeyPair P p q K) : K.n = P.n ∧ Valid P.n P.e K.exponent p q := by
  cases K with
  | basic K => exact h
  | primeFactor K => obtain ⟨rfl, rfl, h⟩ := h; exact ⟨Subtype.ext h.1.1.symm, h⟩
  | crt K => exact ⟨h.1, h.2.2.2.2.1⟩

/-- 6.2.2: the public key and the factors determine the private key in each format. -/
theorem KeyPair.unique {P K K'} (h : KeyPair P p q K) (h' : KeyPair P p q K') (format : K.ctorIdx = K'.ctorIdx) :
    K = K' := by
  have d : K.exponent = K'.exponent := Subtype.ext (Option.some.inj
    ((of_decide_eq_true h.valid.2.2).2.2.2.2.2.2.symm.trans (of_decide_eq_true h'.valid.2.2).2.2.2.2.2.2))
  rcases K with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases K' with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> cases format <;>
    simp only [KeyPair, PrivateKey.exponent] at * <;> grind

/-! ## 6.3 -/

/-- 6.4.1.1. -/
theorem consistent_iff {P : PublicKey} {m h} : consistent P d m h ↔ m = (m ^ P.e.val) ^ d % P.n := by
  simp only [consistent, powMod_eq, decide_eq_true_eq, ← Nat.pow_mod]

theorem Valid.consistent {P : PublicKey} (h : Valid P.n P.e d p q) (m hm) : consistent P d m hm :=
  consistent_iff.2 (Eq.trans (h.pow_pow m).1 (Nat.mod_eq_of_lt (by omega))).symm

/-- 6.4.1.1: if the method accepts valid key pairs only, it implies the test of step 1. -/
theorem revalidate_iff {P : PublicKey} {m status hm} (h : status = some true → ∃ p q, Valid P.n P.e d p q) :
    revalidate P d m status hm = some true ↔ status = some true := by
  unfold revalidate
  split
  · exact iff_of_false nofun fun e => have ⟨_, _, v⟩ := h e; ‹¬_› (v.consistent m hm)
  · rfl

/-- 6.3: the factors have the same length, and the modulus has twice that. -/
theorem Valid.len_factors (h : Valid n e d p q) : len p = len q ∧ len n = 2 * len p := by
  obtain ⟨-, -, -, even, h⟩ := valid_iff.1 h
  obtain ⟨-, hp, hq, -⟩ := criteria_iff.1 h
  obtain ⟨k, hk⟩ : ∃ k, len n = 2 * (k + 1) := ⟨len n / 2 - 1, by unfold len at *; omega⟩
  have {r : ℕ} (h : 2 ^ (len n - 1) < r ^ 2 ∧ r < 2 ^ (len n / 2)) : len r = k + 1 := by
    have : 2 ^ k ≤ r := (Nat.pow_le_pow_iff_left two_ne_zero).1
      (le_trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)) h.1.le)
    have z : r ≠ 0 := by have := Nat.two_pow_pos k; omega
    have := (Nat.le_log2 z).2 this; have := (Nat.log2_lt z).2 h.2
    unfold len at *; omega
  rw [this hp, this hq, hk]; exact ⟨rfl, rfl⟩

/-- 6.3.1.1 to 6.3.1.3: valid numbers pass the last steps, which give a valid key pair in each format. -/
theorem Values.formats (v : Values) (m : Choice) (h : Valid v.publicKey.n v.e v.d v.p v.q) :
    (∃ K, v.basic m = some (v.publicKey, K) ∧ KeyPair v.publicKey v.p v.q (.basic K)) ∧
    (∃ K, v.primeFactor m = some (v.publicKey, K) ∧ KeyPair v.publicKey v.p v.q (.primeFactor K)) ∧
    (∃ K, v.crt m = some (v.publicKey, K) ∧ KeyPair v.publicKey v.p v.q (.crt K)) := by
  have passes : v.passes m := h.consistent (P := v.publicKey) _ (m ..).2
  obtain ⟨-, hp, hq, -⟩ := valid_iff.1 h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
    (inv_isSome.2 ⟨hp.one_lt, (Nat.coprime_primes hq hp).2 h.1.2.1.symm⟩)
  exact ⟨⟨_, if_no (not_not.2 passes) .., rfl, h⟩, ⟨_, if_no (not_not.2 passes) .., rfl, rfl, h⟩,
    ⟨⟨_, v.e, v.d, v.p, v.q, _, _, y⟩, by simp [crt, hy, passes]; exact ⟨rfl, rfl⟩,
      rfl, rfl, rfl, rfl, h, rfl, rfl, hy⟩⟩

/-- 6.3: what the methods of FIPS 186-5 establish of the factors that they return. -/
def Primes.Sound (primes : Primes) (nBits e : ℕ) : Prop :=
  ∀ j p q, primes j = some (some (p, q)) → p.Prime ∧ q.Prime ∧ Fips186.PrimeCriteria nBits e p q

private theorem keyPair {primes : Primes} {j} (h : primes.Sound nBits e) (hj : primes j = some (some (p, q)))
    (hd : inv e ((p - 1).lcm (q - 1)) = some d) (lt : ¬d ≤ 2 ^ (nBits / 2)) : Fips186.KeyPair nBits (p * q) e d p q :=
  have ⟨a, b, c⟩ := h _ _ _ hj
  Fips186.keyPair_iff.2 ⟨a, b, rfl, c, not_le.1 lt, (inv_eq_some.1 hd).imp_right .symm⟩

private theorem inv_ne_none {primes : Primes} {j} (h : primes.Sound nBits e) (hj : primes j = some (some (p, q))) :
    inv e ((p - 1).lcm (q - 1)) ≠ none := by
  obtain ⟨d, -, h⟩ := (h _ _ _ hj).2.2.inverse_eq
  simp [inv_eq_some.2 (((h d).1 rfl).imp_right .symm)]

/-- 6.3.1.1, steps 2 and 3: the values are those of the first pass whose `d` is not too small. -/
theorem rsakpg1.repeat_eq_some {e : Positive} {primes : Primes} {j v} :
    rsakpg1.repeat nBits e primes j = some (some v) ↔ v.e = e ∧ ∃ i, primes (j + i) = some (some (v.p.val, v.q.val)) ∧
      inv e ((v.p.val - 1).lcm (v.q - 1)) = some v.d.val ∧ 2 ^ (nBits / 2) < v.d.val ∧ ∀ k < i, ∃ p q,
        primes (j + k) = some (some (p, q)) ∧ ∃ d ∈ inv e ((p - 1).lcm (q - 1)), d ≤ 2 ^ (nBits / 2) := by
  constructor
  · refine fun h => rsakpg1.repeat.partial_correctness nBits e primes (fun j r => ∀ v ∈ r, v.e = e ∧
      ∃ i, primes (j + i) = some (some (v.p.val, v.q.val)) ∧ inv e ((v.p.val - 1).lcm (v.q - 1)) = some v.d.val ∧
      2 ^ (nBits / 2) < v.d.val ∧ ∀ k < i, ∃ p q, primes (j + k) = some (some (p, q)) ∧
        ∃ d ∈ inv e ((p - 1).lcm (q - 1)), d ≤ 2 ^ (nBits / 2)) ?_ j _ h v rfl
    intro _ ih j r h v hv
    obtain ⟨_ | ⟨p, q⟩, hj, h⟩ := Option.bind_eq_some_iff.1 h
    · cases h; cases hv
    dsimp only at h
    split at h
    · cases h; cases hv
    split at h
    · obtain ⟨a, i, b, c, d, f⟩ := ih _ _ h v hv
      refine ⟨a, i + 1, by rwa [add_comm i, ← add_assoc], c, d, fun | 0, _ => ⟨p, q, hj, _, ‹_›, ‹_›⟩ | k + 1, hk => ?_⟩
      rw [add_comm k, ← add_assoc]; exact f k (by omega)
    · cases h; cases hv; exact ⟨rfl, 0, hj, ‹_›, not_le.1 ‹_›, nofun⟩
  · rintro ⟨rfl, i, a, b, c, f⟩
    induction i generalizing j with
    | zero =>
      rw [rsakpg1.repeat, show primes j = _ from a]
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      split
      · simp_all
      next h => cases b.symm.trans h; exact dif_no (not_le.2 c) ..
    | succ i ih =>
      obtain ⟨p, q, h₀, d, hd, le⟩ := f 0 (by omega)
      rw [rsakpg1.repeat, show primes j = _ from h₀]
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      split
      · simp_all
      next h =>
      cases hd.symm.trans h
      refine (dif_yes le ..).trans (ih (by rwa [add_assoc, add_comm 1]) fun k hk => ?_)
      rw [add_assoc, add_comm 1]; exact f (k + 1) (by omega)

/-- 6.3.2.1, steps 2 to 4: the values are those of the first pass whose `d` exists and is not too small. -/
theorem rsakpg2.repeat_eq_some {eBits} {RBG : Exponents eBits} {primes : ℕ → Primes} {j v} :
    rsakpg2.repeat nBits RBG primes j = some (some v) ↔ ∃ i, (∃ h, RBG (j + i) = some ⟨v.e, h⟩) ∧
      primes v.e (j + i) = some (some (v.p.val, v.q.val)) ∧ inv v.e ((v.p.val - 1).lcm (v.q - 1)) = some v.d.val ∧
      2 ^ (nBits / 2) < v.d.val ∧ ∀ k < i, ∃ e ∈ RBG (j + k), ∃ p q,
        primes e (j + k) = some (some (p, q)) ∧ ∀ d ∈ inv e ((p - 1).lcm (q - 1)), d ≤ 2 ^ (nBits / 2) := by
  constructor
  · refine fun h => rsakpg2.repeat.partial_correctness nBits RBG primes (fun j r => ∀ v ∈ r,
      ∃ i, (∃ h, RBG (j + i) = some ⟨v.e, h⟩) ∧ primes v.e (j + i) = some (some (v.p.val, v.q.val)) ∧
      inv v.e ((v.p.val - 1).lcm (v.q - 1)) = some v.d.val ∧ 2 ^ (nBits / 2) < v.d.val ∧ ∀ k < i, ∃ e ∈ RBG (j + k),
        ∃ p q, primes e (j + k) = some (some (p, q)) ∧
          ∀ d ∈ inv e ((p - 1).lcm (q - 1)), d ≤ 2 ^ (nBits / 2)) ?_ j _ h v rfl
    intro next ih j r h v hv
    split at h
    on_goal 2 => cases h; cases hv
    next e he hR =>
    obtain ⟨_ | ⟨p, q⟩, hj, h⟩ := Option.bind_eq_some_iff.1 h
    · cases h; cases hv
    have again (h : next (j + 1) = some r) (small : ∀ d ∈ inv e ((p - 1).lcm (q - 1)), d ≤ 2 ^ (nBits / 2)) :
        ∃ i, (∃ h, RBG (j + i) = some ⟨v.e, h⟩) ∧ primes v.e (j + i) = some (some (v.p.val, v.q.val)) ∧
          inv v.e ((v.p.val - 1).lcm (v.q - 1)) = some v.d.val ∧ 2 ^ (nBits / 2) < v.d.val ∧
          ∀ k < i, ∃ e ∈ RBG (j + k), ∃ p q, primes e (j + k) = some (some (p, q)) ∧
            ∀ d ∈ inv e ((p - 1).lcm (q - 1)), d ≤ 2 ^ (nBits / 2) := by
      obtain ⟨i, a, b, c, d, f⟩ := ih _ _ h v hv
      rw [add_assoc, add_comm 1] at a b
      refine ⟨i + 1, a, b, c, d, fun | 0, _ => ⟨_, hR, p, q, hj, small⟩ | k + 1, hk => ?_⟩
      rw [add_comm k, ← add_assoc]; exact f k (by omega)
    dsimp only at h
    split at h
    · exact again h (by simp [*])
    split at h
    · exact again h (by simp [*])
    · cases h; cases hv; exact ⟨0, ⟨he, hR⟩, hj, ‹_›, not_le.1 ‹_›, nofun⟩
  · rintro ⟨i, ⟨he, hR⟩, a, b, c, f⟩
    induction i generalizing j with
    | zero =>
      rw [rsakpg2.repeat, show RBG j = _ from hR]
      dsimp only
      rw [show primes v.e j = _ from a]
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      split
      · simp_all
      next h => cases b.symm.trans h; exact dif_no (not_le.2 c) ..
    | succ i ih =>
      obtain ⟨⟨e, _⟩, hR₀, p, q, h₀, small⟩ := f 0 (by omega)
      have := ih (j := j + 1) (by rwa [add_assoc, add_comm 1]) (by rwa [add_assoc, add_comm 1]) fun k hk => by
        rw [add_assoc, add_comm 1]; exact f (k + 1) (by omega)
      rw [rsakpg2.repeat, show RBG j = _ from hR₀]
      dsimp only
      rw [show primes e j = _ from h₀]
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      split
      · exact this
      next h => exact (dif_yes (small _ h) ..).trans this

variable {R : Type} [Sub R] [Mul R] [Div R] [NatCast R] [Pow R Nat] [Sp80090b.Functions R] {s : ℕ}

/-- 6.3.1.1, steps 1 to 3: a result meets the criteria, and after step 1 an error is one of FIPS 186. -/
theorem rsakpg1_sound {primes : Primes} {r} (hp : primes.Sound nBits e) (h : rsakpg1 R s nBits e primes = some r) :
    (∀ v ∈ r, adequate R s nBits ∧ v.e = e ∧ Fips186.KeyPair nBits v.publicKey.n e v.d v.p v.q) ∧
    (r = none → ¬adequate R s nBits ∨ ¬inRange e ∨ ∃ j, primes j = some none) := by
  unfold rsakpg1 at h
  split at h; · cases h; simp_all
  split at h; · cases h; simp_all
  suffices (∀ v ∈ r, v.e = e ∧ Fips186.KeyPair nBits v.publicKey.n e v.d v.p v.q) ∧
      (r = none → ∃ j, primes j = some none) by grind
  refine rsakpg1.repeat.partial_correctness nBits _ primes (fun _ r => (∀ v ∈ r, v.e = e ∧
    Fips186.KeyPair nBits v.publicKey.n e v.d v.p v.q) ∧ (r = none → ∃ j, primes j = some none)) ?_ 0 r h
  intro _ ih j r h
  obtain ⟨_ | ⟨p, q⟩, hj, h⟩ := Option.bind_eq_some_iff.1 h
  · cases h; exact ⟨nofun, fun _ => ⟨j, hj⟩⟩
  dsimp only at h
  split at h
  · exact absurd ‹_› (inv_ne_none hp hj)
  split at h
  · exact ih _ _ h
  · cases h; exact ⟨by rintro _ ⟨⟩; exact ⟨rfl, keyPair hp hj ‹_› ‹_›⟩, nofun⟩

/-- 6.3.2.1, steps 1 to 4. -/
theorem rsakpg2_sound {eBits RBG} {primes : ℕ → Primes} {r} (hp : ∀ e, (primes e).Sound nBits e)
    (h : rsakpg2 R s nBits eBits RBG primes = some r) :
    (∀ v ∈ r, adequate R s nBits ∧ len v.e = eBits ∧ Fips186.KeyPair nBits v.publicKey.n v.e v.d v.p v.q) ∧
    (r = none → ¬adequate R s nBits ∨ ¬(17 ≤ eBits ∧ eBits ≤ 256) ∨
      ∃ j, RBG j = none ∨ ∃ e, primes e j = some none) := by
  unfold rsakpg2 at h
  split at h; · cases h; simp_all
  split at h; · cases h; simp_all
  suffices (∀ v ∈ r, len v.e = eBits ∧ Fips186.KeyPair nBits v.publicKey.n v.e v.d v.p v.q) ∧
      (r = none → ∃ j, RBG j = none ∨ ∃ e, primes e j = some none) by grind
  refine rsakpg2.repeat.partial_correctness nBits RBG primes (fun _ r => (∀ v ∈ r, len v.e = eBits ∧
    Fips186.KeyPair nBits v.publicKey.n v.e v.d v.p v.q) ∧
    (r = none → ∃ j, RBG j = none ∨ ∃ e, primes e j = some none)) ?_ 0 r h
  intro _ ih j r h
  split at h
  on_goal 2 =>
    cases h; exact ⟨nofun, fun _ => ⟨j, .inl (Option.eq_none_iff_forall_ne_some.2 fun a => by apply_assumption)⟩⟩
  next e he _ =>
  obtain ⟨_ | ⟨p, q⟩, hj, h⟩ := Option.bind_eq_some_iff.1 h
  · cases h; exact ⟨nofun, fun _ => ⟨j, .inr ⟨_, hj⟩⟩⟩
  dsimp only at h
  split at h
  · exact ih _ _ h
  split at h
  · exact ih _ _ h
  · cases h
    refine ⟨?_, nofun⟩
    rintro _ ⟨⟩
    refine ⟨?_, keyPair (hp _) hj ‹_› ‹_›⟩
    obtain ⟨k, rfl⟩ : ∃ k, eBits = k + 1 := ⟨eBits - 1, by omega⟩
    have := Nat.two_pow_pos (k + 1)
    exact (len_eq (by dsimp only; omega)).1.trans (Fips186.len_eq_succ.2 (by simp at he ⊢; omega))

private theorem finish {α : Type} {x : IfEnds (Option Values)} {f : Values → Option (PublicKey × α)} {y}
    (h : (· >>= f) <$> x = some (some y)) : ∃ v, x = some (some v) ∧ f v = some y := by
  rcases x with _ | _ | v <;> simp_all

/-- 6.3.1: the generators give valid key pairs with the intended length and exponent. -/
theorem rsakpg1_valid {primes : Primes} {m even P} (hp : primes.Sound nBits e) :
    let Good (K : PrivateKey) := len P.n = nBits ∧ P.e = e ∧ ∃ p q, KeyPair P p q K
    (∀ K, rsakpg1_basic R s nBits e primes m even = some (some (P, K)) → Good (.basic K)) ∧
    (∀ K, rsakpg1_prime_factor R s nBits e primes m even = some (some (P, K)) → Good (.primeFactor K)) ∧
    (∀ K, rsakpg1_crt R s nBits e primes m even = some (some (P, K)) → Good (.crt K)) := by
  refine ⟨fun K h => ?_, fun K h => ?_, fun K h => ?_⟩ <;> obtain ⟨v, hv, o⟩ := finish h <;>
    obtain ⟨-, rfl, hv⟩ := (rsakpg1_sound hp hv).1 v rfl <;> obtain ⟨hv, l, -⟩ := valid_iff_Fips186.1 hv <;>
    obtain ⟨⟨_, a, a'⟩, ⟨_, b, b'⟩, _, c, c'⟩ := v.formats m hv
  exacts [by cases a.symm.trans o; exact ⟨l, rfl, _, _, a'⟩, by cases b.symm.trans o; exact ⟨l, rfl, _, _, b'⟩,
    by cases c.symm.trans o; exact ⟨l, rfl, _, _, c'⟩]

/-- 6.3.2. -/
theorem rsakpg2_valid {eBits RBG} {primes : ℕ → Primes} {m even P} (hp : ∀ e, (primes e).Sound nBits e) :
    let Good (K : PrivateKey) := len P.n = nBits ∧ len P.e = eBits ∧ ∃ p q, KeyPair P p q K
    (∀ K, rsakpg2_basic R s nBits eBits RBG primes m even = some (some (P, K)) → Good (.basic K)) ∧
    (∀ K, rsakpg2_prime_factor R s nBits eBits RBG primes m even = some (some (P, K)) → Good (.primeFactor K)) ∧
    (∀ K, rsakpg2_crt R s nBits eBits RBG primes m even = some (some (P, K)) → Good (.crt K)) := by
  refine ⟨fun K h => ?_, fun K h => ?_, fun K h => ?_⟩ <;> obtain ⟨v, hv, o⟩ := finish h <;>
    obtain ⟨-, l', hv⟩ := (rsakpg2_sound hp hv).1 v rfl <;> obtain ⟨hv, l, -⟩ := valid_iff_Fips186.1 hv <;>
    obtain ⟨⟨_, a, a'⟩, ⟨_, b, b'⟩, _, c, c'⟩ := v.formats m hv
  exacts [by cases a.symm.trans o; exact ⟨l, l', _, _, a'⟩, by cases b.symm.trans o; exact ⟨l, l', _, _, b'⟩,
    by cases c.symm.trans o; exact ⟨l, l', _, _, c'⟩]

private theorem values {P K} (h : KeyPair P p q K) : ∃ v : Values, v.publicKey = P ∧ v.e = P.e ∧ v.p = p ∧ v.q = q ∧
    v.d = K.exponent ∧ inRange v.e ∧ inv v.e ((v.p.val - 1).lcm (v.q - 1)) = some v.d.val ∧
    2 ^ (len P.n / 2) < v.d.val := by
  obtain ⟨n, hp, hq, -, c⟩ := valid_iff.1 h.valid.2
  obtain ⟨a, -, -, -, -, b, c⟩ := of_decide_eq_true c
  exact ⟨⟨P.e, K.exponent, ⟨p, hp.pos⟩, ⟨q, hq.pos⟩, hp.two_le, hq.two_le⟩,
    congrArg (PublicKey.mk · P.e) (Subtype.ext n.symm), rfl, rfl, rfl, rfl, a, c, b.1⟩

private theorem outputs {P} {x : IfEnds (Option Values)} (m : Choice)
    (h : ∀ K, KeyPair P p q K → ∀ v : Values, v.e = P.e → v.p = p → v.q = q → inRange v.e →
      inv v.e ((v.p.val - 1).lcm (v.q - 1)) = some v.d.val → 2 ^ (len P.n / 2) < v.d.val → x = some (some v)) :
    (∀ K, KeyPair P p q (.basic K) → (· >>= (·.basic m)) <$> x = some (some (P, K))) ∧
    (∀ K, KeyPair P p q (.primeFactor K) → (· >>= (·.primeFactor m)) <$> x = some (some (P, K))) ∧
    (∀ K, KeyPair P p q (.crt K) → (· >>= (·.crt m)) <$> x = some (some (P, K))) := by
  refine ⟨fun K k => ?_, fun K k => ?_, fun K k => ?_⟩ <;> obtain ⟨v, rfl, a, rfl, rfl, d, b⟩ := values k <;>
    obtain ⟨⟨_, e₁, k₁⟩, ⟨_, e₂, k₂⟩, _, e₃, k₃⟩ := v.formats m (d ▸ k.valid.2) <;>
    rw [h _ k v a rfl rfl b.1 b.2.1 b.2.2] <;> refine congrArg some ?_
  exacts [e₁.trans (by cases k₁.unique k rfl; rfl), e₂.trans (by cases k₂.unique k rfl; rfl),
    e₃.trans (by cases k₃.unique k rfl; rfl)]

/-- 6.3.1: every valid key pair of an adequate length is the output for its factors. -/
theorem rsakpg1_complete {P : PublicKey} {primes : Primes} {m even} (hs : adequate R s (len P.n))
    (h : primes 0 = some (some (p, q))) :
    (∀ K, KeyPair P p q (.basic K) → rsakpg1_basic R s (len P.n) P.e primes m even = some (some (P, K))) ∧
    (∀ K, KeyPair P p q (.primeFactor K) → rsakpg1_prime_factor R s (len P.n) P.e primes m even = some (some (P, K))) ∧
    (∀ K, KeyPair P p q (.crt K) → rsakpg1_crt R s (len P.n) P.e primes m even = some (some (P, K))) :=
  outputs m fun _ _ v e hp hq a b c => by
    rw [rsakpg1, if_no (not_not.2 hs), dif_no (not_not.2 (e ▸ a))]
    exact rsakpg1.repeat_eq_some.2 ⟨e, 0, by rwa [hp, hq], by rwa [e] at b, c, nofun⟩

/-- 6.3.2. -/
theorem rsakpg2_complete {P : PublicKey} {RBG : Exponents (len P.e)} {primes : ℕ → Primes} {m even he}
    (hs : adequate R s (len P.n)) (hR : RBG 0 = some ⟨P.e, he⟩) (h : primes P.e 0 = some (some (p, q))) :
    (∀ K, KeyPair P p q (.basic K) → rsakpg2_basic R s (len P.n) _ RBG primes m even = some (some (P, K))) ∧
    (∀ K, KeyPair P p q (.primeFactor K) →
      rsakpg2_prime_factor R s (len P.n) _ RBG primes m even = some (some (P, K))) ∧
    (∀ K, KeyPair P p q (.crt K) → rsakpg2_crt R s (len P.n) _ RBG primes m even = some (some (P, K))) :=
  outputs m fun _ _ v e hp hq a b c => by
    have := Nat.le_log2 P.e.2.ne' (k := 16); have := Nat.log2_lt P.e.2.ne' (k := 256)
    rw [rsakpg2, if_no (not_not.2 hs), if_no (by simp only [inRange, e, decide_eq_true_eq] at a; unfold len; omega)]
    exact rsakpg2.repeat_eq_some.2 ⟨0, ⟨e ▸ he, by simpa only [e] using hR⟩, by rwa [e, hp, hq], b, c, nofun⟩

/-- 6.3: the method of FIPS 186-5, A.1.2, with successive seeds. -/
theorem sound_provablePrimes (H : Fips186.HashFunction) {seedlen} [Fips186.Takes H seedlen] (strength suits)
    (seed : ℕ → BitVec seedlen) :
    Primes.Sound (fun j => Fips186.provablePrimes H nBits e strength (seed j) suits) nBits e :=
  fun _ _ _ h => have ⟨a, b, c, _⟩ := Fips186.provablePrimes_success H h; ⟨a, b, c⟩

/-- 6.3: that of A.1.4. -/
theorem sound_provableWithProvable (H : Fips186.HashFunction) {seedlen} [Fips186.Takes H seedlen]
    (strength l₁ l₂ l₃ l₄ suits lengths) (seed : ℕ → BitVec seedlen) : Primes.Sound
      (fun j => Fips186.provableWithProvable H nBits e strength (seed j) l₁ l₂ l₃ l₄ suits lengths) nBits e :=
  fun _ _ _ h => have ⟨a, b, c, _⟩ := Fips186.provableWithProvable_success H h; ⟨a, b, c⟩

section
variable {a b : Fips186.Residue}

/-- 6.3: that of A.1.3, with tests that pass primes only, and with no residue other than 7. -/
theorem sound_probablePrimes (ha : ∀ c ∈ a, c.val = 7) (hb : ∀ c ∈ b, c.val = 7) (even)
    {DRBGp DRBGq : ℕ → Fips186.Candidates nBits} (hp : ∀ j i w, (DRBGp j i).test w = some true → w.Prime)
    (hq : ∀ j i w, (DRBGq j i).test w = some true → w.Prime) :
    Primes.Sound (fun j => Fips186.probablePrimes nBits e a b (DRBGp j) (DRBGq j) even) nBits e := fun _ _ _ h =>
  have ⟨⟨_, p₁⟩, ⟨_, q₁⟩, _, _, p₂, q₂, c⟩ := Fips186.probablePrimes_success h
  ⟨hp _ _ _ p₁, hq _ _ _ q₁, c (p₂.resolve_right fun ⟨c, m, h, _⟩ => h (ha c m))
    (q₂.resolve_right fun ⟨c, m, h, _⟩ => h (hb c m))⟩

variable {startsp : ℕ → Fips186.Starts nBits} {startsq : ℕ → ℕ → Fips186.Starts nBits}
  (hp : ∀ j i m w, (startsp j i).test m w = some true → w.Prime)
  (hq : ∀ j i k m w, (startsq j i k).test m w = some true → w.Prime)
include hp hq

/-- 6.3: that of A.1.5, with tests that pass primes only. -/
theorem sound_probableWithProvable (H : Fips186.HashFunction) {seedlen} [Fips186.Takes H seedlen]
    (strength l₁ l₂ l₃ l₄ suits lengths) (seed : ℕ → BitVec seedlen) :
    Primes.Sound (fun j => Fips186.probableWithProvable H nBits e strength (seed j) a b l₁ l₂ l₃ l₄
      (startsp j) (startsq j) suits lengths) nBits e := fun _ _ _ h =>
  have ⟨⟨c, _, _, _, _, _, _, _, ⟨_, p⟩, _, q⟩, _⟩ := Fips186.probableWithProvable_success H h
  ⟨hp _ _ _ _ p, hq _ _ _ _ _ q, c⟩

/-- 6.3: that of A.1.6. -/
theorem sound_probableWithProbable {l₁ l₂ l₃ l₄} (even lengths) (Xp₁ : ℕ → Fips186.Search l₁)
    (Xp₂ : ℕ → Fips186.Search l₂) (Xq₁ : ℕ → ℕ → Fips186.Search l₃) (Xq₂ : ℕ → ℕ → Fips186.Search l₄) :
    Primes.Sound (fun j => Fips186.probableWithProbable nBits e a b (Xp₁ j) (Xp₂ j) (startsp j)
      (Xq₁ j) (Xq₂ j) (startsq j) even lengths) nBits e := fun _ _ _ h =>
  have ⟨⟨c, _, _, _, _, _, _, _, ⟨_, p⟩, _, q⟩, _⟩ := Fips186.probableWithProbable_success h
  ⟨hp _ _ _ _ p, hq _ _ _ _ _ q, c⟩

end

/-- 6.2.2: a key pair of 2048 bits in each format. -/
theorem KeyPair.witness : ∃ P p q K₁ K₂ K₃, len P.n = 2048 ∧ P.e.val = 65537 ∧
    KeyPair P p q (.basic K₁) ∧ KeyPair P p q (.primeFactor K₂) ∧ KeyPair P p q (.crt K₃) := by
  obtain ⟨n, d, p, q, h⟩ := Fips186.KeyPair.witness
  obtain ⟨h, l, -⟩ := valid_iff_Fips186.1 h
  obtain ⟨rfl, hp, hq, -, c⟩ := valid_iff.1 h
  have := (criteria_iff.1 c).2.2.2.2.2.1.1
  let v : Values := ⟨⟨65537, by omega⟩, ⟨d, Nat.zero_lt_of_lt this⟩, ⟨p, hp.pos⟩, ⟨q, hq.pos⟩, hp.two_le, hq.two_le⟩
  obtain ⟨⟨_, -, a⟩, ⟨_, -, b⟩, _, -, c⟩ := v.formats (fun _ _ => ⟨2, by omega⟩) h
  exact ⟨_, _, _, _, _, _, l, rfl, a, b, c⟩

end Standards.Sp80056b
