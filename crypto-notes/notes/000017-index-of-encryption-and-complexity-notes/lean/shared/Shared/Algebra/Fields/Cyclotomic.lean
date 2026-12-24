import Shared.Algebra.Fields.Subfields

/-! Explicit irreducible polynomials. The cyclotomic polynomial of a prime power is irreducible over the field with `q`
elements if `q` is a primitive root modulo that prime power. So `X ^ (2 * 3 ^ k) + X ^ 3 ^ k + 1` is irreducible modulo 2. -/

noncomputable section

open Finset Polynomial

/-- For an odd prime `ℓ`, raising to the power `ℓ` moves a number exactly one step closer to 1. -/
theorem Nat.exists_one_add_mul_pow_prime_pow {ℓ a : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (ha : ¬ℓ ∣ a) (k : ℕ) :
    ∃ b, ¬ℓ ∣ b ∧ (1 + ℓ * a) ^ ℓ ^ k = 1 + ℓ ^ (k + 1) * b := by
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := ℓ) (v := ℓ) hℓ dvd_rfl
    (by rw [Nat.cast_id, ← pow_three']; exact pow_dvd_pow _ (lt_of_le_of_ne hℓ.two_le h2.symm)) a k
  exact ⟨a + ℓ * y, fun e => ha ((Nat.dvd_add_left (dvd_mul_right _ _)).1 e), hy⟩

/-- A primitive root modulo the square of an odd prime is a primitive root modulo all its powers. -/
theorem Nat.totient_dvd_of_pow_modEq_one {ℓ q a : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (ha : ¬ℓ ∣ a) (hq : q ^ (ℓ - 1) = 1 + ℓ * a)
    (hmin : ∀ r < ℓ - 1, q ^ r % ℓ = 1 % ℓ → r = 0) (k : ℕ) {n : ℕ} (h : q ^ n ≡ 1 [MOD ℓ ^ (k + 1)]) : (ℓ - 1) * ℓ ^ k ∣ n := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, ← ZMod.natCast_eq_natCast_iff, ← Nat.div_add_mod n (ℓ - 1), pow_add, pow_mul, hq] at h
    rw [_root_.pow_zero, mul_one]
    exact Nat.dvd_of_mod_eq_zero (hmin _ (Nat.mod_lt _ (Nat.sub_pos_of_lt hℓ.one_lt))
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h)))
  | succ k ih =>
    obtain ⟨m, rfl⟩ := ih (h.of_dvd (pow_dvd_pow _ (Nat.le_succ _)))
    obtain ⟨b, hb, e⟩ := Nat.exists_one_add_mul_pow_prime_pow hℓ h2 ha k
    have hlin (j : ℕ) : ∃ c, (1 + ℓ ^ (k + 1) * b) ^ j = 1 + ℓ ^ (k + 1) * (j * b + ℓ * c) := by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨c, hc⟩ := ih
        exact ⟨c + ℓ ^ k * b * (j * b + ℓ * c), by rw [_root_.pow_succ _ j, hc]; ring⟩
    obtain ⟨c, hc⟩ := hlin m
    rw [pow_mul, pow_mul, hq, e, hc] at h
    have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).1 h.symm
    rw [Nat.add_sub_cancel_left, _root_.pow_succ ℓ (k + 1), Nat.mul_dvd_mul_iff_left (Nat.pow_pos hℓ.pos),
      Nat.dvd_add_left (dvd_mul_right _ _), hℓ.dvd_mul] at hd
    rw [_root_.pow_succ, ← mul_assoc]
    exact mul_dvd_mul_left _ (hd.resolve_right hb)

namespace FiniteField

variable {K : Type*} [Field K] [Fintype K]

/-- The degree of a primitive `m`-th root of unity is the order of `q` modulo `m`. -/
theorem natDegree_eq_orderOf {L : Type*} [Field L] [Algebra K L] {f : K[X]} (hf : Irreducible f) {x : L}
    (hx : aeval x f = 0) {m : ℕ} (hm : m ≠ 0) (h : IsPrimitiveRoot x m) : f.natDegree = orderOf (Fintype.card K : ZMod m) := by
  have key (n : ℕ) : f.natDegree ∣ n ↔ orderOf (Fintype.card K : ZMod m) ∣ n := by
    rw [← pow_card_pow_eq_self_iff_of_aeval_eq_zero hf hx, orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow,
      ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff, h.eq_orderOf, ← (h.isOfFinOrder hm).pow_eq_pow_iff_modEq, pow_one]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

theorem isPrimitiveRoot_of_sum_pow_eq_zero {L : Type*} [Field L] {ℓ k : ℕ} (hℓ : ℓ.Prime) (h0 : (ℓ : L) ≠ 0) {x : L}
    (hx : ∑ j ∈ range ℓ, (x ^ ℓ ^ k) ^ j = 0) : IsPrimitiveRoot x (ℓ ^ (k + 1)) := by
  have := Fact.mk hℓ
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (fun e => h0 (by simpa [e] using hx)) ?_)
  rw [pow_succ, pow_mul, ← sub_eq_zero, ← geom_sum_mul, hx, zero_mul]

/-- Every irreducible factor of the cyclotomic polynomial of `ℓ ^ (k + 1)` has the order of `q` as its degree. -/
theorem natDegree_eq_orderOf_of_dvd {ℓ k : ℕ} (hℓ : ℓ.Prime) (h0 : (ℓ : K) ≠ 0) {f : K[X]} (hf : Irreducible f)
    (h : f ∣ ∑ j ∈ range ℓ, (X ^ ℓ ^ k) ^ j) : f.natDegree = orderOf (Fintype.card K : ZMod (ℓ ^ (k + 1))) := by
  have := Fact.mk hf
  have hx : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  refine natDegree_eq_orderOf hf hx (pow_ne_zero _ hℓ.ne_zero) (isPrimitiveRoot_of_sum_pow_eq_zero hℓ ?_ ?_)
  · rw [← map_natCast (algebraMap K (AdjoinRoot f))]; exact (_root_.map_ne_zero _).2 h0
  · simpa only [map_sum, map_pow, aeval_X] using aeval_eq_zero_of_dvd_aeval_eq_zero h hx

omit [Fintype K] in
theorem natDegree_sum_X_pow_pow {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) :
    (∑ j ∈ range ℓ, (X ^ ℓ ^ k) ^ j : K[X]).natDegree = (ℓ - 1) * ℓ ^ k := by
  have h := geom_sum_mul (X ^ ℓ ^ k : K[X]) ℓ
  rw [← pow_mul X _ ℓ, ← C_1] at h
  have hne := h ▸ X_pow_sub_C_ne_zero (Nat.mul_pos (Nat.pow_pos hℓ) hℓ) (1 : K)
  have hd := congrArg natDegree h
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at hd
  rw [Nat.sub_mul, mul_comm ℓ]
  omega

/-- The cyclotomic polynomial of `ℓ ^ (k + 1)` is irreducible if `q` is a primitive root modulo that number. -/
theorem irreducible_sum_X_pow_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (h0 : (ℓ : K) ≠ 0)
    (h : ∀ n, Fintype.card K ^ n ≡ 1 [MOD ℓ ^ (k + 1)] → (ℓ - 1) * ℓ ^ k ∣ n) :
    Irreducible (∑ j ∈ range ℓ, (X ^ ℓ ^ k) ^ j : K[X]) := by
  have hd := natDegree_sum_X_pow_pow (K := K) hℓ.pos k
  have hpos := hd ▸ Nat.mul_pos (Nat.sub_pos_of_lt hℓ.one_lt) (Nat.pow_pos (n := k) hℓ.pos)
  have hne := ne_zero_of_natDegree_gt hpos
  obtain ⟨f, hf, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos _ hpos) hne
  refine (associated_of_dvd_of_natDegree_le hdvd hne ?_).irreducible hf
  rw [hd]
  refine Nat.le_of_dvd hf.natDegree_pos (h _ ?_)
  rw [← ZMod.natCast_eq_natCast_iff, natDegree_eq_orderOf_of_dvd hℓ h0 hf hdvd, Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one]

end FiniteField

open FiniteField

theorem Polynomial.irreducible_trinomial_two (k : ℕ) : Irreducible (X ^ (2 * 3 ^ k) + X ^ 3 ^ k + 1 : (ZMod 2)[X]) := by
  have h := irreducible_sum_X_pow_pow (K := ZMod 2) (k := k) Nat.prime_three (by decide) fun n hn =>
    Nat.totient_dvd_of_pow_modEq_one (q := 2) (a := 1) Nat.prime_three (by decide) (by decide) rfl (by decide) k hn
  convert h using 1
  simp only [sum_range_succ, sum_range_zero]
  ring

theorem Polynomial.natDegree_trinomial {R : Type*} [Semiring R] [Nontrivial R] {u : ℕ} (hu : 0 < u) :
    (X ^ (2 * u) + X ^ u + 1 : R[X]).natDegree = 2 * u := by
  rw [← C_1, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt (by simp only [natDegree_X_pow]; omega), natDegree_X_pow]

theorem Polynomial.monic_trinomial {R : Type*} [Semiring R] [Nontrivial R] {u : ℕ} (hu : 0 < u) :
    (X ^ (2 * u) + X ^ u + 1 : R[X]).Monic := by
  rw [Monic, leadingCoeff, natDegree_trinomial hu, coeff_add, coeff_add, coeff_X_pow_self, coeff_X_pow, coeff_one,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]

/-- The cyclotomic polynomial of a power of five is irreducible over the fields with two and with three elements. -/
theorem Polynomial.irreducible_sum_X_pow_five {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 2 ∨ Fintype.card K = 3)
    (k : ℕ) : Irreducible (∑ j ∈ range 5, (X ^ 5 ^ k) ^ j : K[X]) := by
  have h5 : Nat.Prime 5 := by decide
  have hc := cast_card_eq_zero K
  refine irreducible_sum_X_pow_pow h5 (fun e => one_ne_zero (α := K) ?_) fun n hn => ?_ <;> rcases hK with hK | hK
  · rw [hK] at hc; push_cast at hc e; linear_combination e - 2 * hc
  · rw [hK] at hc; push_cast at hc e; linear_combination 2 * hc - e
  · exact Nat.totient_dvd_of_pow_modEq_one (q := 2) (a := 3) h5 (by decide) (by decide) rfl (by decide) k (hK ▸ hn)
  · exact Nat.totient_dvd_of_pow_modEq_one (q := 3) (a := 16) h5 (by decide) (by decide) rfl (by decide) k (hK ▸ hn)
