import GoldreichFromLpn.Predicate

/-!
# The size of the predicate (Section 3.3)

The arity depends on the least prime above `3 ^ h`. To know its first digit it is enough to exhibit some prime just
above `3 ^ h`, and we choose primes that are easy to certify.
-/

namespace GoldreichFromLpn

variable {k r : ℕ}

/-- The predicate grows with the number of terms and with the number of errors. -/
theorem arity_mono {k' r' : ℕ} (hk : k ≤ k') (hr : r ≤ r') : arity k r ≤ arity k' r' := by
  have taller : height k r ≤ height k' r' :=
    Nat.sInf_le <| Set.mem_ofPred.2 <| le_trans (by gcongr) (height_spec k' r')
  have prime : sInf {p | p.Prime ∧ 3 ^ height k r ≤ p} ≤ sInf {p | p.Prime ∧ 3 ^ height k' r' ≤ p} :=
    Nat.sInf_le ((leastPrime_spec _).imp_right (Nat.pow_le_pow_right three_pos taller).trans)
  unfold arity voters
  gcongr

theorem height_eq (h : ℕ) (least : ∀ i ≤ h, 6 * r * k * (2 ^ i * (i + 1) ^ Nat.log 2 r) ≤ 3 ^ i ↔ i = h) :
    height k r = h :=
  IsLeast.csInf_eq ⟨(least h le_rfl).2 rfl, fun i tall => not_lt.1 fun lt => lt.ne ((least i lt.le).1 tall)⟩

theorem smallest_predicate : SmallestPredicate := by
  have h : height 3 1 = 8 := height_eq 8 (by decide +kernel)
  have p : sInf {p | p.Prime ∧ 3 ^ 8 ≤ p} = 6563 := IsLeast.csInf_eq ⟨by norm_num, fun p ⟨prime, le⟩ => by
    by_contra! lt
    interval_cases p <;> norm_num at prime⟩
  have T : voters 3 1 = 26253 := by rw [voters, h, p]
  exact ⟨h, T, by rw [arity, T, h]; norm_num, fun _ hk _ hr => arity_mono hk hr⟩

/-- Any prime `p ≥ 3 ^ h` confines the arity to an interval, and it is enough that both ends round alike. -/
theorem round_arity {h p e : ℕ} {digit : ℤ} (eq : height k r = h) (prime : p.Prime) (above : 3 ^ h ≤ p)
    (ends : ∀ q ∈ [3 ^ h, p], round (((4 * r * q + 2 * r - 1) * 4 ^ h * (k * (k - 1)) : ℕ) / 10 ^ e : ℚ) = digit) :
    round (arity k r / 10 ^ e : ℚ) = digit := by
  have low := (leastPrime_spec (3 ^ h)).2
  have high : sInf {p | p.Prime ∧ 3 ^ h ≤ p} ≤ p := Nat.sInf_le ⟨prime, above⟩
  rw [arity, voters, eq]
  generalize sInf {p | p.Prime ∧ 3 ^ h ≤ p} = q at low high
  refine le_antisymm (le_of_le_of_eq ?_ (ends p (by simp))) (le_of_eq_of_le (ends (3 ^ h) (by simp)).symm ?_) <;>
    rw [round_eq, round_eq] <;> gcongr

/-- Lucas's test, when `p - 1` has no prime factor above 7. -/
theorem prime_of_smooth (p : ℕ) (a : ZMod p) (smooth : p - 1 ∣ 210 ^ 20) (fermat : a ^ (p - 1) = 1)
    (order : ∀ q ∈ [2, 3, 5, 7], a ^ ((p - 1) / q) ≠ 1) : p.Prime :=
  lucas_primality p a fermat fun q prime dvd => order q <| by
    simpa using (Nat.mem_primeFactorsList (n := 210) (by norm_num)).2 ⟨prime, prime.dvd_of_dvd_pow (dvd.trans smooth)⟩

/-- **Table 1.** -/
theorem table_of_arities : TableOfArities := by
  obtain ⟨second, third, fourth⟩ : Nat.Prime 44651251 ∧ Nat.Prime 23066015625001 ∧ Nat.Prime 36585180721152000001 := by
    refine ⟨prime_of_smooth _ 2 ?_ ?_ ?_, prime_of_smooth _ 14 ?_ ?_ ?_, prime_of_smooth _ 19 ?_ ?_ ?_⟩
    all_goals
      simp only [List.forall_mem_cons, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char <;> decide +kernel
  refine ⟨fun column mem => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, fun r ⟨one, tolerant⟩ => ?_⟩ <;>
      by_contra! fewer <;> interval_cases r <;> norm_num at tolerant
  refine ⟨round_arity (p := 6563) (height_eq 8 ?_) (by norm_num) ?_ ?_, round_arity (height_eq 16 ?_) second ?_ ?_,
    round_arity (height_eq 28 ?_) third ?_ ?_, round_arity (height_eq 41 ?_) fourth ?_ ?_⟩ <;> decide +kernel

end GoldreichFromLpn
