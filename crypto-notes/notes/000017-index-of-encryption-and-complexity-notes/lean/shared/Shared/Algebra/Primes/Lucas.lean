import Mathlib

/-! Consequences of Lucas's theorem, by which a binomial coefficient modulo a prime is computed digit by digit. -/

open Finset

namespace Choose

variable {n k p : ℕ} [hp : Fact p.Prime]

/-- Lucas's theorem. Only the digits of `n` up to the length of `k` matter. -/
theorem lucas_theorem_of_lt {a : ℕ} (hk : k < p ^ a) :
    n.choose k ≡ ∏ i ∈ range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
  have h := choose_modEq_choose_mul_prod_range_choose (n := n) (k := k) (p := p) a
  rw [Nat.div_eq_of_lt hk, Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  exact Int.natCast_modEq_iff.1 (by exact_mod_cast h)

/-- For `k < p ^ a`, the function `n ↦ choose n k` has period `p ^ a` modulo `p`. -/
theorem choose_modEq_choose_mod_pow {a : ℕ} (hk : k < p ^ a) : n.choose k ≡ (n % p ^ a).choose k [MOD p] := by
  refine (lucas_theorem_of_lt hk).trans (.trans (congrArg (· % p) (prod_congr rfl fun i hi => ?_))
    (lucas_theorem_of_lt hk).symm)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
  rw [Nat.add_assoc, Nat.pow_add p i, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

/-- Modulo `p`, `choose n (p ^ a)` is the digit of `n` that is worth `p ^ a`. -/
theorem choose_pow_modEq_div (a : ℕ) : n.choose (p ^ a) ≡ n / p ^ a [MOD p] := by
  induction a generalizing n with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    refine choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [Nat.pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.out.pos, Nat.choose_zero_right, one_mul,
      ← Nat.div_div_eq_div_mul]
    exact ih

/-- A binomial coefficient is nonzero modulo `p` exactly when no digit of `k` exceeds that of `n`. -/
theorem not_dvd_choose_iff : ¬p ∣ n.choose k ↔ ∀ i, k / p ^ i % p ≤ n / p ^ i % p := by
  have hk : k < p ^ k := Nat.lt_pow_self hp.out.one_lt
  rw [(lucas_theorem_of_lt hk).dvd_iff dvd_rfl, hp.out.prime.dvd_finsetProd_iff]
  constructor
  · intro h i
    by_contra! g
    refine h ⟨i, mem_range.2 ?_, by simp [Nat.choose_eq_zero_of_lt g]⟩
    by_contra! hi
    simp [Nat.div_eq_of_lt (hk.trans_le (Nat.pow_le_pow_right hp.out.pos hi))] at g
  · rintro h ⟨i, -, g⟩
    exact hp.out.coprime_iff_not_dvd.1 (hp.out.coprime_choose_of_lt (Nat.mod_lt _ hp.out.pos) (h i)) g

end Choose
