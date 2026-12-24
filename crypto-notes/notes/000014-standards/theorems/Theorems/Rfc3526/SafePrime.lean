import Theorems.Curve.Jacobian
import Mathlib.FieldTheory.Finite.Basic

/-! Safe primes, and the orders of the residues modulo them. -/
namespace Standards

/-- RFC 7919, Appendix A: `p` and `q = (p - 1) / 2` are prime. -/
structure SafePrime (p : ℕ) : Prop where
  prime : p.Prime
  half : ((p - 1) / 2).Prime

/-- `p` is a safe prime, and `g` generates the subgroup of order `q = (p - 1) / 2`. -/
structure SafeGroup (p g : ℕ) : Prop extends SafePrime p where
  order : orderOf (g : ZMod p) = (p - 1) / 2

theorem SafePrime.eq {p : ℕ} (h : SafePrime p) : p = 2 * ((p - 1) / 2) + 1 := by
  have := h.half.two_le
  have := h.prime.eq_two_or_odd
  omega

/-- A residue other than 0, 1 and -1 has order `q` or `2 q`. -/
theorem SafePrime.orderOf_eq {p : ℕ} (h : SafePrime p) {y : ZMod p} (h0 : y ≠ 0) (h2 : y ^ 2 ≠ 1) :
    orderOf y = (p - 1) / 2 ∨ orderOf y = p - 1 := by
  have := Fact.mk h.prime
  have e : p - 1 = 2 * ((p - 1) / 2) := by have := h.eq; omega
  obtain ⟨a, b, ha, hb, e'⟩ := exists_dvd_and_dvd_of_dvd_mul (e ▸ ZMod.orderOf_dvd_card_sub_one h0)
  obtain rfl | rfl := (Nat.dvd_prime h.half).1 hb
  · exact absurd (orderOf_dvd_iff_pow_eq_one.1 (by simpa [e'] using ha)) h2
  · obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).1 ha <;> omega

/-- Square and double over the bits of `k` below position `i`, in a form that the kernel evaluates quickly. -/
def powTwo (n k : ℕ) : (i r : ℕ) → ℕ
  | 0, r => r
  | i + 1, r => seq (r * r * (1 + k >>> i % 2) % n) (powTwo n k i)

theorem powTwo_modEq (n k : ℕ) : ∀ (i r : ℕ), r ≡ 2 ^ (k >>> i) [MOD n] → powTwo n k i r ≡ 2 ^ k [MOD n]
  | 0, _, h => h
  | i + 1, r, h => by
    rw [powTwo, seq_eq]
    refine powTwo_modEq n k i _ ((Nat.mod_modEq ..).trans ?_)
    have e : k >>> i = k >>> (i + 1) + k >>> (i + 1) + k >>> i % 2 := by rw [Nat.shiftRight_succ]; omega
    conv_rhs => rw [e, pow_add, pow_add]
    obtain e | e := Nat.mod_two_eq_zero_or_one (k >>> i) <;> rw [e] <;> exact (h.mul h).mul_right _

/-- If `q` is prime and `2 ^ q = 1` modulo `p = 2 q + 1`, then 2 has order `q` modulo every prime factor `l` of `p`. So
`l > p / 2`, which leaves `l = p`. -/
theorem safeGroup_two {p q : ℕ} (hq : q.Prime) (h : p = 2 * q + 1 ∧ powTwo p q (q.log2 + 1) 1 = 1) :
    SafeGroup p 2 := by
  obtain ⟨rfl, h⟩ := h
  have key {l : ℕ} [Fact l.Prime] (d : l ∣ 2 * q + 1) : orderOf ((2 : ℕ) : ZMod l) = q := by
    have := Fact.mk hq
    refine orderOf_eq_prime ?_ fun e => one_ne_zero (α := ZMod l) (by push_cast at e; linear_combination e)
    have := powTwo_modEq (2 * q + 1) q (q.log2 + 1) 1 (by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt Nat.lt_log2_self]; rfl)
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 ((h ▸ this).symm.of_dvd d)
  have hp : (2 * q + 1).Prime := by
    have hl := Nat.minFac_prime (n := 2 * q + 1) (by have := hq.pos; omega)
    have := Fact.mk hl
    have d := Nat.minFac_dvd (2 * q + 1)
    have h2 : ((2 : ℕ) : ZMod (2 * q + 1).minFac) ≠ 0 := fun e => by
      rw [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 e)] at d
      omega
    have le := Nat.le_of_dvd (by have := hl.two_le; omega) (key d ▸ ZMod.orderOf_dvd_card_sub_one h2)
    have := hl.two_le
    rwa [← Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega)] at hl
  have := Fact.mk hp
  have e : (2 * q + 1 - 1) / 2 = q := by omega
  exact ⟨⟨hp, e.symm ▸ hq⟩, e.symm ▸ key dvd_rfl⟩

end Standards
