import Standards.Rfc5297.Lemmas
import Theorems.Field
import Theorems.Sp80038d

/-! What RFC 5297 asserts of doubling: it is multiplication by x modulo a primitive polynomial. -/
namespace Standards.Rfc5297
open Polynomial

theorem modulus_eq : modulus 0x87#128 = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 :=
  Sp80038d.polynomialOfBits_R.2.symm.trans Sp80038d.polynomialOfBits_R.1

/-- The rightmost bit of a string is the coefficient of `X^0`, so that `0…010` is `X`. -/
theorem polynomial_dbl (S : Sp80038a.Block 128) : polynomialOfBits (dbl S).reverse =
    polynomialOfBits S.reverse * X %ₘ (X ^ 128 + X ^ 7 + X ^ 2 + X + 1) := by
  have bits (x : BitVec 128) : polynomialOfBits (bitsMsb x).reverse = polynomial x := by
    rw [bitsMsb, Vector.reverse_reverse, Sp80038d.polynomialOfBits_eq, Sp80038d.value_bitsLsb]
  obtain ⟨x, rfl⟩ : ∃ x, bitsMsb x = S := ⟨_, bitsMsb_natOfBitsMsb S⟩
  rw [dbl_bitsMsb, bits, bits, ← modulus_eq]
  refine ((modByMonic_eq_self_iff (monic_modulus _)).2 ((degree_polynomial _).trans_eq (degree_modulus 0x87#128).symm)).symm.trans ?_
  exact modByMonic_eq_of_dvd_sub (monic_modulus _)
    (AdjoinRoot.mk_eq_mk.1 ((residue_double ..).trans (by rw [mul_comm, map_mul, AdjoinRoot.mk_X]; rfl)))

private def power : ℕ → BitVec 128 := iterate (fun b c => multiple 0x87#128 b c.toNat 128) 1 (double 0x87#128 1)

private theorem power_eq_one (k : ℕ) : AdjoinRoot.root (modulus 0x87#128) ^ k = 1 ↔ power k = 1 := by
  have one := residue_one 0x87#128 (by decide)
  rw [← (residue_bijective 0x87#128).1.eq_iff, one, power, iterate_induction
    (fun k y => residue 0x87#128 y = AdjoinRoot.root _ ^ k) (by rw [one, pow_zero])
    (by rw [residue_double, one, mul_one, pow_one]) (fun _ _ _ _ ha hb => by rw [residue_mul, ha, hb, pow_add]) k]

attribute [local irreducible] power

private def factors : List ℕ := [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721]

private theorem prime_factors : ∀ p ∈ factors, p.Prime := fun p hp => pratt_sound
  (l := [(67280421310721, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 373, 2998279]),
    (6700417, 5, [2, 2, 2, 2, 2, 2, 2, 3, 17449]), (2998279, 3, [2, 3, 3, 166571]),
    (274177, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17]), (166571, 2, [2, 5, 16657]), (65537, 3, List.replicate 16 2),
    (17449, 14, [2, 2, 2, 3, 727]), (16657, 5, [2, 2, 2, 2, 3, 347]), (727, 5, [2, 3, 11, 11]),
    (641, 3, [2, 2, 2, 2, 2, 2, 2, 5]), (373, 2, [2, 2, 3, 31]), (347, 2, [2, 173]), (257, 3, List.replicate 8 2),
    (173, 2, [2, 2, 43]), (47, 5, [2, 23]), (43, 3, [2, 3, 7]), (31, 3, [2, 3, 5]), (23, 5, [2, 11]),
    (17, 3, [2, 2, 2, 2]), (11, 2, [2, 5]), (7, 3, [2, 3]), (5, 2, [2, 2]), (3, 2, [2]), (2, 1, [])])
  (by decide +kernel) p (by revert p; decide +kernel)

private theorem powers : ∀ p ∈ factors, power (factors.prod / p) ≠ 1 := by decide +kernel

/-- The polynomial is irreducible, and its root generates the multiplicative group of the field. -/
theorem primitive : Irreducible (X ^ 128 + X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
    orderOf (AdjoinRoot.root (X ^ 128 + X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X])) = 2 ^ 128 - 1 := by
  refine ⟨Sp80038d.polynomialOfBits_R.1 ▸ Sp80038d.irreducible_R, ?_⟩
  rw [← modulus_eq]
  rw [show 2 ^ 128 - 1 = factors.prod by decide +kernel]
  refine orderOf_eq_of_pow_and_pow_div_prime (List.prod_pos fun q e => (prime_factors q e).pos)
    ((power_eq_one _).2 (by decide +kernel)) fun q hq hd => mt (power_eq_one _).1 (powers q ?_)
  obtain ⟨p, hp, hd⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (prime_factors p hp)).1 hd]

end Standards.Rfc5297
