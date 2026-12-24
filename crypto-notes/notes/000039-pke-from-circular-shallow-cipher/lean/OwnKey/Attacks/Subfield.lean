import OwnKey.Attacks.Subfield.LowBit
import OwnKey.Attacks.Subfield.Trace
import OwnKey.Statements.Assumptions
import Shared.Algebra.Fields.Subfields
import Shared.Complexity.Math.Roots
import Shared.LinearAlgebra.GrowthTactic

/-! # Inversion: chosen plaintexts from a subfield (Section 11)

If n is a power of two, the field of 2^n elements has a subfield K of polynomial size e², with e ≥ 4n. Ask for the
ciphertexts of all its elements. If k lies outside K, which is almost certain, then their low bits satisfy a relation of
low degree (`Trace`). Uniform bits rarely have such a relation, and a small circuit detects it (`Relation`). -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter Module
open Fintype (card)

variable {n t d : ℕ} {ε : ℝ}

/-- For e = 2^t ≥ 4n, the three polynomials have at most about 3e²/4 bits in all, and they must explain e² bits. -/
private theorem relations_are_few (divides : n = (t + t) * d) (n_large : 8 ≤ n) (e_large : 4 * n ≤ 2 ^ t) :
    (t + t) * ((2 ^ t + 1) * d + 1) * 3 + ((2 ^ t + 1) * d + 1) + n ≤ 2 ^ (t + t) := by
  obtain ⟨t_pos, d_pos⟩ : t + t ≠ 0 ∧ d ≠ 0 := mul_ne_zero_iff.1 (by omega)
  have t_le : t + t ≤ n := divides ▸ Nat.le_mul_of_pos_right _ (by omega)
  have d_le : 2 * d ≤ n := divides ▸ Nat.mul_le_mul_right d (by omega)
  rw [pow_add]
  generalize 2 ^ t = e at *
  linarith [congrArg (e * ·) divides, Nat.mul_le_mul_left e d_le, Nat.mul_le_mul_left e e_large,
    Nat.mul_le_mul_right n (show 32 ≤ e by omega)]

/-- The attack at one length, with the subfield of q = 2^(2t) elements. Its advantage falls short of 1 in three ways:
uniform bits may have a relation, k may lie in the subfield, and the bits of a permutation are not quite uniform. -/
theorem subfield_attack (basis : Basis (Fin n) F2 (GaloisField 2 n)) (divides : n = (t + t) * d) (n_large : 8 ≤ n)
    (e_large : 4 * n ≤ 2 ^ t)
    (secure : law (mixedCipher (inversion basis)) ≈[(2 ^ (t + t)) ^ 24, ε] randomPermutation n) :
    1 - ε ≤ 1 / 2 ^ n + (2 ^ (t + t) : ℕ) / 2 ^ n + (2 ^ (t + t) : ℕ) ^ 2 / 2 ^ n := by
  have pos : 0 < n := by omega
  have t_pos : t + t ≠ 0 := left_ne_zero_of_mul (divides ▸ pos.ne')
  have few := relations_are_few divides n_large e_large
  -- The subfield.
  let K := GaloisField 2 (t + t)
  let F := GaloisField 2 n
  have size : card K = 2 ^ (t + t) := GaloisField.fintype_card 2 _ t_pos
  have power : card F = card K ^ d := by rw [GaloisField.fintype_card 2 n pos.ne', size, ← pow_mul, ← divides]
  let _ : Algebra K F := (FiniteField.nonempty_ringHom_of_card_eq_pow power).some.toAlgebra
  have index : finrank K F = d := Nat.pow_right_injective Fintype.one_lt_card (card_eq_pow_finrank.symm.trans power)
  -- The test accepts the cipher if k lies outside the subfield,
  obtain ⟨test, small, decides⟩ :=
    exists_test_for_polynomialRelation (K := K) (D := (2 ^ t + 1) * d + 1) (2 ^ t) (by omega)
  have accepts (k : Str n) (b : F2) (outside : ∀ x, k ≠ basis.equivFun (algebraMap K F x)) :
      test (fun x => inversion basis (basis.equivFun (algebraMap K F x) + k) ⟨0, pos⟩ + b) = 1 := by
    obtain ⟨k, rfl⟩ := basis.equivFun.surjective k
    obtain ⟨A, B, A_degree, B_degree, defined, trace⟩ := inverse_bit_is_trace_of_fraction K
      (basis.coord ⟨0, pos⟩).toAddMonoidHom b fun x => ne_of_apply_ne _ (outside x)
    rw [index] at A_degree B_degree
    have relation := hasPolynomialRelation_of_trace_of_fraction (K := K) (GaloisField.finrank 2 t_pos) A_degree B_degree
      defined
    simp only [decides, inversion, ← map_add, LinearEquiv.symm_apply_apply]
    simpa [← trace] using relation
  -- but it rarely accepts uniform bits.
  have rare : (unif (K → F2)).pr (test · = 1) ≤ 1 / 2 ^ n := by
    refine (Law.pr_congr _ decides).trans_le (pr_hasPolynomialRelation_le.trans ?_)
    rw [size, div_le_div_iff₀ (by positivity) (by positivity), one_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul 2,
      ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two few
  rw [← size] at secure ⊢
  linarith [low_bit_test secure pos (basis.equivFun.injective.comp (algebraMap K F).injective) small accepts]

/-- If n is a power of two, then every smaller power of two is the degree of a subfield, and one of them has the right
size. -/
private theorem exists_subfield_degree {u : ℕ} (large : 8 ≤ u) :
    ∃ t d, 2 ^ u = (t + t) * d ∧ 4 * 2 ^ u ≤ 2 ^ t ∧ 2 ^ (t + t) ≤ (2 ^ u) ^ 5 := by
  obtain ⟨v, lower, upper⟩ := exists_le_pow_le_mul (x := u + 2) one_lt_two (by omega)
  have room : 5 * u ≤ 2 ^ u := by
    clear lower upper
    induction u, large using Nat.le_induction <;> omega
  obtain ⟨d, divides⟩ : 2 ^ (v + 1) ∣ 2 ^ u := pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right one_lt_two).1 (by omega))
  refine ⟨2 ^ v, d, by rw [divides]; ring, le_of_eq_of_le (by ring) (Nat.pow_le_pow_right two_pos lower), ?_⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by omega)

theorem inversion_fails_at_powers_of_two : Statements.InversionFailsAtPowersOfTwo := by
  refine ⟨5 * 24, fun ε below => ?_⟩
  have vanishes : Tendsto (fun n : ℕ => (1 / 2 ^ n + n ^ 5 / 2 ^ n + (n ^ 5) ^ 2 / 2 ^ n : ℝ)) atTop (nhds 0) := by
    growth
  filter_upwards [vanishes.eventually (gt_mem_nhds (sub_pos.2 below)), eventually_ge_atTop (2 ^ 8)] with n small large
  rintro ⟨u, rfl⟩ basis secure
  obtain ⟨t, d, divides, lower, upper⟩ := exists_subfield_degree ((Nat.pow_le_pow_iff_right one_lt_two).1 large)
  have size : (2 ^ (t + t)) ^ 24 ≤ (2 ^ u) ^ (5 * 24) := pow_le_pow_mul upper 24
  refine small.not_ge ((subfield_attack basis divides (by omega) lower (secure.mono size le_rfl)).trans ?_)
  gcongr <;> exact_mod_cast upper

end OwnKey
