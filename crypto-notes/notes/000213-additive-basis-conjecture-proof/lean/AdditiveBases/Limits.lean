import AdditiveBases.Conjecture
/-!
# 1 and 3. The limits of the theorem and of the method

Equal bases, the example for which `q - 1` bases do not suffice, other finite fields, and the modulus 6.
-/
noncomputable section
namespace AdditiveBases
open Finset Module

section Coefficients
variable {R : Type*} [CommRing R] {n k : ℕ}

/-- The pool is an additive basis exactly if every vector is a combination of it with coefficients 0 and 1. -/
theorem isAdditiveBasis_pool_iff {b : Fin k → Basis (Fin n) R (Fin n → R)} :
    IsAdditiveBasis (pool b) ↔ ∀ w, ∃ ε : Fin k → Fin n → ℕ, (∀ i j, ε i j ≤ 1) ∧ ∑ i, ∑ j, (ε i j : R) • b i j = w := by
  rw [pool_eq_map, isAdditiveBasis_map]
  refine forall_congr' fun w => ⟨?_, ?_⟩
  · rintro ⟨U, -, rfl⟩
    refine ⟨fun i j => if (i, j) ∈ U then 1 else 0, by grind, ?_⟩
    rw [← Fintype.sum_ite_mem U, Fintype.sum_prod_type]
    simp
  · rintro ⟨ε, bits, rfl⟩
    refine ⟨univ.filter fun e => ε e.1 e.2 = 1, subset_univ _, ?_⟩
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bits i j) with h | h <;> simp [h]

theorem BasesSuffice.mono {k' : ℕ} (h : BasesSuffice R n k) (le : k ≤ k') : BasesSuffice R n k' := by
  induction le with
  | refl => exact h
  | step _ ih => exact fun b => (ih fun i => b i.succ).mono (by rw [pool, pool, Fin.sum_univ_succ]; exact le_add_self)

end Coefficients

/-! ## Equal bases -/

/-- It takes `q - 1` ones to reach -1 modulo `q`. -/
theorem le_of_cast_eq_neg_one {q m : ℕ} (h : (m : ZMod q) = -1) : q - 1 ≤ m :=
  Nat.sub_le_of_le_add (Nat.le_of_dvd m.succ_pos ((ZMod.natCast_eq_zero_iff _ _).1 (by simp [h])))

/-- The vector whose coordinates are all -1 needs `q - 1` copies of each member of the basis. -/
theorem small_additive_bases_sharp : SmallAdditiveBasesSharp := by
  intro q n k _ b B le basis
  obtain ⟨B', le', sum⟩ := basis (b.equivFun.symm (-1))
  obtain ⟨U, -, rfl⟩ := exists_subset_of_le ((le'.trans le).trans_eq (pool_eq_map _))
  replace sum : b.equivFun (∑ e ∈ U, b e.2) = -1 := b.equivFun.eq_symm_apply.1 sum
  have copies (j : Fin n) : q - 1 ≤ #{e ∈ U | e.2 = j} :=
    le_of_cast_eq_neg_one (by simpa [Finsupp.single_apply] using congrFun sum j)
  calc (q - 1) * n
    _ = ∑ _ : Fin n, (q - 1) := by simp [mul_comm]
    _ ≤ ∑ j, #{e ∈ U | e.2 = j} := sum_le_sum fun j _ => copies j
    _ = #U := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
    _ ≤ B.card := by simpa using Multiset.card_le_card le'

theorem equal_bases : EqualBases := by
  intro q n k two pos b
  constructor
  · intro basis
    have := small_additive_bases_sharp q n k two b _ le_rfl basis
    exact Nat.le_of_mul_le_mul_right (by simpa [pool_eq_map] using this) pos
  · -- A vector used `c` times has the coefficient `c`.
    intro enough w
    have : NeZero q := ⟨by omega⟩
    refine ⟨∑ j, .replicate (b.repr w j).val (b j), ?_, ?_⟩
    · rw [pool, sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [sum_const, card_fin, Multiset.nsmul_singleton, Multiset.replicate_le_replicate]
      exact (Nat.le_sub_one_of_lt (ZMod.val_lt _)).trans enough
    · simp only [Multiset.sum_sum, Multiset.sum_replicate, ← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_zmod_val, b.sum_repr]

/-- Sums of standard basis vectors have all their coordinates in the prime field. -/
theorem fails_over_other_fields : FailsOverOtherFields := by
  intro F _ _ composite n k pos suffice
  have natural (a : F) : ∃ m : ℕ, m = a := by
    obtain ⟨ε, -, sum⟩ := isAdditiveBasis_pool_iff.1 (suffice fun _ => Pi.basisFun F (Fin n)) fun _ => a
    exact ⟨∑ i, ε i ⟨0, pos⟩, by simpa [Pi.single_apply] using congrFun sum ⟨0, pos⟩⟩
  obtain ⟨p, _⟩ := CharP.exists F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have all : Function.Bijective (ZMod.castHom (dvd_refl p) F) :=
    ⟨RingHom.injective _, fun a => (natural a).elim fun m h => ⟨m, (map_natCast _ m).trans h⟩⟩
  exact composite (by rw [← Fintype.card_of_bijective all, ZMod.card]; exact hp.out)

/-! ## The example of Alon, Linial and Meshulam -/

/-- The map that takes the first two standard basis vectors to (1, 1) and (1, -1), and fixes the others. -/
def butterfly {R : Type*} [CommRing R] {half : R} (h : 2 * half = 1) (m : ℕ) : (Fin (m + 2) → R) ≃ₗ[R] Fin (m + 2) → R where
  toFun x j := if j = 0 then x 0 + x 1 else if j = 1 then x 0 - x 1 else x j
  invFun x j := if j = 0 then half * (x 0 + x 1) else if j = 1 then half * (x 0 - x 1) else x j
  map_add' x y := by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv x := by ext j; have : (1 : Fin (m + 2)) ≠ 0 := Fin.zero_ne_one.symm; grind
  right_inv x := by ext j; have : (1 : Fin (m + 2)) ≠ 0 := Fin.zero_ne_one.symm; grind

/-- The vector (0, -1, 0, …) is not a subset sum of the basis (1, 1), (1, -1), … and `q - 2` standard bases. -/
theorem lower_bound : LowerBound := by
  intro q n odd three two suffice
  obtain ⟨half, h⟩ : ∃ half : ZMod q, 2 * half = 1 := by
    obtain ⟨s, hs⟩ := odd
    have : ((2 * s + 1 : ℕ) : ZMod q) = 0 := by rw [← hs, ZMod.natCast_self]
    exact ⟨-s, by push_cast at this; linear_combination -this⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' two
  rw [show q - 1 = q - 2 + 1 by omega] at suffice
  let standard := Pi.basisFun (ZMod q) (Fin (m + 2))
  obtain ⟨ε, bits, sum⟩ := isAdditiveBasis_pool_iff.1
    (suffice (Fin.cons (standard.map (butterfly h m)) fun _ => standard)) (Pi.single 1 (-1))
  -- The standard bases cannot supply a coordinate equal to -1.
  have short (j) : ∑ i : Fin (q - 2), (ε i.succ j : ZMod q) ≠ -1 := fun eq => by
    have many := le_of_cast_eq_neg_one ((Nat.cast_sum _ _).trans eq)
    have few : ∑ i : Fin (q - 2), ε i.succ j ≤ q - 2 := (sum_le_sum fun i _ => bits i.succ j).trans (by simp)
    omega
  have first : (ε 0 0 + ε 0 1 : ZMod q) + ∑ i : Fin (q - 2), (ε i.succ 0 : ZMod q) = 0 := by
    rw [Fin.sum_univ_succ] at sum
    simpa [standard, butterfly, Pi.single_apply, mul_add, sum_add_distrib] using congrFun sum 0
  have second : (ε 0 0 - ε 0 1 : ZMod q) + ∑ i : Fin (q - 2), (ε i.succ 1 : ZMod q) = -1 := by
    rw [Fin.sum_univ_succ] at sum
    simpa [standard, butterfly, Pi.single_apply, mul_sub] using congrFun sum 1
  -- But one is needed: the second coordinate if both or neither of (1, 1) and (1, -1) are used, and otherwise the first.
  obtain same | one : ε 0 0 = ε 0 1 ∨ ε 0 0 + ε 0 1 = 1 := by have := bits 0 0; have := bits 0 1; omega
  · exact short 1 (by simpa [same] using second)
  · rw [← Nat.cast_add, one, Nat.cast_one] at first
    exact short 0 (eq_neg_of_add_eq_zero_right first)

theorem least_constant : LeastConstant := by
  intro p hp odd
  have upper : 2 * (p - 1) ∈ {k | ∀ n, BasesSuffice (ZMod p) n k} := fun n => union_of_bases p n hp.isPrimePow
  refine ⟨_, isLeast_csInf ⟨_, upper⟩, not_lt.1 fun small => ?_, Nat.sInf_le upper⟩
  exact lower_bound p 2 odd (hp.odd_iff.1 odd) le_rfl ((Nat.sInf_mem ⟨_, upper⟩ 2).mono (Nat.le_sub_one_of_lt small))

/-! ## The modulus 6 -/

/-- If the `k`th power vanished, so would the `pᵏ`th, which is X^(pᵏ) - 1. But 6 does not divide `pᵏ`. -/
theorem olson_fails_modulo_six : OlsonFailsModuloSix := by
  intro p k hp (zero : factor p (1 : ZMod 6) ^ k = 0)
  have : Fact p.Prime := ⟨hp⟩
  have power := pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le zero
  rw [factor_pow, factor, sub_eq_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_left_inj one_ne_zero, nsmul_one,
    ZMod.natCast_eq_zero_iff] at power
  have two : 2 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp (Nat.dvd_trans (by decide) power)
  have three : 3 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three hp (Nat.dvd_trans (by decide) power)
  omega

end AdditiveBases
