import ConstantDepthEncryption.AllPrimes.Advantage
import ConstantDepthEncryption.AllPrimes.Combiner
import ConstantDepthEncryption.AllPrimes.Widening
import ConstantDepthEncryption.Background.Strings
import ConstantDepthEncryption.NoErrors.Circuits
import ConstantDepthEncryption.NoErrors.Correctness
import ConstantDepthEncryption.Security
import Shared.Algebra.Fields.Basic
import Shared.Algebra.Fields.Defs

/-!
# The tree scheme, and the proof of Theorem 1.1 (Section 9)

For one prime and any tree of suitable levels we have four facts.

* `basic_scheme_secure`: with exact distributions, Eve would have to test the root, and she cannot.
* `error_free_close`: she does not notice the changes that remove the errors.
* `error_free_correct`: after these changes, decryption never errs.
* `error_free_shallow`: the users have depth 9, whatever the height of the tree.

Here we choose the levels, combine the schemes for the first few primes, and put these facts together.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Real

/-! ## The scheme -/

section
variable (p ℓ : ℕ) [Fact p.Prime]

/-- The field of the tree for the prime `p`. -/
abbrev TreeField : Type := GaloisField p (fieldDegree ℓ)

theorem card_treeField : Nat.card (TreeField p ℓ) = p ^ fieldDegree ℓ := GaloisField.card p _ (by simp [fieldDegree])

/-- The `H` points over which a sum level sums. -/
def sumPoints : Fin (arity ℓ) ↪ TreeField p ℓ := Nonempty.some <| Function.Embedding.nonempty_of_card_le <| by
  rw [Fintype.card_fin, Fintype.card_eq_nat_card, card_treeField]
  exact ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ two_pos)).trans
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

/-- The levels of the tree for the prime `p`. -/
def levels : List (Level (TreeField p ℓ)) := widening ℓ (phases (sumPoints p ℓ) (phaseCount ℓ)) (ℓ ^ 6)

end

/-- The primes that the scheme provides for. Every prime is eventually among them. -/
def smallPrimes (ℓ : ℕ) : Finset ℕ := (arity ℓ).primesBelow

instance {ℓ : ℕ} (p : smallPrimes ℓ) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primesBelow p.2⟩

/-- **The tree scheme**, for `ℓ = ⌊log n⌋`. -/
def treeScheme (ℓ : ℕ) := combine fun p : smallPrimes ℓ => errorFreeScheme (levels p ℓ) (executions ℓ)

/-! ## The levels are suitable -/

variable {ℓ : ℕ}

theorem card_smallPrimes_le (ℓ : ℕ) : Fintype.card (smallPrimes ℓ) ≤ arity ℓ :=
  (Fintype.card_coe _).trans_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

theorem length_levels_le (p ℓ : ℕ) [Fact p.Prime] : (levels p ℓ).length ≤ phaseCount ℓ ^ 2 :=
  length_widening.trans_le (length_phases_le _ _)

/-- The tree has at most `(log log n) / 4` levels. -/
theorem few_levels (p ℓ : ℕ) [Fact p.Prime] : (levels p ℓ).length ≤ Nat.log 2 ℓ / 4 :=
  (length_levels_le p ℓ).trans (Nat.sqrt_le' _)

/-- Each tree is small enough for the users' circuits, and misfires seldom enough for the caps to remove all errors. -/
theorem Large.fits (large : Large ℓ) (p : smallPrimes ℓ) :
    Fits (levels p ℓ) (executions ℓ) (ℓ ^ 2) ∧ 256 * misfireRate (levels p ℓ) < 1 := by
  obtain ⟨small, prime⟩ := Nat.mem_primesBelow.1 p.2
  refine widening_fits (fun _ => length_le_of_mem_phases _) (length_phases_le _ _) large.degree large.height ?_ ?_ <;>
    rw [card_treeField]
  · exact large.room.trans (Nat.pow_le_pow_left prime.two_le _)
  · exact le_trans (by gcongr) large.path

/-- The degree of the field is even, so it has an element of order `q`. -/
theorem exists_root_of_unity (p ℓ : ℕ) [prime : Fact p.Prime] : ∃ ω : TreeField p ℓ, IsPrimitiveRoot ω (hardModulus p) := by
  refine FiniteField.exists_isPrimitiveRoot _ ?_
  rw [Fintype.card_eq_nat_card, card_treeField, fieldDegree, pow_mul, hardModulus]
  refine dvd_trans ?_ (Nat.sub_one_dvd_pow_sub_one _ _)
  split_ifs with two
  · simp [two]
  · obtain ⟨k, odd⟩ := (prime.out.odd_of_ne_two two).pow (n := 2)
    omega

/-! ## The three properties -/

/-- Decryption never errs. -/
theorem treeScheme_correct (large : Large ℓ) : (treeScheme ℓ).Correct 0 :=
  combine_correct fun p => error_free_correct (large.fits p).1 (large.fits p).2

/-- The users are formulas of depth 9 and fan-in `m⁶`, and `m` is so small a power of `n` that their size is at most `n`. -/
theorem treeScheme_shallow : ∀ᶠ ℓ in atTop, SchemeInAC0 (treeScheme ℓ) (2 ^ ℓ) 9 := by
  have table : ∀ᶠ ℓ in atTop, 2 * 2 ^ arity ℓ ≤ executions ℓ ^ 3 := by growth
  have size : ∀ᶠ ℓ in atTop,
      2 * (executions ℓ ^ 3 * executions ℓ ^ 3) * (executions ℓ ^ 3 * executions ℓ ^ 3 + 1) ^ 10 ≤ 2 ^ ℓ := by growth
  filter_upwards [eventually_large, table, size] with ℓ large table size
  have few := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (card_smallPrimes_le ℓ))).trans table
  have two := ((Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos _)).trans table).trans (Nat.le_mul_self _)
  exact ((combine_shallow (fun p => error_free_shallow (large.fits p).1) few (by omega)).inAC0 two (by omega)).mono size le_rfl

/-- Circuits of AC⁰[p] of constant depth and quasi-polynomial size have a negligible advantage. -/
theorem treeScheme_secure {p : ℕ} (prime : p.Prime) (d A : ℕ) :
    ∀ᶠ ℓ in atTop, Secure (treeScheme ℓ) (.andOrMod p) (2 ^ (ℓ + 1) ^ A) d (1 / 2 ^ (ℓ + 1) ^ 2) := by
  have listed : ∀ᶠ ℓ in atTop, p < arity ℓ := by growth
  filter_upwards [eventually_large, listed,
    advantage_negligible prime.pos d (R := fun ℓ => (ℓ + 1) ^ A + ℓ ^ 2) (by fun_prop) (by simp)] with ℓ large listed negligible
  -- Eve's prime is on the list, so it is enough that the tree for her prime is secure.
  obtain ⟨hers, rfl⟩ : ∃ hers : smallPrimes ℓ, hers.1 = p := ⟨⟨p, Nat.mem_primesBelow.2 ⟨listed, prime⟩⟩, rfl⟩
  obtain ⟨fits, -⟩ := large.fits hers
  obtain ⟨ω, order⟩ := exists_root_of_unity hers ℓ
  have basic := basic_scheme_secure (L := levels hers ℓ) (d := d) (R := (ℓ + 1) ^ A + ℓ ^ 2) rules_widening
    (fun l mem => (fits.dealers l mem).α_mem) order (executions ℓ) (by positivity)
  rw [GaloisField.finrank _ (by simp [fieldDegree])] at basic
  have errorFree := basic.of_close (error_free_close fits)
  exact (combine_secure hers errorFree).mono (Nat.pow_le_pow_right two_pos (by simp)) le_rfl negligible

/-! ## From `ℓ` to `n` -/

theorem tendsto_log2 : Tendsto Nat.log2 atTop atTop := by growth

/-- The tree scheme, written on plain strings, has the properties of Theorem 1.1. -/
theorem exists_tree_family : ∃ (pk sk ct : ℕ → ℕ) (E : Family pk sk ct),
    IsConstantDepthEncryption E ∧ ∀ᶠ n in atTop, SameSecurity (treeScheme n.log2) (E n) := by
  obtain ⟨pk, sk, ct, E, shallow, correct, same⟩ := exists_family (d := 9) (fun n => treeScheme n.log2) <| by
    filter_upwards [tendsto_log2.eventually (treeScheme_shallow.and eventually_large), eventually_gt_atTop 0] with n works pos
    exact ⟨works.1.mono ((Nat.log2_self_le pos.ne').trans n.le_succ) le_rfl, treeScheme_correct works.2⟩
  refine ⟨pk, sk, ct, E, ⟨shallow, correct, fun p d A prime => ?_⟩, same⟩
  filter_upwards [same, tendsto_log2.eventually (treeScheme_secure prime d A), eventually_gt_atTop 0] with n same secure pos
  have nonneg : 0 ≤ logb 2 n := logb_nonneg one_lt_two (by exact_mod_cast pos)
  have rounding : logb 2 n ≤ n.log2 + 1 := by simpa only [Nat.log2_eq_log_two] using (logb_lt_natLog_two_add_one n).le
  refine (same.secure secure).mono (Nat.floor_le_of_le ?_) le_rfl ?_
  · calc (2 : ℝ) ^ logb 2 n ^ A ≤ 2 ^ ((n.log2 + 1 : ℝ) ^ A) := by gcongr; norm_num
      _ = _ := by norm_cast
  · calc (1 : ℝ) / 2 ^ (n.log2 + 1) ^ 2 = 2 ^ (-(n.log2 + 1 : ℝ) ^ 2) := by rw [rpow_neg two_pos.le, one_div]; norm_cast
      _ ≤ 2 ^ (-logb 2 n ^ 2) := by gcongr; norm_num
      _ = _ := by rw [sq, ← mul_neg, rpow_mul two_pos.le, two_rpow_logb (Nat.cast_pos.2 pos)]

/-- **Theorem 1.1.** -/
theorem encryption_in_constant_depth : Statements.EncryptionInConstantDepth :=
  let ⟨pk, sk, ct, E, properties, _⟩ := exists_tree_family
  ⟨pk, sk, ct, E, properties⟩

end ConstantDepthEncryption
