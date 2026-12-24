import RamSpace.IndexTapes.HighFirst
import Shared.Algebra.Primes.Bertrand
import Shared.Algebra.Primes.Factorization

/-!
# Most primes give a faithful run

In `t` steps only `O(t)` positions are in play, each of at most `t` bits. Their differences have `O(t³)` prime factors
in all, and by Chebyshev's bound there are many more primes below a larger power of `t`.
-/

namespace RamSpace.RandomAccessTM

open Finset
open Nat (primesLE)

theorem le_card_primesLE (e : ℕ) : 2 ^ e ≤ #(primesLE (2 ^ (2 * e))) + 2 := by
  have chebyshev : 2 ^ 2 ^ (2 * e) ≤ 2 ^ (2 * e + 1 + 2 * e * #(primesLE (2 ^ (2 * e)))) := by
    rw [pow_add, pow_mul 2 (2 * e)]
    exact (Nat.two_pow_le_mul_pow_card_primes (Nat.two_pow_pos _)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have small : 2 * e ≤ 2 ^ e := by cases e with | zero => decide | succ e => have := e.lt_two_pow_self; omega
  have := Nat.mul_le_mul_right #(primesLE (2 ^ (2 * e))) small
  have := Nat.two_pow_pos e
  rw [Nat.pow_le_pow_iff_right one_lt_two] at chebyshev
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos e)
  rw [← pow_add, ← two_mul, Nat.mul_add]
  omega

/-- A prime that fails to separate a set divides the product of its differences. -/
theorem card_not_separates_le {S : Finset ℤ} {t : ℕ} (short : ∀ z ∈ S, z.natAbs ≤ 2 ^ t) {bad : Finset ℕ}
    (h : ∀ q ∈ bad, q.Prime ∧ ¬ Set.InjOn (Int.cast : ℤ → ZMod q) S) : #bad ≤ (t + 1) * (#S).choose 2 := by
  let pairs := {p ∈ S ×ˢ S | p.1 < p.2}
  rw [← Nat.pow_le_pow_iff_right one_lt_two, pow_mul]
  calc 2 ^ #bad ≤ ∏ p ∈ pairs, (p.2 - p.1).natAbs := by
        refine Nat.pow_card_le_of_primes_dvd (prod_ne_zero_iff.2 fun p mem => by have := (mem_filter.1 mem).2; omega)
          (fun q mem => ⟨(h q mem).1, ?_⟩) fun q mem => (h q mem).1.two_le
        obtain ⟨z, hz, z', hz', same, ne⟩ := by simpa only [Set.InjOn, mem_coe, not_forall] using (h q mem).2
        wlog lt : z < z' generalizing z z'
        · exact this z' hz' z hz same.symm (Ne.symm ne) (by omega)
        exact (Int.natCast_dvd.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 same)).trans
          (dvd_prod_of_mem (fun p : ℤ × ℤ => (p.2 - p.1).natAbs) (a := (z, z')) (by simp [pairs, hz, hz', lt]))
    _ ≤ (2 ^ (t + 1)) ^ #pairs := prod_le_pow_card _ _ _ fun p mem => by
        obtain ⟨h₁, h₂⟩ := mem_product.1 (mem_filter.1 mem).1
        have := short _ h₁; have := short _ h₂
        omega
    _ = _ := by rw [card_product_filter_lt]

/-- **Lemma 7.2**, the count. More than half of the first `m³` primes separate `S`. -/
theorem most_primes_separate {m : ℕ} (two : 2 ≤ m) {S : Finset ℤ} (few : #S ≤ m) (short : ∀ z ∈ S, z.natAbs ≤ 2 ^ m)
    [DecidablePred fun i => Set.InjOn (Int.cast : ℤ → ZMod (Nat.nth Nat.Prime i)) S] :
    m ^ 3 < 2 * #{i ∈ range (m ^ 3) | Set.InjOn (Int.cast : ℤ → ZMod (Nat.nth Nat.Prime i)) S} := by
  have split := card_filter_add_card_filter_not (s := range (m ^ 3))
    fun i => Set.InjOn (Int.cast : ℤ → ZMod (Nat.nth Nat.Prime i)) S
  have bad := card_not_separates_le short
    (bad := image (Nat.nth Nat.Prime) {i ∈ range (m ^ 3) | ¬ Set.InjOn (Int.cast : ℤ → ZMod (Nat.nth Nat.Prime i)) S})
    (forall_mem_image.2 fun i mem => ⟨Nat.prime_nth_prime i, (mem_filter.1 mem).2⟩)
  rw [card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime)] at bad
  replace bad := bad.trans (Nat.mul_le_mul_left _ ((Nat.choose_le_choose 2 few).trans_eq (Nat.choose_two_right m)))
  have pairs := Nat.mul_le_mul_left (m + 1) (Nat.mul_div_le (m * (m - 1)) 2)
  have cube : (m + 1) * (m * (m - 1)) + m = m ^ 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans two)
    rw [Nat.add_sub_cancel]
    ring
  rw [card_range] at split
  rw [mul_left_comm] at pairs
  omega

/-- **Lemma 7.2**, the length. The first `m³` primes have `O(log m)` bits. -/
theorem nth_prime_le {m i : ℕ} (lt : i < m ^ 3) : Nat.nth Nat.Prime i ≤ 2 ^ (6 * m.size + 2) := by
  have many := le_card_primesLE (3 * m.size + 1)
  have cube : m ^ 3 < 2 ^ (3 * m.size) := pow_mul' 2 3 _ ▸ Nat.pow_lt_pow_left (Nat.lt_size_self m) three_ne_zero
  rw [show 2 * (3 * m.size + 1) = 6 * m.size + 2 by ring, Nat.primesLE_eq_filter_range, ← Nat.count_eq_card_filter_range] at many
  exact Nat.le_of_lt_add_one (Nat.nth_lt_of_lt_count (by omega))

variable (T : RandomAccessTM) (x : List Bool)

theorem natAbs_head_le (t : ℕ) (k : Fin T.tapes) : ((T.run x t).head k).natAbs ≤ 2 ^ t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have := T.target_lt ((T.run x t).index k) t
    simp only [run]
    split
    · omega
    · dsimp only
      split
      next m _ => cases m <;> simp only [Complexity.Move.offset] <;> omega
      next => omega

/-- The cells of the input, and those that are visited in `t` steps. -/
def inPlay (t : ℕ) : Finset ℤ :=
  (range x.length).image Nat.cast ∪ (range t ×ˢ univ).image fun p => (T.run x p.1).head p.2

/-- The number of bits of the primes that are tried for fewer than `2 ^ L` steps. -/
def primeBits (L : ℕ) : ℕ := 2 * (3 * L + 2 * T.tapes + 3)

/-- The run with residues ends in the right state for more than half of the primes. -/
theorem most_faithful {t L : ℕ} (long : x.length ≤ t) (lt : t < 2 ^ L) :
    2 * #{q ∈ primesLE (2 ^ T.primeBits L) | T.stateMod x q t ≠ (T.run x t).state} <
      #(primesLE (2 ^ T.primeBits L)) := by
  have short : ∀ z ∈ T.inPlay x t, z.natAbs ≤ 2 ^ t := by
    simp only [inPlay, mem_union, mem_image, mem_product, mem_range]
    rintro _ (⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩)
    · have := t.lt_two_pow_self; omega
    · exact (T.natAbs_head_le x _ _).trans (Nat.pow_le_pow_right two_pos hp.1.le)
  have few : #(T.inPlay x t) ≤ 2 ^ L * 2 ^ T.tapes := calc
    _ ≤ x.length + t * T.tapes :=
      (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
    _ ≤ t * (T.tapes + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul lt.le Nat.lt_two_pow_self
  have bad := card_not_separates_le short
    (bad := {q ∈ primesLE (2 ^ T.primeBits L) | T.stateMod x q t ≠ (T.run x t).state}) fun q mem => by
      obtain ⟨⟨-, prime⟩, wrong⟩ := by simpa only [mem_filter, Nat.mem_primesLE] using mem
      have : NeZero q := ⟨prime.ne_zero⟩
      exact ⟨prime, fun separates => wrong <| stateMod_eq separates
        (fun i hi => mem_union_left _ (mem_image_of_mem _ (mem_range.2 hi)))
        fun i hi k => mem_union_right _ (mem_image.2 ⟨(i, k), by simpa, rfl⟩)⟩
  replace bad := bad.trans (Nat.mul_le_mul lt ((Nat.choose_le_pow ..).trans ((sq _).trans_le (Nat.mul_le_mul few few))))
  have many : 8 * (2 ^ L * (2 ^ L * 2 ^ T.tapes * (2 ^ L * 2 ^ T.tapes))) ≤ #(primesLE (2 ^ T.primeBits L)) + 2 :=
    le_of_eq_of_le (by ring) (le_card_primesLE _)
  have : 0 < 2 ^ L * (2 ^ L * 2 ^ T.tapes * (2 ^ L * 2 ^ T.tapes)) := by positivity
  omega

end RamSpace.RandomAccessTM
