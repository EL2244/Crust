import GraphIsomorphism.Groups.CopiesSplit
import Shared.Algebra.Groups.Sylow

/-!
# The affine groups (Lemma 6.3(c))

A group of automorphisms of a group of order `q ^ e` may have order `q ^ Θ(e²)`. But one of the primes 3 and 5 differs
from `q`, and divides that order only `O(e log q)` times.
-/

noncomputable section

namespace GraphIsomorphism

open Finset MulAction Nat

variable {r q : ℕ}

/-- The exponent of a prime `r ≠ q` in the order of `GL_e(q)`. -/
def linearExponent (r q e : ℕ) : ℕ := ∑ i ∈ range e, (q ^ (i + 1) - 1).factorization r

/-- Each `q ^ i - 1` divides `(q ^ d) ^ i - 1`, where the exponent can be lifted. -/
theorem linearExponent_le (prime : r.Prime) (odd : Odd r) {d b : ℕ} (hb : b ≠ 0) (order : q ^ d = 1 + r * b)
    (e : ℕ) : linearExponent r q e ≤ (r * b).factorization r * e + (e !).factorization r := by
  induction e with
  | zero => simp [linearExponent]
  | succ e ih =>
    have := Nat.mul_ne_zero prime.ne_zero hb
    have := Nat.one_lt_pow (n := e + 1) (a := 1 + r * b) (by omega) (by omega)
    have := Fact.mk prime
    have lift := padicValNat.pow_sub_pow odd (x := 1 + r * b) (y := 1) (n := e + 1) (by omega) (by simp)
      (mt (Nat.dvd_add_left (Nat.dvd_mul_right r b)).1 prime.not_dvd_one) (by omega)
    simp only [← factorization_def _ prime, one_pow, Nat.add_sub_cancel_left] at lift
    have dvd : q ^ (e + 1) - 1 ∣ (1 + r * b) ^ (e + 1) - 1 := by
      rw [← order, _root_.pow_right_comm]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    have := factorization_le_factorization_of_dvd_right (a := r) dvd (ne_zero_of_dvd_ne_zero (by omega) dvd) (by omega)
    rw [linearExponent, sum_range_succ, ← linearExponent, factorial_succ,
      Nat.factorization_mul e.add_one_ne_zero (factorial_ne_zero e), Finsupp.add_apply, Nat.mul_succ]
    omega

/-- The prime 5 for `q = 3`, and the prime 3 otherwise, has exponent at most `2 log q ^ e - 1`. -/
theorem exists_small_exponent (hq : q.Prime) {e : ℕ} (pos : e ≠ 0) :
    ∃ r, r.Prime ∧ r ∣ 60 ∧ r ≠ q ∧ 2 ^ (linearExponent r q e + 1) ≤ (q ^ e) ^ 2 := by
  have key {r d b : ℕ} (prime : r.Prime) (odd : Odd r) (hb : b ≠ 0) (order : q ^ d = 1 + r * b)
      (small : 2 ^ ((r * b).factorization r + 1) ≤ q ^ 2) : 2 ^ (linearExponent r q e + 1) ≤ (q ^ e) ^ 2 := by
    have := linearExponent_le prime odd hb order e
    have := Fact.mk prime
    have legendre := (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt prime.one_lt)).trans_lt
      (sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := r) pos)
    rw [← factorization_def _ prime] at legendre
    rw [_root_.pow_right_comm]
    refine le_trans ?_ (Nat.pow_le_pow_left small e)
    rw [← pow_mul, Nat.add_one_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have three : Nat.Prime 3 := by decide
  have five : Nat.Prime 5 := by decide
  by_cases h : 3 = q
  · subst h
    have := mt (five.pow_dvd_iff_le_factorization (k := 2) (n := 5 * 16) (by decide)).2 (by decide)
    exact ⟨5, five, by decide, by decide, key (d := 4) (b := 16) five (by decide) (by decide) rfl
      ((Nat.pow_le_pow_right Nat.two_pos (by omega : _ ≤ 2)).trans (by decide))⟩
  have : ¬3 ∣ q := mt (Nat.prime_dvd_prime_iff_eq three hq).1 h
  have mod : q ^ 2 % 3 = 1 := by rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with e | e <;> rw [Nat.pow_mod, e]
  have four : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
  refine ⟨3, three, by decide, h, key (d := 2) (b := q ^ 2 / 3) three (by decide) (by omega) (by omega) ?_⟩
  have le := ordProj_le (n := 3 * (q ^ 2 / 3)) 3 (by omega)
  have (w : ℕ) : 2 ^ (w + 1) ≤ 3 ^ w + 1 := by
    induction w with
    | zero => decide
    | succ w ih =>
      have := Nat.one_le_pow w 3 (by decide)
      omega
  exact (this _).trans (by omega)

variable {B N : Type} [Group B] [Finite B] [Group N] [Finite N] [MulDistribMulAction B N] {e : ℕ}

/-- Let `K` fix a subgroup of index `q ^ j`. The number of other elements is `q ^ j - 1` times a power of `q`, so one of
them has an orbit whose length `r` divides no more often than that. Fix this element, and go on. -/
theorem factorization_card_le (hq : q.Prime) (prime : r.Prime) (ne : r ≠ q) (card : Nat.card N = q ^ e) (j : ℕ)
    (K : Subgroup B) (U : Subgroup N) (faithful : ∀ g ∈ K, (∀ x : N, g • x = x) → g = 1) (index : U.index = q ^ j)
    (fixes : ∀ g ∈ K, ∀ x ∈ U, g • x = x) : (Nat.card K).factorization r ≤ linearExponent r q j := by
  induction j using Nat.strong_induction_on generalizing K U with | _ j ih => ?_
  rcases j with _ | j
  · obtain rfl := Subgroup.index_eq_one.1 index
    rw [(Subgroup.eq_bot_iff_forall K).2 fun g hg => faithful g hg fun x => fixes g hg x trivial, Subgroup.card_bot]
    simp
  have big := Nat.one_lt_pow (n := j + 1) (by omega) hq.one_lt
  obtain ⟨x, hx, short⟩ : ∃ x ∈ (U : Set N)ᶜ, ¬r ^ ((q ^ (j + 1) - 1).factorization r + 1) ∣ (orbit K x).ncard := by
    by_contra! all
    have dvd := dvd_ncard_of_dvd_ncard_orbit (s := (U : Set N)ᶜ) (fun (g : K) x hx (h : g.1 • x ∈ U) =>
      hx (by rwa [← MulAction.injective g.1 (fixes g g.2 _ h)])) all
    have total := Set.ncard_add_ncard_compl (U : Set N)
    rw [← U.index_mul_card, index, show (U : Set N).ncard = Nat.card U from (Nat.card_coe_set_eq _).symm] at total
    rw [show (U : Set N)ᶜ.ncard = (q ^ (j + 1) - 1) * Nat.card U by rw [Nat.sub_one_mul]; omega] at dvd
    have := (prime.pow_dvd_iff_le_factorization (by omega)).1 (((Nat.Coprime.pow _ e ((coprime_primes prime hq).2
      ne)).coprime_dvd_right (card ▸ U.card_subgroup_dvd_card)).dvd_of_dvd_mul_right dvd)
    omega
  -- The stabilizer of `x` fixes a larger subgroup.
  let K' := (stabilizer K x).map K.subtype
  let U' := FixedPoints.subgroup K' N
  have le : U ≤ U' := fun y hy g => fixes g (Subgroup.map_subtype_le _ g.2) y hy
  obtain ⟨i, hi, index'⟩ := (Nat.dvd_prime_pow hq).1 (index ▸ Subgroup.index_dvd_of_le le)
  have lt : i ≠ j + 1 := by
    rintro rfl
    have := Subgroup.relIndex_mul_index le
    rw [index, index', Nat.mul_eq_right (by omega)] at this
    exact hx (Subgroup.relIndex_eq_one.1 this (by rintro ⟨_, g, hg, rfl⟩; exact hg))
  have rest := (ih i (by omega) K' U' (fun g hg => faithful g (Subgroup.map_subtype_le _ hg)) index'
    fun g hg y hy => hy ⟨g, hg⟩).trans (sum_le_sum_of_subset (range_mono (by omega : i ≤ j)))
  have product := ncard_orbit_mul_card_stabilizer K x
  have nonzero : (orbit K x).ncard ≠ 0 := left_ne_zero_of_mul (product.trans_ne Nat.card_pos.ne')
  rw [Subgroup.card_map_of_injective Subtype.val_injective] at rest
  rw [prime.pow_dvd_iff_le_factorization nonzero] at short
  rw [← product, Nat.factorization_mul nonzero Nat.card_pos.ne', Finsupp.add_apply, linearExponent, sum_range_succ]
  omega

/-- The bound of Theorem 6.2 when the stabilizer acts faithfully on a group of order `q ^ e`. -/
theorem two_pow_count_le_of_affine (hq : q.Prime) (card : Nat.card N = q ^ e) (pos : e ≠ 0) {S G : Subgroup B}
    (faithful : ∀ g ∈ S, (∀ x : N, g • x = x) → g = 1) : 2 ^ (GraphIsomorphism.count S G + 1) ≤ Nat.card N ^ 2 := by
  obtain ⟨r, prime, dvd, ne, small⟩ := exists_small_exponent hq pos
  rw [card]
  refine (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ ((count_le_factorization prime dvd).trans ?_))).trans small
  exact factorization_card_le hq prime ne card e _ ⊥ (fun g hg => faithful g hg.2) (Subgroup.index_bot.trans card)
    fun g _ x hx => by rw [Subgroup.mem_bot.1 hx, smul_one]

end GraphIsomorphism
