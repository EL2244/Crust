import TwoSource.Basic
import Shared.Complexity.Bits.Binary
import Shared.Probability.Extractors.Trevisan

/-!
# The standard components: a seeded extractor, a sampler and a hash function

The paper takes all its seeded extractors from Guruswami, Umans and Vadhan (Theorem 6.2). None of its uses needs both
their short seed and their long output, so Trevisan's extractor serves instead. It is proved in the shared library, and
is used with two choices of its parameters.

* `seededExt` extracts most of the entropy, with a seed that is polynomial in `log (n / ε)`.
* `sample` is the paper's `Samp₁`. It has only polynomially many seeds, and needs entropy `d²` for `d` bits.

The hash function of Lemma 9.1 is one evaluation in a large field, where the paper makes many in a small one.
-/

noncomputable section

namespace TwoSource

open Complexity Finset

variable {n d b s m k W : ℕ}

/-! ## The seeded extractor -/

/-- The seeded extractor with error `2⁻¹ ^ s` and `m` bits of output. -/
@[irreducible] def seededExt (s m : ℕ) (x : BitString n) (seed : BitString d) : BitString m :=
  trevisan s (612 * s) m x seed

/-- This takes the place of **Theorem 6.2**. -/
theorem isStrongExtractor_seededExt (hs : Large s) (hn : n ≤ 2 ^ s) (hd : s ^ 3 ≤ d) (hk : m + m / 16 + s ^ 2 ≤ k) :
    IsStrongExtractor (seededExt s m : BitString n → BitString d → BitString m) k (2⁻¹ ^ s) := by
  have seed := hs.absorb 2 3
  have loss : 1000000 * s ≤ s ^ 2 := by simpa using hs.absorb 1 2
  unfold seededExt
  exact isStrongExtractor_trevisan_long hs.pos hn (by omega) (by omega)

/-! ## The hash function -/

/-- The polynomial hash, keyed by a prefix of `key` and padded with zeros. -/
@[irreducible] def hash (key : BitString b) (x : BitString n) : BitString b :=
  fun i => orZero (polynomialHash (t := b / 6) (fun j => orZero key j.val) x) i.val

/-- **Lemma 9.1.** Two different strings rarely collide. -/
theorem pr_hash_eq_le (hs : Large s) (hn : n ≤ 2 ^ s) (hb : s ^ 2 ≤ b) {x x' : BitString n} (ne : x ≠ x') :
    ((unif (BitString b)).pr fun key => hash key x = hash key x') ≤ 2⁻¹ ^ (10 * s) := by
  have long : 1000000 * s ≤ b := by simpa using (hs.absorb 1 2).trans hb
  have fits (j : Fin (PolynomialHash.width (b / 6))) : j.val < b := by
    have := PolynomialHash.width_le (t := b / 6) (by have := hs.pos; omega)
    omega
  calc _ ≤ (unif (PolynomialHash.Word (b / 6))).pr fun key => polynomialHash key x = polynomialHash key x' := by
        rw [← pr_unif_comp (law_orZero_comp Fin.val_injective fits)]
        refine Law.pr_mono _ fun key h => funext fun j => ?_
        unfold hash at h
        exact (dite_eq_left j.2).symm.trans ((congrFun h ⟨j, fits j⟩).trans (dite_eq_left j.2))
    _ ≤ n * 2⁻¹ ^ (2 * (b / 6)) := pr_polynomialHash_eq_le ne
    _ ≤ 2⁻¹ ^ (10 * s) := mul_half_pow_le hn (by omega)

/-! ## The sampler -/

/-- The sampler needs `d ^ c₀` samples. -/
@[irreducible] def c₀ : ℕ := 100000

theorem ten_le_c₀ : 10 ≤ c₀ := by unfold c₀; omega

/-- The `a`-th of the strings of `d` bits that `z` samples. -/
@[irreducible] def sample (d : ℕ) (z : BitString n) (a : ℕ) : BitString d :=
  trevisan (3 * Nat.clog 2 d) 431 d z (bin (50000 * Nat.clog 2 d) a)

/-- A seed of `O(log d)` bits extracts `d` bits from entropy `d²`, with error `1 / d`. -/
theorem isStrongExtractor_short_seed (hd : Large d) (hn : n ≤ d ^ 3) :
    IsStrongExtractor (trevisan (n := n) (d := 50000 * Nat.clog 2 d) (3 * Nat.clog 2 d) 431 d) (d ^ 2 : ℕ) (1 / d) := by
  have large : (1000000 : ℝ) ≤ d := by exact_mod_cast hd.le
  have pos : 0 < Nat.clog 2 d := Nat.clog_pos one_lt_two (lt_of_lt_of_le (by norm_num) hd.le)
  have lower := Nat.le_pow_clog one_lt_two d
  have upper := Nat.pow_clog_lt_mul one_lt_two hd.pos
  generalize Nat.clog 2 d = a at *
  have cube : d ^ 3 ≤ 2 ^ (3 * a) := by rw [pow_mul']; exact Nat.pow_le_pow_left lower 3
  refine (isStrongExtractor_trevisan (by omega) (hn.trans cube) (by omega) ?_).mono le_rfl ?_
  · have ratio : Real.exp (a / 4) ^ 2 ≤ 2 * d :=
      calc Real.exp (a / 4) ^ 2 ≤ Real.exp (a * Real.log 2) := by
            rw [sq, ← Real.exp_add, Real.exp_le_exp]
            linarith [mul_le_mul_of_nonneg_left Real.half_lt_log_two.le a.cast_nonneg]
        _ ≤ 2 * d := by rw [Real.exp_nat_mul, Real.exp_log two_pos]; exact_mod_cast upper.le
    have ratio : Real.exp (a / 4) ≤ d / 2 := by nlinarith [sq_nonneg (Real.exp (a / 4) - 4)]
    have short : (a : ℝ) ≤ 2 * d := by exact_mod_cast (Nat.lt_two_pow_self.trans upper).le
    rw [show (36 * (3 * a : ℕ) / ((431 : ℕ) + 1) : ℝ) = a / 4 by push_cast; ring]
    push_cast
    nlinarith
  · rw [inv_pow, one_div]
    exact inv_anti₀ (by linarith) (by exact_mod_cast (hd.le_pow 3).trans cube)

/-- The numbers below `W ≥ 2 ^ D` run through the strings of `D` bits almost evenly. -/
theorem card_filter_bin_le {D : ℕ} (hW : 2 ^ D ≤ W) (Q : BitString D → Prop) [DecidablePred Q] :
    (((range W).filter fun a => Q (bin D a)).card : ℝ) ≤ 2 * W * (unif (BitString D)).pr Q := by
  have count : ((range W).filter fun a => Q (bin D a)).card ≤ (range (W / 2 ^ D + 1) ×ˢ univ.filter Q).card := by
    refine card_le_card_of_injOn (fun a => (a / 2 ^ D, bin D a)) (fun a h => ?_) fun a _ a' _ h => ?_
    · obtain ⟨lt, hQ⟩ := mem_filter.1 h
      exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 lt).le)),
        mem_filter.2 ⟨mem_univ _, hQ⟩⟩
    · rw [← Nat.div_add_mod a (2 ^ D), ← num_bin_eq_mod, (Prod.mk.inj h).1, (Prod.mk.inj h).2, num_bin_eq_mod,
        Nat.div_add_mod]
  rw [card_product, card_range] at count
  have rounds : (W / 2 ^ D + 1) * 2 ^ D ≤ 2 * W := by
    have := Nat.div_mul_le_self W (2 ^ D)
    rw [Nat.succ_mul]
    omega
  rw [pr_unif, card_bitString, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ count).trans ((mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ rounds))

/-- For all but `2 ^ d²` strings `z`, a set of density `1 / d` holds at most a `4 / d` fraction of the samples. -/
theorem exists_few_bad_samples (hd : Large d) (hn : n ≤ d ^ 3) (hW : d ^ c₀ ≤ W) (P : BitString d → Prop)
    [DecidablePred P] (rare : (unif (BitString d)).pr P ≤ 1 / d) :
    ∃ B : Finset (BitString n), B.card ≤ 2 ^ d ^ 2 ∧
      ∀ z ∉ B, d * ((Finset.range W).filter fun a => P (sample d z a)).card ≤ 4 * W := by
  obtain ⟨B, few, others⟩ := (isStrongExtractor_short_seed hd hn).sampler P
  have seeds (c : ℕ) (hc : 2 * c ≤ c₀) : 2 ^ (c * Nat.clog 2 d) ≤ W :=
    calc 2 ^ (c * Nat.clog 2 d) ≤ (d ^ 2) ^ c := by
          have := Nat.pow_clog_lt_mul one_lt_two hd.pos
          have : 1000000 * d ≤ d ^ 2 := by simpa using hd.absorb 1 2
          rw [pow_mul']
          exact Nat.pow_le_pow_left (by omega) c
      _ ≤ W := by rw [← pow_mul]; exact (Nat.pow_le_pow_right hd.pos hc).trans hW
  refine ⟨B, few.le, fun z hz => ?_⟩
  have count : (((range W).filter fun a => P (sample d z a)).card : ℝ) ≤ 4 * W / d := by
    unfold sample
    refine (card_filter_bin_le (seeds 50000 (by unfold c₀; omega))
      fun seed => P (trevisan (3 * Nat.clog 2 d) 431 d z seed)).trans ?_
    exact (mul_le_mul_of_nonneg_left ((others z hz).trans (add_le_add rare le_rfl)) (by positivity)).trans_eq (by ring)
  exact_mod_cast (le_div_iff₀' (by exact_mod_cast hd.pos)).1 count

end TwoSource
