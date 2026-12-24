import PRFDepth.Distinguisher.AllLengths
import PRFDepth.Background.Growth
/-!
# A distinguisher that is useless to all polynomial reductions on a list

Both theorems come from this one form of Proposition 6.1. We take `a k = 4 √k`, so that `2 ^ a k` exceeds every polynomial
while a lie still costs almost all of `k` bits. Lies are forbidden only at lengths that are subpolynomial in `n`: a reduction
that attacks such a length is too small to ask about `n`.
-/
noncomputable section
namespace PRFDepth
open Cryptography Shared Filter Finset

variable {m : ℕ → ℕ} {G : Construction m}

/-- Bounds on a construction and on the power of lies. From the length `short n` on, a lie wins back at most `ρ n` bits for
each bit that it costs. -/
structure Construction.Bounds (G : Construction m) where
  (r w l calls short : ℕ → ℕ)
  ρ : ℕ → ℝ
  within : G.Within r w l
  polynomial : PolyBounded calls
  subpolynomial : ExponentAtMost short 0
  one_le : ∀ n, 1 ≤ ρ n
  costly : ∀ n k, short n ≤ k → k ≤ l n → m k ≤ ρ n * (k - 5 * √(k : ℝ))

/-- At `n` the calls are few, and the output has somewhat more than `ρ ^ r` times as many bits as the seed. -/
def Construction.Bounds.Long (H : G.Bounds) (n : ℕ) : Prop :=
  H.r n * H.w n ≤ H.calls n ∧ H.ρ n ^ H.r n * (G.keyLength n + √(n : ℝ)) ≤ G.outputLength n

/-- The bound `2 ^ (-√k)` on all advantages. -/
def tiny (k : ℕ) : ℝ := 2 ^ (-√(k : ℝ))

theorem tiny_pos (k : ℕ) : 0 < tiny k := Real.rpow_pos_of_pos two_pos _

theorem negligible_tiny : Negligible tiny := fun c => by simp only [tiny]; growth

theorem tiny_cube (k : ℕ) : tiny k ^ 3 = 2 ^ (-√(k : ℝ) * 3) := by
  rw [tiny, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat]

theorem mul_sqrt_le {c k : ℕ} (h : c ^ 2 ≤ k) : c * √(k : ℝ) ≤ k :=
  (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by exact_mod_cast h)) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt k.cast_nonneg)

/-- **The choice of parameters.** The scores of random pairs are tiny where the output is long, and a challenge of length
`k` hardly moves any score at a parameter that is polynomial in `k`. -/
theorem Construction.Bounds.exists_scoring (H : G.Bounds) : ∃ V : ∀ n, Scoring G n,
    (∀ n, H.Long n → (V n).Sound (2 * tiny n)) ∧
    ∀ S, PolyBounded S → ∀ᶠ k in atTop, ∀ n ≤ S k, (V n).StableAt k (tiny k ^ 3) := by
  obtain ⟨q, polynomial, mono, le⟩ := H.polynomial.exists_monotone
  -- `e n` bits pay for the choice of a call.
  let e (n : ℕ) := Real.logb 2 (2 * q n + 1)
  have he (n : ℕ) : (2 : ℝ) ^ e n = 2 * q n + 1 := Real.rpow_logb two_pos one_lt_two.ne' (by positivity)
  have few {n : ℕ} (h : H.r n * H.w n ≤ H.calls n) : 2 * (H.r n * H.w n : ℝ) ≤ 2 ^ e n := by
    rw [he]
    exact_mod_cast (by have := le n; omega : 2 * (H.r n * H.w n) ≤ 2 * q n + 1)
  let relevant (n k : ℕ) := H.short n ≤ k ∧ e n ≤ √(k : ℝ)
  -- Where there are too many calls, everything has score 1.
  refine ⟨fun n => if H.r n * H.w n ≤ H.calls n then H.within.scoring n (relevant n) fun k => 4 * √(k : ℝ)
    else ⟨fun _ _ => 1, by simp, by simp, by simp⟩, fun n ⟨calls, long⟩ => ?_, fun S hS => ?_⟩
  · simp only [ite_eq_left calls]
    refine soundness H.within (H.one_le n) (few calls) (fun k hl hk => (H.costly n k hk.1 hl).trans ?_) long
    exact mul_le_mul_of_nonneg_left (by linarith [hk.2]) (by linarith [H.one_le n])
  · have choice := negligible_tiny.poly_mul (m := fun k => 2 * q (S k) + 1) (by fun_prop)
    filter_upwards [eventually_subpolynomial_le H.subpolynomial hS, eventually_lt_of_negligible choice one_pos,
      eventually_ge_atTop (4 ^ 2)] with k short choice large n hn
    split_ifs with calls
    · have paid : e n ≤ √(k : ℝ) := by
        rw [tiny, Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_lt_one (by positivity)] at choice
        rw [← Real.rpow_le_rpow_left_iff one_lt_two, he]
        exact le_trans (by have := mono hn; exact_mod_cast (by omega : 2 * q n + 1 ≤ 2 * q (S k) + 1)) choice.le
      refine (stability_of_few_calls H.within (relevant := relevant n) ⟨short n hn, paid⟩ (few calls)
        (by simpa using mul_sqrt_le large)).mono ?_
      rw [tiny_cube]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · intro f y u
      simpa using (pow_pos (tiny_pos k) 3).le

/-- **A useless distinguisher.** It accepts all outputs, accepts at most half of all pairs where the output is long, and
leaves every reduction on the list with a negligible advantage. -/
theorem Construction.Bounds.exists_useless (H : G.Bounds) (R : ℕ → Reduction G.prgGame (pseudorandomness m))
    (hR : ∀ i, (R i).IsPolynomial) : ∃ f T, G.AcceptsOutputs f T ∧
    (∀ᶠ n in atTop, H.Long n → acceptance T n ≤ 1 / 2) ∧ ∀ i, Negligible ((R i).advantage f T) := by
  obtain ⟨V, sound, stable⟩ := H.exists_scoring
  choose S polynomial within using hR
  have blind (i : ℕ) : ∀ᶠ k in atTop, Blind V (R i) k (S i k) (tiny k ^ 3) := by
    filter_upwards [stable _ (polynomial i), eventually_ge_atTop (3 ^ 2)] with k stable large
    refine ⟨?_, S i k, fun c y => (within i k c y).mono le_rfl le_rfl fun q hq => ⟨hq, ?_⟩⟩
    · rw [tiny_cube, one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      have := mul_sqrt_le large
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast at this; linarith)
    · rintro n u rfl
      exact stable n hq
  -- All error terms are negligible. From the length `K i` on, those of the reduction `i` fit in its share of the budget.
  obtain ⟨share, pos, total⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le (ε := 1 / 8) (by norm_num)
  obtain ⟨N, tail⟩ := exists_small_tail (negligible_tiny.poly_mul (.const 2)) (c := 1 / 8) (by norm_num)
  choose K tails using fun i =>
    exists_small_tail (negligible_tiny.poly_mul (((PolyBounded.const 2).mul (polynomial i)).add (.const 1))) (pos i)
  push_cast at tail tails
  have B : Budget (ι := Σ i, {k // K i ≤ k ∧ Blind V (R i) k (S i k) (tiny k ^ 3)}) V (fun n => N ≤ n ∧ H.Long n)
      (fun p => R p.1) (fun p => p.2) fun p => tiny p.2 :=
    { δ n := 2 * tiny n
      S p := S p.1 p.2
      β p := tiny p.2 ^ 3
      δ_pos n := mul_pos two_pos (tiny_pos n)
      ε_pos _ := tiny_pos _
      sound n h := sound n h.2
      blind p := p.2.2.2
      sum_δ s large := tail s fun n hn => (large n hn).1
      sum_β I := by
        rw [← I.sigma_image_fst_preimage_mk, sum_sigma]
        refine (sum_le_sum fun i _ => ?_).trans (total _ (Set.subset_univ _))
        refine le_of_eq_of_le ?_ (tails i ((I.preimage (Sigma.mk i) sigma_mk_injective.injOn).map (.subtype _))
          fun k hk => (property_of_mem_map_subtype _ hk).1)
        rw [sum_map]
        refine sum_congr rfl fun k _ => ?_
        have := tiny_pos k
        dsimp
        field_simp }
  obtain ⟨f, T, accepts, rejects, useless⟩ := B.exists_pair H.within
  exact ⟨f, T, accepts, (eventually_ge_atTop N).mono fun n large long => rejects n ⟨large, long⟩, fun i =>
    negligible_tiny.of_le (((eventually_ge_atTop (K i)).and (blind i)).mono fun k hk => useless ⟨i, k, hk⟩)⟩

end PRFDepth
