import FiveNGates.Decompositions
import FiveNGates.Statements
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Part

/-!
# A random function is a sumset extractor

This is not in the paper. It shows that the hypothesis of Theorem 1.1 can be met, without relying on the theorem of
Chattopadhyay and Liao.

A union bound over all sumsets does not work, since `A + B` may be no larger than `A`. So we look at samples of `K`
strings from `A` and `K` from `B`. If the sets are much larger than `K ^ 4`, then the `K ^ 2` sums of a sample are
nearly always different. A sample is described by `2 n K` bits, which is far less than `K ^ 2`, so a random function is
balanced on every sample with different sums. Its bias on `A + B` is the average of its biases on the samples.
-/

noncomputable section

namespace FiveNGates

open Finset Real Function Classical

variable {n : ℕ} {ι : Type} [Fintype ι] {g : BitString n → F2} {k δ : ℝ}

/-- A sample: two lists of strings, one for each summand. -/
abbrev Lists (n : ℕ) (ι : Type) : Type := (ι → BitString n) × (ι → BitString n)

/-- The sums of a string from the first list and a string from the second. -/
def Lists.sums (x : Lists n ι) (p : ι × ι) : BitString n := x.1 p.1 + x.2 p.2

/-- The fraction of the sums of a sample on which `g` is one. -/
def Lists.frequency [Nonempty ι] (x : Lists n ι) (g : BitString n → F2) : ℝ :=
  (unif (ι × ι)).pr fun p => g (x.sums p) = 1

/-! ## One function is balanced on all samples with different sums -/

/-- On different sums, the values of a random function are independent fair coins. -/
theorem Lists.pr_unbalanced_le [Nonempty ι] {x : Lists n ι} (different : Injective x.sums) (hδ : 0 ≤ δ) :
    ((unif (BitString n → F2)).pr fun g => δ ≤ |x.frequency g - 1 / 2|) ≤
      2 * exp (-(2 * Fintype.card ι ^ 2 * δ ^ 2)) := by
  have hoeffding := hoeffding_unif_frequency (ι := ι × ι) (fun b : F2 => b = 1) hδ
  rw [← pr_unif_comp (law_restrict different), pr_unif_eq] at hoeffding
  simpa [frequency, pr_unif (ι × ι), sq] using hoeffding

/-- The union bound over the samples. -/
theorem exists_balanced_on_samples [Nonempty ι] (hδ : 0 ≤ δ) (long : n + 1 ≤ Fintype.card ι * δ ^ 2) :
    ∃ g : BitString n → F2, ∀ x : Lists n ι, Injective x.sums → |x.frequency g - 1 / 2| < δ := by
  set K := Fintype.card ι with hK
  have one : (1 : ℝ) ≤ K := Nat.one_le_cast.2 Fintype.card_pos
  have count : (Fintype.card (Lists n ι) : ℝ) * 2 < exp (2 * K ^ 2 * δ ^ 2) := calc
    _ = (2 : ℝ) ^ (2 * n * K + 1) := by simp [← hK]; ring
    _ ≤ exp 1 ^ (2 * n * K + 1) := pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) _
    _ < _ := by
      rw [← exp_nat_mul, exp_lt_exp]
      push_cast
      linarith [mul_le_mul_of_nonneg_left long K.cast_nonneg]
  have union := (unif (BitString n → F2)).pr_exists_le_card_mul_const (p := 2 * exp (-(2 * K ^ 2 * δ ^ 2)))
    (E := fun (x : Lists n ι) g => Injective x.sums ∧ δ ≤ |x.frequency g - 1 / 2|) fun x => by
      by_cases different : Injective x.sums
      · exact (Law.pr_mono _ fun _ => And.right).trans (Lists.pr_unbalanced_le different hδ)
      · exact (Law.pr_eq_zero _ fun _ h => different h.1).trans_le (by positivity)
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv] at union
  obtain ⟨g, -, good⟩ := Law.exists_not_of_pr_lt_one _ (union.trans_lt ((div_lt_one (exp_pos _)).2 count))
  exact ⟨g, fun x different => not_le.1 fun bad => good ⟨x, different, bad⟩⟩

/-! ## Samples of a large sumset -/

/-- Independent uniform strings from the two summands. -/
def Sumset.sample (S : Sumset n) (ι : Type) [Fintype ι] : Law (Lists n ι) :=
  ((unifOn S.A S.A_nonempty).iid ι).prod ((unifOn S.B S.B_nonempty).iid ι)

/-- Each sum of a sample is distributed like the source, so the frequency is right on average. -/
theorem Sumset.ex_frequency [Nonempty ι] (S : Sumset n) (g : BitString n → F2) :
    ((S.sample ι).ex fun x => x.frequency g) = S.source.pr fun t => g t = 1 := by
  have one (p : ι × ι) : ((S.sample ι).ex fun x => ind (g (x.sums p) = 1)) = S.source.pr fun t => g t = 1 := by
    simp only [sample, Lists.sums, Law.ex_prod, fun a => Law.ex_pi_apply (fun _ => unifOn S.B S.B_nonempty) p.2
      fun b => ind (g (a + b) = 1)]
    exact Law.ex_pi_apply (fun _ : ι => unifOn S.A S.A_nonempty) p.1
      fun a => (unifOn S.B S.B_nonempty).ex fun b => ind (g (a + b) = 1)
  exact (Law.ex_comm _ _ fun (x : Lists n ι) p => ind (g (x.sums p) = 1)).trans (by simp only [one, Law.ex_const])

/-- Two independent strings from a large set are unlikely to have a given difference. -/
theorem pr_collision_le {A : Finset (BitString n)} (nonempty : A.Nonempty) (large : (2 : ℝ) ^ k ≤ #A) {i j : ι}
    (ne : i ≠ j) (b b' : BitString n) :
    (((unifOn A nonempty).iid ι).pr fun a => a i + b = a j + b') ≤ 1 / 2 ^ k := by
  rw [Law.pr_pi_update _ i]
  refine Law.ex_le_const _ fun a => ?_
  simp only [update_self, update_of_ne ne.symm, ← eq_sub_iff_add_eq]
  refine (mass_unifOn A nonempty _).trans_le ?_
  split_ifs
  exacts [one_div_le_one_div_of_le (by positivity) large, by positivity]

/-- The sums of a sample from a large sumset are nearly always different. -/
theorem Sumset.HasEntropy.pr_not_injective_le {S : Sumset n} (large : S.HasEntropy k) :
    ((S.sample ι).pr fun x => ¬Injective x.sums) ≤ Fintype.card ι ^ 4 / 2 ^ k := by
  have one (p q : ι × ι) : ((S.sample ι).pr fun x => x.sums p = x.sums q ∧ p ≠ q) ≤ 1 / 2 ^ k := by
    by_cases same : p = q
    · exact (Law.pr_eq_zero _ fun _ h => h.2 same).trans_le (by positivity)
    refine (Law.pr_mono _ fun _ => And.left).trans ?_
    obtain ne | ne := not_and_or.1 (mt Prod.ext_iff.2 same)
    · exact (Law.pr_prod' ..).trans_le (Law.ex_le_const _ fun b => pr_collision_le _ large.1 ne _ _)
    · refine (Law.pr_prod ..).trans_le (Law.ex_le_const _ fun a => ?_)
      simpa only [Lists.sums, add_comm (a _)] using pr_collision_le _ large.2 ne (a p.1) (a q.1)
  calc
    _ ≤ (S.sample ι).pr fun x => ∃ pq : (ι × ι) × ι × ι, x.sums pq.1 = x.sums pq.2 ∧ pq.1 ≠ pq.2 :=
      Law.pr_mono _ fun x => not_imp_comm.1 fun none p q eq => by_contra fun ne => none ⟨(p, q), eq, ne⟩
    _ ≤ _ := Law.pr_exists_le_card_mul_const _ fun pq => one pq.1 pq.2
    _ = _ := by simp only [Fintype.card_prod, Nat.cast_mul]; ring

/-- A function that is balanced on the samples with different sums is a sumset extractor. -/
theorem isSumsetExtractor_of_samples [Nonempty ι] (hδ : 0 ≤ δ)
    (balanced : ∀ x : Lists n ι, Injective x.sums → |x.frequency g - 1 / 2| < δ) (k : ℝ) :
    IsSumsetExtractor g k (δ + Fintype.card ι ^ 4 / 2 ^ k) := fun S large => calc
  _ = |(S.sample ι).ex fun x => x.frequency g - 1 / 2| := by rw [Law.ex_sub, S.ex_frequency, Law.ex_const]
  _ ≤ (S.sample ι).ex fun x => |x.frequency g - 1 / 2| := Law.abs_ex_le ..
  _ ≤ δ + (S.sample ι).pr fun x => ¬Injective x.sums := by
    refine Law.ex_le_add_pr _ hδ (fun x => ?_) fun x different => (balanced x (not_not.1 different)).le
    have : 0 ≤ x.frequency g ∧ x.frequency g ≤ 1 := ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  _ ≤ _ := add_le_add le_rfl large.pr_not_injective_le

/-! ## The parameters -/

/-- Lists of `n ^ 6` strings give the error `1 / n` for the entropy `30 log n`. -/
theorem exists_isSumsetExtractor (two : 2 ≤ n) :
    ∃ g : BitString n → F2, IsSumsetExtractor g (30 * logb 2 n) (1 / n) := by
  have : Nonempty (Fin (n ^ 6)) := ⟨⟨0, by positivity⟩⟩
  replace two : (2 : ℝ) ≤ n := by exact_mod_cast two
  have pos : (0 : ℝ) < n := by linarith
  have long : (n + 1 : ℝ) ≤ Fintype.card (Fin (n ^ 6)) * (1 / (2 * n)) ^ 2 := calc
    _ ≤ (2 ^ 3 * n / 4 : ℝ) := by linarith
    _ ≤ n ^ 3 * n / 4 := by gcongr
    _ = _ := by rw [Fintype.card_fin, Nat.cast_pow]; field_simp; norm_num
  have short : (Fintype.card (Fin (n ^ 6)) : ℝ) ^ 4 / 2 ^ (30 * logb 2 n) ≤ 1 / (2 * n) := calc
    _ = (1 / (n ^ 5 * n) : ℝ) := by
      rw [mul_comm 30, rpow_mul zero_le_two, rpow_logb two_pos one_lt_two.ne' pos, rpow_ofNat, Fintype.card_fin,
        Nat.cast_pow]
      field_simp
    _ ≤ _ := by gcongr; exact two.trans (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨g, balanced⟩ := exists_balanced_on_samples (by positivity) long
  refine ⟨g, (isSumsetExtractor_of_samples (by positivity) balanced _).mono le_rfl ?_⟩
  exact (add_le_add le_rfl short).trans_eq (by field_simp; norm_num)

/-- At the lengths of Theorem 1.1, logarithmic entropy is far less than `10⁻⁹ n`. -/
theorem thirty_mul_logb_le {m : ℕ} (large : 2 ^ m ≤ n) (exponent : 80 ≤ m) : 30 * logb 2 n ≤ n / 10 ^ 9 := by
  have root : 2 ^ 40 ≤ √n := le_sqrt_of_sq_le (by exact_mod_cast (Nat.pow_le_pow_right two_pos exponent).trans large)
  have logarithm : logb 2 n ≤ 4 * √n := by
    rw [logb, div_le_iff₀ (log_pos one_lt_two)]
    linarith [log_le_self (sqrt_nonneg n), log_sqrt n.cast_nonneg,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (sqrt_nonneg n), sqrt_nonneg n]
  linarith [mul_le_mul_of_nonneg_left root (sqrt_nonneg n), mul_self_sqrt n.cast_nonneg]

/-- The hypothesis of Theorem 1.1 can be met. -/
theorem extractors_exist : ExtractorsExist := fun _ two =>
  (exists_isSumsetExtractor two).imp fun _ extractor => ⟨extractor, fun large =>
    extractor.mono (thirty_mul_logb_le large (by decide)) le_rfl⟩

end FiveNGates
