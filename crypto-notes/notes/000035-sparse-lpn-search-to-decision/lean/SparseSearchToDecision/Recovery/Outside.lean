import Shared.LinearAlgebra.Estimates
import SparseSearchToDecision.Recovery.Luck
import SparseSearchToDecision.Recovery.Reading

/-!
# From a small fraction of keys to almost all keys (Lemma 8.4)

The test works only for a small fraction of the keys of `2 n` bits. Fix a region of `3 n` positions in a longer key, and
try many random selections of `2 n` positions from it, all on the same samples. If the key is nearly balanced on the
region, then the test works for one of the selections, and that try reads all the bits outside the region.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {Ω X Y : Type} {n N k M M' d s T : ℕ}

/-- A randomized circuit of size `s` reads `M` samples and lists `J` strings. If the key is nearly balanced on the
region `U`, then one of them agrees with it outside `U`, except with probability `1 / (4 n)`. -/
def ListsOutside [NeZero N] (model : Positions) (P : Predicate k) (U : Fin (3 * n) ↪ Fin N) (M s J T : ℕ) : Prop :=
  ∃ A : (Fin M → Sample N k) → Law (Fin J → Str N), RandomCirc A s ∧ ∀ x : Str N, NearlyBalanced T (x ∘ U) →
    ((((model.sample P x).iid (Fin M)).bind A).pr fun list => ¬∃ j, ∀ v ∉ Set.range U, list j v = x v) ≤ 1 / (4 * n)

/-- Runs `A` on the same input with `R` independent guesses drawn from `guess`. -/
def tries (guess : Law Ω) (A : Ω → X → Law Y) (R : ℕ) (W : X) : Law (Fin R → Y) :=
  (guess.iid (Fin R)).bind fun guesses => Law.pi fun i => A (guesses i) W

/-- All the tries fail only if no guess is lucky, or if the try with a lucky guess fails. -/
theorem pr_all_tries_fail_le {guess : Law Ω} {A : Ω → X → Law Y} {ν : Law X} {lucky : Ω → Prop} {fails : Y → Prop}
    {ε : ℝ} (R : ℕ) (nonneg : 0 ≤ ε) (works : ∀ ω, lucky ω → (ν.bind (A ω)).pr fails ≤ ε) :
    ((ν.bind (tries guess A R)).pr fun y => ∀ i, fails (y i)) ≤ ε + Real.exp (-(R * guess.pr lucky)) := by
  have given (guesses : Fin R → Ω) (some_lucky : ¬∀ i, ¬lucky (guesses i)) :
      (ν.ex fun W => (Law.pi fun i => A (guesses i) W).pr fun y => ∀ i, fails (y i)) ≤ ε := by
    obtain ⟨i, is_lucky⟩ := not_forall_not.1 some_lucky
    refine le_trans (ν.ex_mono fun W => ?_) (works _ is_lucky)
    exact (Law.pr_mono _ fun y all => all i).trans_eq (Law.pr_pi_apply (fun i => A (guesses i) W) i fails)
  have unlucky : ((guess.iid (Fin R)).pr fun guesses => ∀ i, ¬lucky (guesses i)) ≤
      Real.exp (-(R * guess.pr lucky)) := by
    rw [Law.pr_iid_forall guess (¬lucky ·), Law.pr_not, Fintype.card_fin]
    exact Real.one_sub_pow_le_exp_neg_mul (guess.pr_le_one _) R
  unfold tries
  rw [Law.bind_comm, Law.pr_bind]
  exact (Law.ex_le_add_pr _ nonneg (fun _ => Law.pr_le_one _ _) given).trans (add_le_add le_rfl unlucky)

/-- An error of `exp (-12 log n)` for each position leaves room for a union bound over all positions. -/
theorem union_over_positions_le (two : 2 ≤ n) (dense : N ≤ 8 * n) :
    N * (3 * Real.exp (-(12 * Nat.log 2 n : ℕ))) ≤ 1 / (8 * n) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have log_pos := Nat.log_pos one_lt_two two
  have digits : 192 * n ^ 2 ≤ 2 ^ (12 * Nat.log 2 n) :=
    calc _ ≤ 2 ^ 8 * (2 ^ (Nat.log 2 n + 1)) ^ 2 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le 2)
      _ ≤ _ := by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right two_pos (by omega)
  have each := exp_neg_le_one_div (a := 192 * n ^ 2) (M := 12 * Nat.log 2 n) (by positivity) (mod_cast digits)
  calc _ ≤ (8 * n : ℕ) * (3 * (1 / (192 * n ^ 2)) : ℝ) := by gcongr
    _ = 1 / (8 * n) := by push_cast; field_simp; norm_num

variable [NeZero n] [NeZero N] {model : Positions} {P : Predicate k}

/-- **Lemma 8.4.** A sensitive test for keys of `2 n` bits reads a longer key outside any region of `3 n` positions,
from `O(d² log n)` times as many samples. -/
theorem HasSensitiveTest.listsOutside (h : HasSensitiveTest model P (2 * n) M d s T) (U : Fin (3 * n) ↪ Fin N)
    (two : 2 ≤ n) (large : 2 * k ^ 2 ≤ n) (dense : N ≤ 8 * n) (M_pos : 0 < M) (d_pos : 0 < d)
    (enough : 16 * 8 ^ k * (24 * d ^ 2 * Nat.log 2 n * M) ≤ M') (n_le : 8 * n ≤ T) (M'_le : M' ≤ T)
    (T_le : T ^ 176 ≤ 2 ^ n) : ListsOutside model P U M' ((s + 1) * T ^ (2 * k + 220)) (T ^ 180 * T) T := by
  obtain ⟨u, test, circuit, often⟩ := h
  obtain ⟨r, batches⟩ : ∃ r, r = 24 * d ^ 2 * Nat.log 2 n := ⟨_, rfl⟩
  rw [← batches] at enough
  have log_pos := Nat.log_pos one_lt_two two
  have r_pos : 0 < r := by rw [batches]; positivity
  have r_le : r ≤ r * M := Nat.le_mul_of_pos_right r M_pos
  have batches_le : 16 * (r * M) ≤ T :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 (by positivity))).trans (enough.trans M'_le)
  have T_two : 2 ≤ T := by omega
  let read (ι : Fin (2 * n) ↪ Fin (3 * n)) (W : Fin M' → Sample N k) := readBits test u r T (U ∘ ι) W
  let flatten (lists : Fin (T ^ 180) → Fin T → Str N) (j : Fin (T ^ 180 * T)) :=
    lists (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨fun W => (tries (unif _) read (T ^ 180) W).map flatten, ?_, fun x balanced => ?_⟩
  · have one_try (ι) : RandomCirc (read ι) ((s + 1) * T ^ (2 * k + 30)) :=
      randomCirc_readBits circuit T_two (by omega) (by omega) (by omega) (by omega) M'_le
    have all_tries : RandomCirc (tries (unif _) read (T ^ 180)) _ := .coins _ fun ι => .pi fun i => one_try (ι i)
    refine (all_tries.map (IsProj.hasCirc (s := 0) (by fun_prop))).mono ?_
    rw [Fintype.card_fin]
    pow_bound
  let lucky (ι : Fin (2 * n) ↪ Fin (3 * n)) := Sensitive (acceptance model P test) u (1 / d) ((x ∘ U) ∘ ι)
  let fails (list : Fin T → Str N) := ¬∃ θ, ∀ v ∉ Set.range U, list θ v = x v
  have lucky_try_works (ι) (is_lucky : lucky ι) :
      (((model.sample P x).iid (Fin M')).bind (read ι)).pr fails ≤ 1 / (8 * n) := by
    have misread := pr_misread_le (ℓ := 12 * Nat.log 2 n) (J := T) (x := x) (U.injective.comp ι.injective) (by omega)
      (by omega) M_pos d_pos r_pos (by rw [batches]; ring) (by omega) enough is_lucky
    refine le_trans (Law.pr_mono _ fun list => mt ?_) (misread.trans (union_over_positions_le two dense))
    exact fun ⟨θ, right⟩ => ⟨θ, fun v outside => right v fun ⟨w, image⟩ => outside ⟨ι w, image⟩⟩
  have no_lucky_try : Real.exp (-((T ^ 180 : ℕ) * (unif _).pr lucky)) ≤ 1 / (8 * n) := by
    have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    have luck : 1 / T ^ 179 ≤ (unif _).pr lucky := le_pr_selection_good (by omega) T_le often balanced
    calc _ ≤ Real.exp (-((T ^ 180 : ℕ) * (1 / T ^ 179))) := by gcongr
      _ = Real.exp (-T) := by push_cast; congr 2; field_simp
      _ ≤ 1 / (8 * n) := exp_neg_le_one_div (by positivity) (mod_cast n_le.trans T.lt_two_pow_self.le)
  calc _ ≤ (((model.sample P x).iid (Fin M')).bind (tries (unif _) read (T ^ 180))).pr
          fun lists => ∀ i, fails (lists i) := by
        rw [← Law.bind_map, Law.pr_map]
        exact Law.pr_mono _ fun lists missing i ⟨θ, right⟩ =>
          missing ⟨finProdFinEquiv (i, θ), by simpa only [flatten, Equiv.symm_apply_apply] using right⟩
    _ ≤ 1 / (8 * n) + 1 / (8 * n) :=
        (pr_all_tries_fail_le _ (by positivity) lucky_try_works).trans (add_le_add le_rfl no_lucky_try)
    _ = 1 / (4 * n) := by ring

end SparseSearchToDecision.Recovery
