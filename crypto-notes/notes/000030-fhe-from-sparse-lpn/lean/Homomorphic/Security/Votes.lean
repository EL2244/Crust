import Homomorphic.Background.Majority
import Homomorphic.Tables.Errors
import Shared.LinearAlgebra.Numerical

/-!
# Predicted labels determine the secret (Steps 1 and 2 in the proof of Lemma 9.1)

Suppose that a function predicts `⟨a, s⟩` on three quarters of the rows `a` that contain the position `i`. A sample that contains
`j` but not `i` is compared with the prediction for the row in which `j` is replaced by `i`, and so it votes for `sᵢ + sⱼ`.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset Real

variable {n k Q : ℕ} {η : ℝ}

/-! ## A uniform row -/

theorem pr_row_swap (fits : k ≤ n) (i j : Fin n) (E : Str n → Prop) :
    ((fixedWeight n k).pr fun a => E (a ∘ Equiv.swap i j)) = (fixedWeight n k).pr E :=
  congrArg (·.pr E) (fixedWeight_map_perm fits (Equiv.swap i j))

theorem sum_pr_row (fits : k ≤ n) (E : Str n → Prop) :
    ∑ i, ((fixedWeight n k).pr fun a => a i = 1 ∧ E a) = k * (fixedWeight n k).pr E := by
  classical
  rw [← Law.ex_card_filter, Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_congr_support _ fun a mem => ?_
  have weight := (mem_support_fixedWeight fits).1 mem
  simp only [hammingNorm, bit_ne_zero] at weight
  by_cases holds : E a <;> simp [holds, weight]

theorem pr_row_contains (fits : k ≤ n) (i : Fin n) : ((fixedWeight n k).pr fun a => a i = 1) = k / n := by
  have same (j) : ((fixedWeight n k).pr fun a => a j = 1) = (fixedWeight n k).pr fun a => a i = 1 := by
    simpa using pr_row_swap fits i j fun a => a i = 1
  have total := sum_pr_row fits fun _ => True
  simp only [and_true, Law.pr_true, mul_one] at total
  rw [← total, sum_congr rfl fun j _ => same j]
  simp [i.pos.ne']

theorem le_pr_row_votes (wide : 5 * k ≤ n) {i j : Fin n} (ne : j ≠ i) :
    4 / 5 * (k / n) ≤ (fixedWeight n k).pr fun a => a j = 1 ∧ a i = 0 := by
  have fits : k ≤ n := by omega
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have most (j') : ((fixedWeight n k).pr fun a => a j' = 1 ∧ a i = 0) ≤ (fixedWeight n k).pr fun a => a j = 1 ∧ a i = 0 := by
    rcases eq_or_ne i j' with rfl | ne'
    · exact Law.pr_mono _ fun a h => absurd (h.1.symm.trans h.2) one_ne_zero
    · simpa [Equiv.swap_apply_of_ne_of_ne ne.symm ne'] using (pr_row_swap fits j j' fun a => a j = 1 ∧ a i = 0).le
  have total := (sum_pr_row fits fun a => a i = 0).ge.trans (sum_le_sum fun j' _ => most j')
  have absent : ((fixedWeight n k).pr fun a => a i = 0) = 1 - k / n := by
    rw [← pr_row_contains fits i, ← Law.pr_not]
    exact Law.pr_congr _ fun a => by rw [← bit_ne_zero, not_not]
  have rare : (k / n : ℝ) ≤ 1 / 5 := by rw [div_le_div_iff₀ pos (by norm_num)]; norm_cast; omega
  rw [absent, sum_const, card_fin, nsmul_eq_mul] at total
  rw [← mul_div_assoc, div_le_iff₀ pos]
  nlinarith [k.cast_nonneg (α := ℝ)]

/-! ## The votes -/

/-- The vote of the sample `x` for `sᵢ + sⱼ`, given a guess of the label of its row with `j` replaced by `i`. -/
def vote (i j : Fin n) (x : Str n × F2) (guess : F2) : Option F2 := if x.1 j = 1 ∧ x.1 i = 0 then some (x.2 + guess) else none

/-- Find all the sums `sᵢ + sⱼ` by votes, and add the result of one more vote, which is `sᵢ` if `k` is odd and 0 if it is even. -/
def secretOfVotes (i : Fin n) (x : Fin Q → Str n × F2) (guess : Fin n → Fin Q → F2) : Str n :=
  let sums : Str n := fun j => tally fun t => vote i j (x t) (guess j t)
  fun j => sums j + majority fun t => (x t).2 + (x t).1 ⬝ᵥ sums

theorem swap_dotProduct {a : Str n} {i j : Fin n} (hj : a j = 1) (hi : a i = 0) (s : Str n) :
    (a ∘ Equiv.swap i j) ⬝ᵥ s = a ⬝ᵥ s + (s i + s j) := by
  have ne : i ≠ j := fun eq => by simp [eq, hj] at hi
  have : a ∘ Equiv.swap i j = a + (Pi.single i 1 + Pi.single j 1) := funext fun q => by
    by_cases qi : q = i <;> by_cases qj : q = j <;> simp_all [Equiv.swap_apply_def, CharTwo.add_self_eq_zero]
  simp [this]

variable {predict : Str n → F2} {s : Str n} {i : Fin n}

theorem pr_vote_wrong_le (wide : 5 * k ≤ n) (quiet : η ≤ 1 / 16) {j : Fin n} (ne : j ≠ i)
    (good : ((fixedWeight n k).pr fun a => a i = 1 ∧ predict a ≠ a ⬝ᵥ s) ≤ k / n / 4) :
    (((sample k η s).iid (Fin Q)).pr fun x => tally (fun t => vote i j (x t) (predict ((x t).1 ∘ Equiv.swap i j))) ≠ s i + s j) ≤
      (1 - k / n / 40) ^ Q := by
  classical
  refine (pr_tally_ne_le _ (fun _ x => vote i j x (predict (x.1 ∘ Equiv.swap i j))) _ (θ := 3 / 4) (c := 1 - k / n / 40)
    (by norm_num) (by norm_num) fun _ => ?_).trans_eq (by simp)
  have often := le_pr_row_votes wide ne
  set p := (fixedWeight n k).pr fun a => a j = 1 ∧ a i = 0
  set right := (sample k η s).pr fun x => vote i j x (predict (x.1 ∘ Equiv.swap i j)) = some (s i + s j)
  set wrong := (sample k η s).pr fun x => vote i j x (predict (x.1 ∘ Equiv.swap i j)) = some (s i + s j + 1)
  have cast : p ≤ right + wrong := by
    refine le_of_eq_of_le ?_ (Law.pr_le_add _ (E := fun x : Str n × F2 => x.1 j = 1 ∧ x.1 i = 0) fun x votes => ?_)
    · exact Law.ex_congr (fixedWeight n k) fun a => ((bernoulliBit η).ex_const _).symm
    · simp only [vote, ite_eq_left votes, Option.some.injEq]
      exact (by decide : ∀ x b : F2, x = b ∨ x = b + 1) _ _
  -- A wrong vote needs a wrong prediction or a noisy sample.
  have seldom : wrong ≤ ((fixedWeight n k).pr fun a => a i = 1 ∧ predict a ≠ a ⬝ᵥ s) + 1 / 16 * p := by
    rw [← pr_row_swap (by omega) i j, Law.pr_eq, show p = _ from Law.pr_eq _ _, ← Law.ex_const_mul, ← Law.ex_add]
    refine (Law.pr_bind _ _ _).trans_le (Law.ex_mono _ fun a => ?_)
    rw [Law.pr_map]
    by_cases votes : a j = 1 ∧ a i = 0
    swap
    · rw [Law.pr_eq_zero _ fun e => by simp [vote, ite_eq_right votes]]
      split_ifs <;> norm_num
    by_cases exact : predict (a ∘ Equiv.swap i j) = (a ∘ Equiv.swap i j) ⬝ᵥ s
    · rw [ite_eq_right fun h => h.2 exact, ite_eq_left votes, zero_add, mul_one]
      refine (Law.pr_mono _ fun e => ?_).trans (pr_noisy_le quiet (by norm_num))
      simp only [vote, ite_eq_left votes, Option.some.injEq, exact, swap_dotProduct votes.1 votes.2]
      exact (by decide : ∀ y e b : F2, y + e + (y + b) = b + 1 → e ≠ 0) _ _ _
    · rw [ite_eq_left ⟨by simpa using votes.1, exact⟩, ite_eq_left votes]
      exact (Law.pr_le_one _ _).trans (by norm_num)
  norm_num
  linarith

/-- The votes recover the secret, except with probability `n exp (-k Q / 40 n)`. -/
theorem pr_not_recovers_le (wide : 5 * k ≤ n) (quiet : η ≤ 1 / 16)
    (good : ((fixedWeight n k).pr fun a => a i = 1 ∧ predict a ≠ a ⬝ᵥ s) ≤ k / n / 4) :
    (((sample k η s).iid (Fin Q)).pr fun x => ¬Recovers k (secretOfVotes i x fun j t => predict ((x t).1 ∘ Equiv.swap i j)) s) ≤
      n * exp (-(Q * (k / n / 40))) := by
  have rare : (k / n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast by omega) n.cast_nonneg
  let Wrong (j : Fin n) (x : Fin Q → Str n × F2) : Prop :=
    if j = i then (majority fun t => (x t).2 + (x t).1 ⬝ᵥ fun j => s i + s j) ≠ k * s i
    else tally (fun t => vote i j (x t) (predict ((x t).1 ∘ Equiv.swap i j))) ≠ s i + s j
  have each (j) : ((sample k η s).iid (Fin Q)).pr (Wrong j) ≤ (1 - k / n / 40) ^ Q := by
    by_cases same : j = i
    swap
    · simpa only [Wrong, ite_eq_right same] using pr_vote_wrong_le wide quiet same good
    simp only [Wrong, ite_eq_left same]
    refine (pr_majority_ne_le _ (fun _ (x : Str n × F2) => x.2 + x.1 ⬝ᵥ fun j => s i + s j) _ fun _ => ?_).trans
      (by rw [Fintype.card_fin]; exact pow_le_pow_left₀ (by norm_num) (by linarith) _)
    refine (Law.pr_bind _ _ _).trans_le (Law.ex_le_const_support _ fun a mem => ?_)
    have shift : (a ⬝ᵥ fun j => s i + s j) = k * s i + a ⬝ᵥ s := by
      simp only [dotProduct, mul_add, sum_add_distrib, ← sum_mul, sum_eq_weight a, (mem_support_fixedWeight (by omega)).1 mem]
    simp only [Law.pr_map, shift]
    exact (Law.pr_mono _ fun e => (by decide : ∀ y e b : F2, y + e + (b + y) ≠ b → e ≠ 0) _ _ _).trans
      (pr_noisy_le (by linarith) (by norm_num))
  refine (Law.pr_mono _ fun x fails => ?_).trans ((Law.pr_exists_le_card_mul_const _ fun j =>
    (each j).trans (one_sub_pow_le_exp_neg_mul (by linarith) Q)).trans_eq (by simp))
  by_contra right
  have sums (j) : tally (fun t => vote i j (x t) (predict ((x t).1 ∘ Equiv.swap i j))) = s i + s j := by
    rcases eq_or_ne j i with rfl | ne
    · simp [tally, vote, CharTwo.add_self_eq_zero, (by decide : ∀ b : F2, ¬(b = 1 ∧ b = 0))]
    · exact by_contra fun wrong => right ⟨j, (ite_eq_right ne).mpr wrong⟩
  have last : (majority fun t => (x t).2 + (x t).1 ⬝ᵥ fun j => s i + s j) = k * s i :=
    by_contra fun wrong => right ⟨i, (ite_eq_left rfl).mpr wrong⟩
  refine fails ?_
  simp only [secretOfVotes, sums, last, Recovers, ← ZMod.natCast_eq_zero_iff_even]
  rcases F2.eq_zero_or_one (s i) with hs | hs <;> rcases F2.eq_zero_or_one (k : F2) with hk | hk <;>
    simp [hs, hk, funext_iff, add_comm (1 : F2) (s _), add_assoc, CharTwo.add_self_eq_zero]

end Homomorphic
