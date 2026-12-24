import ConstantNoise.Coins.Best
import ConstantNoise.Decoding.Lightest
import ConstantNoise.Programming.Solvers

/-!
# The two problems can be solved

The assumptions fail at a large enough cost. With the paper's parameters and within the limit on memory, a program that looks
the answer up in its text solves each problem. It runs for a short time, so the text has to count towards the cost.
-/

noncomputable section
namespace ConstantNoise.Examples
open Complexity Finset Decoding

/-- Draw 20,000 samples, and look up the vector that agrees with most of them. -/
theorem lpn_is_solvable : ∃ cost : ℕ, LPNSolvable 4352 cost (2 ^ 144) := by
  obtain ⟨k, m, cap, hk, hm, hcap⟩ : ∃ k m cap : ℕ, k = 4352 ∧ m = 20000 ∧ cap = 2 ^ 21 := ⟨_, _, _, rfl, rfl, rfl⟩
  let best (e : Fin m → Equation k) : Str k :=
    bestVector fun i : Fin cap => ((List.ofFn fun j => some (e j)).filterMap id).getD i 0
  have sample : ReadsOnly (fun (s : Secret k) (_ : Unit) => lpnSample s.value) _ := Routine.sample
  have table : ReadsOnly (fun (_ : Secret k) e => .pure (best e)) _ := Routine.decisionTree best
  have solver := (ReadsOnly.pi (n := m) fun _ => sample).bind (table.comp_proj (·.2))
  rw [← hk]
  refine ⟨_, solver.routine.solvesLPN (by omega) ?_ le_rfl ?_ (Law.const_le_ex _ fun s => ?_)⟩
  · count_costs; norm_num [hk, hm]
  · count_costs; norm_num [hk, hm]
  have same : (lpnSample s).map some = ((bernoulliBit (1 / 16)).map some).bind (equationWith s) := Law.ext' fun φ => by
    simp only [lpnSample, equationWith, Law.ex_map, Law.ex_bind, Option.map_some, dotProduct_comm s]
    exact Law.ex_comm _ _ _
  have mass (e : F2) : ((bernoulliBit (1 / 16)).map some).mass (some e) = if e = 1 then 1 / 16 else 1 - 1 / 16 :=
    (Law.mass_map_of_injective _ (Option.some_injective _) e).trans (mass_bernoulliBit (by norm_num) (by norm_num) e)
  have read := reading (z := s) (Z := .univ) (b := k) (m := m) (cap := cap) (p := 1 / 8) (p' := 15 / 8)
    (by rw [mass, ite_eq_right zero_ne_one]; norm_num) (by rw [mass, ite_eq_left rfl]; norm_num) (by norm_num) (by simp)
    (by norm_num [hm, hcap])
  have small : Real.exp (0.13863 * k - m * info (1 / 8) (15 / 8) / 12) ≤ 0.4 :=
    (Real.exp_le_exp.2 (by rw [info_of_le (by norm_num)]; norm_num [hk, hm])).trans
      (Real.exp_neg_one_lt_d9.le.trans (by norm_num))
  rw [← same, collect, Law.iid, Law.pi_map] at read
  refine le_trans (by linarith) (read.trans (Law.pr_mono _ fun _ => bestVector_eq))

/-- Look up a set of 29 rows with the given sum. There is hardly ever a second one. -/
theorem sd_is_solvable : ∃ cost : ℕ, SDSolvable 1368000 4520 29 cost (2 ^ 144) := by
  classical
  obtain ⟨n, k, w, hn, hk, hw⟩ : ∃ n k w : ℕ, n = 1368000 ∧ k = 4520 ∧ w = 29 := ⟨_, _, _, rfl, rfl, rfl⟩
  let find (p : (Fin n → Str k) × Str k) : Str n :=
    indicator (Classical.epsilon fun x : Finset (Fin n) => #x = w ∧ syndrome x p.1 = p.2)
  have table : Procedure (fun p => .pure (find p)) _ := Routine.decisionTree find
  rw [← hn, ← hk, ← hw]
  refine ⟨_, table.solvesSD (by norm_num [hn, hk]) ?_ le_rfl ?_ ?_⟩
  · count_costs; norm_num [hn, hk]
  · count_costs; norm_num [hn, hk]
  rw [Law.ex_comm]
  refine Law.const_le_ex_support _ fun x mem => ?_
  have size : #x = w := card_of_mem_uniformSet (by omega) mem
  have others := pr_same_sum_le (M := k) (univ.powersetCard w) indicator (indicator x)
  have few : (#((univ : Finset (Fin n)).powersetCard w) : ℝ) / 2 ^ k ≤ 0.4 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)]
    have : (n.choose w : ℝ) ≤ (2 ^ 21) ^ w := by
      exact_mod_cast (Nat.choose_le_pow n w).trans (Nat.pow_le_pow_left (by omega) w)
    have : (2 : ℝ) ^ (21 * w + 2) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_add, pow_mul] at this
    linarith [show (0 : ℝ) ≤ (2 ^ 21) ^ w by positivity]
  have unique := (unif (Fin n → Str k)).pr_not fun H =>
    ∃ y ∈ univ.powersetCard w, indicator y ≠ indicator x ∧ combine (indicator y) H = combine (indicator x) H
  refine le_trans (by linarith) (unique.ge.trans (Law.ex_mono _ fun H => ?_))
  split_ifs with alone
  · have spec := Classical.epsilon_spec (p := fun y : Finset (Fin n) => #y = w ∧ syndrome y H = syndrome x H) ⟨x, size, rfl⟩
    have found : find (H, syndrome x H) = indicator x := by_contra fun ne =>
      alone ⟨_, mem_powersetCard_univ.2 spec.1, ne, by rw [indicator_combine, indicator_combine]; exact spec.2⟩
    rw [Law.pr_pure, ite_eq_left fun i => by simp [found, indicator_apply]]
  · exact Law.pr_nonneg _ _

end ConstantNoise.Examples
