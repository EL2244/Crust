import CostOfPrivacy.Sampling.Lists

/-!
# Two parties need 2n oblivious transfers (Section 7)

We treat the three forms of output at once. In each of them, perhaps after one party's output is replaced by 0, the
outputs XOR to `f x`. A record then includes the party's output, as in Section 8, and the output need not be announced.
-/

noncomputable section

namespace CostOfPrivacy

open Finset Function Filter
open Real (logb logb_mul logb_pow logb_two_two_pow logb_two_le_logb_two logb_two_natCast_nonneg two_rpow_logb
  rpow_add rpow_sub rpow_natCast one_le_rpow rpow_le_rpow_of_exponent_le)

namespace TwoParties

variable {n ℓ : ℕ} {R M : Type} {D : Correlation 2 R} {f : Fn 2 n} {π : Protocol 2 n R M}

/-! ## The three forms of output -/

/-- The outputs XOR to `f x`, and neither party learns more than `f x`. -/
structure ComputesSum (π : Protocol 2 n R M) (D : Correlation 2 R) (f : Fn 2 n) : Prop where
  correct : ∀ x, (π.run D x).pr (fun e => ∑ j, π.result e j = f x) = 1
  privacy : ∀ j, π.LearnsOnly D {j} f

theorem computesSum_of_one_output (j : Fin 2) (correct : ∀ x, (π.run D x).pr (fun e => π.result e j = f x) = 1)
    (privacy : ∀ i, π.LearnsOnly D {i} f) : ∃ π' : Protocol 2 n R M, ComputesSum π' D f := by
  let π' : Protocol 2 n R M := { π with output := fun i v => if i = j then π.output i v else 0 }
  have received (e : π.Execution) (t) : π'.received e t = π.received e t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (fun r j => (fun i => π.send i j ⟨e i, r i⟩) :: r j) ih
  have view (e : π.Execution) (i) : π'.view e i = π.view e i := View.ext rfl (congrFun (received e _) i)
  have result (e : π.Execution) : ∑ i, π'.result e i = π.result e j :=
    (sum_ite_eq' univ j _).trans ((ite_eq_left (mem_univ j)).trans (congrArg (π.output j) (view e j)))
  have viewOf (S x) : π'.viewOf D S x = π.viewOf D S x := (π.run D x).map_congr fun e => funext fun i => view e i
  exact ⟨π', fun x => ((π.run D x).pr_congr fun e => (result e).congr_left).trans (correct x),
    fun i x x' hx hf => (viewOf _ x).trans ((privacy i x x' hx hf).trans (viewOf _ x').symm)⟩

theorem exists_computesSum (h : TwoPartyComputable D f) : ∃ (M : Type) (π : Protocol 2 n R M), ComputesSum π D f := by
  obtain ⟨M, π, both | ⟨j, one⟩ | shares⟩ := h
  · exact ⟨M, computesSum_of_one_output 0 (both.correct · 0) both.privacy⟩
  · refine ⟨M, computesSum_of_one_output j one.correct fun i => ?_⟩
    by_cases h : i = j
    · exact h ▸ one.privacy
    · exact fun _ _ hx _ => one.privacy_other i h hx
  · exact ⟨M, π, shares.correct, fun j _ _ hx _ => shares.privacy {j} (by simp) hx⟩

/-! ## The compression -/

/-- **Step 1.** The transcript and one party's record say nothing about the other input beyond the output. -/
theorem ComputesSum.hides (h : ComputesSum π D f) (τ : Transcript 2 M) (v : Fin 2 → Record n R) {I : Finset (Fin 2)}
    {j : Fin 2} (hj : j ∉ I) : Hides (π.likelihood D τ I v) f j := by
  have other : ∀ j i : Fin 2, i ≠ j ↔ i ∈ ({j + 1} : Finset (Fin 2)) := by decide
  exact fun x y same => Protocol.likelihood_eq
    (h.privacy (j + 1) _ _ (fun i hi => update_of_ne ((other j i).2 hi) _ _) same) (fun i => (other j i).1) hj v

/-- Half of each list is drawn from real executions, so as to catch rare records that make many matches. -/
def halfAndHalf {α : Type} (μ ν : Law α) : Law α := (unif Bool).bind fun b => bif b then ν else μ

theorem mass_halfAndHalf {α : Type} (μ ν : Law α) (a : α) : (halfAndHalf μ ν).mass a = (μ.mass a + ν.mass a) / 2 :=
  ex_unif_bool _

/-- **Step 2.** The matches are plentiful and spread out, in the sense of the covering lemma. -/
theorem ComputesSum.spread (h : ComputesSum π D f) (hf : Balanced f) {τ Q} (samples : π.Samples D τ Q) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (cheap : 2 ^ maxInfo D ≤ ρ ^ 2) (v : Fin 2 → Record n R) (I : Finset (Fin 2)) :
    (2 ^ n / 3) ^ 2 * (π.given D τ).pr (fun v' => Agree I v v' ∧ inputs v' = inputs v) ≤
      ∏ j ∈ I, 2 * (2 ^ n / 3) * ρ * (halfAndHalf ((π.given D τ).map (· j)) (Q j)).mass (v j) := by
  have nonneg (x) : 0 ≤ π.likelihood D τ I v x := Law.pr_nonneg _ _
  have weight (j) : 2 * (2 ^ n / 3) * ρ * (halfAndHalf ((π.given D τ).map (· j)) (Q j)).mass (v j) =
      2 ^ n / 3 * (ρ * ((π.given D τ).pr (Agree {j} v) + (Q j).mass (v j))) := by
    rw [mass_halfAndHalf, Law.mass_map, Law.pr_congr _ (F := Agree {j} v) fun _ => by simp [Agree]]; ring
  simp only [weight]
  obtain rfl | ⟨j, rfl⟩ | rfl := (by decide : ∀ I : Finset (Fin 2), I = ∅ ∨ (∃ j, I = {j}) ∨ I = univ) I
  · -- With no record fixed, privacy spreads the matches over the table.
    exact (samples.spread (hf.spread_table nonneg fun j => h.hides τ v (notMem_empty j)) _).trans (Law.pr_le_one _ _)
  · -- With one record fixed, it spreads them over a row or a column.
    rw [prod_singleton, sq, mul_assoc]
    have line := samples.spread (hf.spread_line nonneg (h.hides τ v (j := j + 1) (by simp))) (inputs v)
    refine mul_le_mul_of_nonneg_left (line.trans ?_) (by positivity)
    exact (le_add_of_nonneg_right (Law.mass_nonneg _ _)).trans (le_mul_of_one_le_left (by positivity) hρ)
  · -- With both fixed, we use that the protocol is cheap.
    calc _ ≤ (2 ^ n / 3) ^ 2 * (2 ^ maxInfo D * ∏ j, (Q j).mass (v j)) := by
          gcongr; exact (Law.pr_mono _ fun _ => And.left).trans (samples.plentiful univ v)
      _ ≤ (2 ^ n / 3) ^ 2 * (ρ ^ 2 * ∏ j, (Q j).mass (v j)) := by gcongr
      _ = ∏ j, 2 ^ n / 3 * (ρ * (Q j).mass (v j)) := by simp only [Fin.prod_univ_two]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Law.pr_nonneg _ _)

/-- **Step 3.** Two lists of about `2ⁿ ρ` records, where `ρ² = 2 ^ maxInfo D`, compress the function. -/
theorem ComputesSum.listsCompress (h : ComputesSum π D f) (hf : Balanced f) (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (cheap : 2 ^ maxInfo D ≤ ρ ^ 2) (short : 256 * (n + ℓ) * ρ ≤ 2 ^ n) : ListsCompress D ℓ (2 ^ n / 18) f := by
  obtain ⟨τ, Q, samples⟩ := π.exists_samples D
  have θ_pos : 0 < 2 * (2 ^ n / 3) * ρ := by positivity
  refine listsCompress_of_spread (π.given D τ) _ (by positivity) θ_pos.le θ_pos (fun _ => Protocol.match_of_mem_given)
    (fun v sampled => samples.correct h.correct v fun j => ?_) (fun v _ => h.spread hf samples hρ cheap v) ?_
  · obtain ⟨_ | _, -, hv⟩ := Law.mem_support_bind.1 (sampled j)
    · obtain ⟨v', hv', e⟩ := Law.mem_support_map.1 hv
      exact e ▸ samples.mem_support hv' j
    · exact hv
  · rw [div_self θ_pos.ne']
    have s_ge : (1 : ℝ) ≤ n + ℓ := by exact_mod_cast le_add_right hn
    generalize (n : ℝ) + ℓ = s, (2 : ℝ) ^ n = N at short s_ge
    have h₁ : s ≤ s * ρ := le_mul_of_one_le_right (by linarith) hρ
    have h₂ : ρ ≤ s * ρ := le_mul_of_one_le_left (by linarith) s_ge
    have N_ge : 256 ≤ N := by linarith
    have h₃ : N * (ρ * (s + 2)) ≤ N * (3 * N / 256) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h₄ : N * 256 ≤ N * N := mul_le_mul_of_nonneg_left N_ge (by linarith)
    norm_num
    linarith

/-- The unbalanced functions and the compressible ones, together. -/
theorem failure_le (hn : 10 ≤ n) :
    4 * (2 ^ n) ^ 2 * 2 ^ (-(2 ^ n / 18) : ℝ) + 2 ^ (-(2 ^ n / 18) : ℝ) ≤ (2 : ℝ) ^ (-(2 ^ n / 32) : ℝ) := by
  have large : 100 * n ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => omega
  have large : (100 : ℝ) * n ≤ 2 ^ n := by exact_mod_cast large
  have one : (1 : ℝ) ≤ (2 ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  calc _ ≤ (2 : ℝ) ^ (n * 2 + 3) * 2 ^ (-(2 ^ n / 18) : ℝ) := by
        rw [pow_add, pow_mul, ← add_one_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
        rw [← rpow_natCast 2 (n * 2 + 3), ← rpow_add two_pos]
        have : (10 : ℝ) ≤ n := by exact_mod_cast hn
        exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

end TwoParties

open TwoParties in
/-- **Theorem 7.1.** -/
theorem two_party_bound : TwoPartyBound := by
  intro n ℓ R _ D short cheap
  have info := maxInfo_nonneg D
  have eight : (8 : ℝ) ≤ n := by linarith [Nat.cast_add (R := ℝ) n ℓ ▸ logb_two_natCast_nonneg (n + ℓ)]
  have size : (2 : ℝ) ^ 3 ≤ n + ℓ := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hn : 10 ≤ n := by
    have := logb_two_le_logb_two (by norm_num) size
    rw [logb_two_two_pow] at this
    exact (Nat.cast_le (α := ℝ)).1 (by push_cast at this ⊢; linarith)
  refine (fraction_le_add fun f hf => ?_).trans <|
    (add_le_add (fraction_not_balanced n) (fraction_listsCompress D short (2 ^ n / 18))).trans (failure_le hn)
  obtain ⟨M, π, h⟩ := exists_computesSum hf
  refine imp_iff_not_or.1 fun balanced => h.listsCompress balanced (by omega) (ρ := 2 ^ (n - logb 2 (n + ℓ) - (8 : ℕ)))
    (one_le_rpow one_le_two (by push_cast; linarith)) ?_ (le_of_eq ?_)
  · rw [sq, ← rpow_add two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  · have pos : (0 : ℝ) < n + ℓ := by linarith
    rw [rpow_sub two_pos, rpow_sub two_pos, two_rpow_logb pos, rpow_natCast, rpow_natCast]
    field_simp
    norm_num

/-- **Corollary 7.2.** We take a union bound over the number of OTs. -/
theorem ot_bound : OTBound := by
  refine .of_le (bound := fun n => 2 * n * 2 ^ (-n : ℝ)) (by growth) ?_
  filter_upwards [eventually_ge_atTop 1, (by growth : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ 2 ^ n / 32)] with n hn large
  have small := rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg large)
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have log_n := logb_two_natCast_nonneg n
  have each (m : ℕ) (few : m ≤ 2 * n - 2 * logb 2 n - 21) :=
    two_party_bound n (2 * m) _ (copies m randomOT) (by simp [pow_mul]) <| by
      have five := logb_two_le_logb_two (x := 5 ^ 2) (y := 2 ^ 5) (by norm_num) (by norm_num)
      have record := logb_two_le_logb_two (x := n + 2 * m) (y := 5 * n) (by positivity) (by linarith)
      rw [logb_two_two_pow, logb_pow] at five
      rw [logb_mul (by norm_num) n_pos.ne'] at record
      rw [maxInfo_randomOTs]
      push_cast at five ⊢
      linarith
  let few := (range (2 * n)).filter fun m : ℕ => m ≤ 2 * n - 2 * logb 2 n - 21
  refine (fraction_mono fun f h => ?_).trans <|
    (Law.pr_exists_mem_le_card_mul _ few fun m hm => (each m (mem_filter.1 hm).2).trans small).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans (card_range _).le) (by positivity))
  simp only [not_forall, not_lt] at h
  obtain ⟨m, computable, le⟩ := h
  exact ⟨m, mem_filter.2 ⟨mem_range.2 ((Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith)), le⟩, computable⟩

end CostOfPrivacy
