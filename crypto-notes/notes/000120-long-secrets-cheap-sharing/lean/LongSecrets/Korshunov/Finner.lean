import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen
/-!
# Finner's inequality (Lemma 9.3)

This is Hölder's inequality for a product of functions of independent coins, in which each coin matters to at most `j` of the factors.
-/
namespace LongSecrets
open Finset Real
variable {Ω C α ι : Type} {j : ℕ}

/-- Hölder's inequality with at most `j` factors. -/
private theorem holder_of_card_le (ν : Law Ω) {I : Finset ι} (few : #I ≤ j) {G : ι → Ω → ℝ} (nonneg : ∀ i a, 0 ≤ G i a) :
    (ν.ex fun a => ∏ i ∈ I, G i a ^ (j : ℝ)⁻¹) ≤ ∏ i ∈ I, ν.ex (G i) ^ (j : ℝ)⁻¹ := by
  rcases I.eq_empty_or_nonempty with rfl | nonempty
  · simp
  have mean (i) := ν.ex_nonneg _ (nonneg i)
  refine le_of_pow_le_pow_left₀ nonempty.card_pos.ne' (prod_nonneg fun i _ => rpow_nonneg (mean i) _)
    ((ν.holder_prod I _ fun i _ a _ => rpow_nonneg (nonneg i a) _).trans ?_)
  rw [← prod_pow]
  refine prod_le_prod₀ (fun i _ => ν.ex_nonneg _ fun a => pow_nonneg (rpow_nonneg (nonneg i a) _) _) fun i _ => ?_
  simp only [← rpow_natCast, ← rpow_mul (nonneg i _), ← rpow_mul (mean i)]
  exact ν.jensen_rpow_of_le_one (fun a _ => nonneg i a) (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (by rw [inv_mul_eq_div]; exact div_le_one_of_le₀ (Nat.cast_le.2 few) j.cast_nonneg)

/-- Constant factors need not be counted. -/
private theorem holder_of_few_vary (ν : Law Ω) {I : Finset ι} (varies : ι → Prop) [DecidablePred varies]
    (few : #{i ∈ I | varies i} ≤ j) {G : ι → Ω → ℝ} (nonneg : ∀ i a, 0 ≤ G i a)
    (constant : ∀ i, ¬varies i → ∀ a a', G i a = G i a') :
    (ν.ex fun a => ∏ i ∈ I, G i a ^ (j : ℝ)⁻¹) ≤ ∏ i ∈ I, ν.ex (G i) ^ (j : ℝ)⁻¹ := by
  have rest (a) : ∏ i ∈ I with ¬varies i, G i a ^ (j : ℝ)⁻¹ = ∏ i ∈ I with ¬varies i, ν.ex (G i) ^ (j : ℝ)⁻¹ :=
    prod_congr rfl fun i hi => by rw [ν.ex_congr fun a' => constant i (mem_filter.1 hi).2 a' a, ν.ex_const]
  simp only [← prod_filter_mul_prod_filter_not I varies, rest, Law.ex_mul_const]
  exact mul_le_mul_of_nonneg_right (holder_of_card_le ν few nonneg)
    (prod_nonneg fun i _ => rpow_nonneg (ν.ex_nonneg _ (nonneg i)) _)

/-- The induction on the number of coins. -/
private theorem finner_fin {m : ℕ} (μ : Fin m → Law Ω) (I : Finset ι) (reads : ι → Finset (Fin m))
    (few : ∀ c, #{i ∈ I | c ∈ reads i} ≤ j) (G : ι → (Fin m → Ω) → ℝ) (nonneg : ∀ i x, 0 ≤ G i x)
    (depends : ∀ i, DependsOn (G i) (reads i)) :
    ((Law.pi μ).ex fun x => ∏ i ∈ I, G i x ^ (j : ℝ)⁻¹) ≤ ∏ i ∈ I, (Law.pi μ).ex (G i) ^ (j : ℝ)⁻¹ := by
  induction m with
  | zero => simp only [Law.pi_of_isEmpty μ Fin.elim0, Law.ex_pure, le_refl]
  | succ m ih =>
    simp only [Law.pi_finCons μ, Law.ex_bind, Law.ex_map]
    refine ((μ 0).ex_mono fun a => ih _ (fun i => {c | c.succ ∈ reads i}) (fun c => by simpa using few c.succ)
      (fun i x => G i (Fin.cons a x)) (fun i _ => nonneg i _)
      fun i x y agree => depends i (Fin.cases (by simp) (by simpa using agree))).trans ?_
    exact holder_of_few_vary (μ 0) (0 ∈ reads ·) (few 0) (fun i _ => Law.ex_nonneg _ _ fun _ => nonneg i _)
      fun i unread a a' => Law.ex_congr _ fun x => depends i (Fin.cases (absurd · unread) (by simp))

/-- **Lemma 9.3 (Finner).** The coins `c : C` are independent, and coin `c` has the law `μ c`, with any number of outcomes. The function
`g i` depends only on the coins in `reads i`, and each coin is read by at most `j` of the functions. -/
theorem finner [Finite C] [DecidableEq C] (μ : C → Law Ω) (hj : 1 ≤ j) (I : Finset ι) (reads : ι → Finset C)
    (few : ∀ c, #{i ∈ I | c ∈ reads i} ≤ j) (g : ι → (C → Ω) → ℝ) (nonneg : ∀ i x, 0 ≤ g i x)
    (depends : ∀ i, DependsOn (g i) (reads i)) :
    ((Law.pi μ).ex fun x => ∏ i ∈ I, g i x) ≤ ∏ i ∈ I, ((Law.pi μ).ex fun x => g i x ^ j) ^ (j : ℝ)⁻¹ := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  have numbered : Law.pi μ = (Law.pi fun k => μ (e.symm k)).map fun y c => y (e c) := by
    simpa using (Law.pi_map_comp (fun k => μ (e.symm k)) e.injective).symm
  have := finner_fin (j := j) (fun k => μ (e.symm k)) I (fun i => {k | e.symm k ∈ reads i}) (fun k => by simpa using few (e.symm k))
    (fun i y => g i (fun c => y (e c)) ^ j) (fun i y => pow_nonneg (nonneg i _) j)
    fun i y y' agree => congrArg (· ^ j) (depends i fun c hc => agree (e c) (by simpa using hc))
  simpa only [numbered, Law.ex_map, pow_rpow_inv_natCast (nonneg _ _) (Nat.one_le_iff_ne_zero.1 hj)] using this

variable [Fintype α] [DecidableEq α]

/-- Tossing a fair coin for each element of `U` chooses a uniform subset. -/
theorem ex_filter (U : Finset α) (φ : Finset α → ℝ) :
    (((unif Bool).iid α).ex fun x => φ {y ∈ U | x y}) = (∑ S ∈ U.powerset, φ S) / 2 ^ #U := by
  have each {S} (hS : S ⊆ U) : (((unif Bool).iid α).pr fun x => {y ∈ U | x y} = S) = (2 ^ #U)⁻¹ := by
    rw [Law.pr_congr (F := fun x => ∀ y ∈ U, x y = decide (y ∈ S)) _ fun x => by simp only [Finset.ext_iff, mem_filter]; grind,
      Law.pr_pi_forall_mem _ U fun y b => b = decide (y ∈ S)]
    simp [pr_unif_eq]
  rw [← Law.ex_map _ (fun x : α → Bool => {y ∈ U | x y}), Law.ex_eq_sum_of_subset (s := U.powerset) _ fun S hS => by
    obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hS
    exact mem_powerset.2 (filter_subset _ _), sum_div]
  exact sum_congr rfl fun S hS => by rw [Law.mass_map, each (mem_powerset.1 hS), inv_mul_eq_div]

/-- Finner's inequality for fair coins, as a count. The factor `f i` looks only at `N i`, and each element of `U` lies in `j` of
the sets `N i`. -/
theorem finner_sum (hj : j ≠ 0) (I : Finset ι) (N : ι → Finset α) (U : Finset α) (hU : ∀ y ∈ U, #{i ∈ I | y ∈ N i} = j)
    (f : ι → Finset α → ℝ) (hf : ∀ i S, 0 ≤ f i S) :
    ∑ S ∈ U.powerset, ∏ i ∈ I, f i (N i ∩ S) ^ (j : ℝ)⁻¹ ≤ ∏ i ∈ I, (∑ S ∈ (N i ∩ U).powerset, f i S) ^ (j : ℝ)⁻¹ := by
  have mean := finner (fun _ : α => unif Bool) (Nat.one_le_iff_ne_zero.2 hj) I (fun i => N i ∩ U)
    (fun y => by by_cases hy : y ∈ U <;> simp [hy, hU]) (fun i x => f i {y ∈ N i ∩ U | x y} ^ (j : ℝ)⁻¹)
    (fun i x => rpow_nonneg (hf i _) _) fun i x x' agree =>
      congrArg (f i · ^ (j : ℝ)⁻¹) (filter_congr fun y hy => by rw [agree y hy])
  have edges : ∑ i ∈ I, #(N i ∩ U) = #U * j := by
    simp only [inter_comm _ U, ← filter_mem_eq_inter (s := U), card_filter]
    rw [sum_comm]
    exact sum_const_nat fun y hy => by rw [← card_filter, hU y hy]
  have scale : ∏ i ∈ I, ((2 : ℝ) ^ #(N i ∩ U)) ^ (j : ℝ)⁻¹ = 2 ^ #U := by
    rw [finsetProd_rpow _ _ fun _ _ => by positivity, prod_pow_eq_pow_sum, edges, pow_mul, pow_rpow_inv_natCast (by positivity) hj]
  simp only [rpow_inv_natCast_pow (hf _ _) hj, ex_filter,
    div_rpow (sum_nonneg fun S _ => hf _ S) (pow_nonneg zero_le_two _), prod_div_distrib, scale] at mean
  simp only [← inter_filter] at mean
  rwa [ex_filter U fun S => ∏ i ∈ I, f i (N i ∩ S) ^ (j : ℝ)⁻¹, div_le_div_iff_of_pos_right (by positivity)] at mean

end LongSecrets
