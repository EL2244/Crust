import Shared.Probability.Concentration.Hoeffding
import RandomShortening.Kernel.Experts
import RandomShortening.Kernel.GoodRuns
import RandomShortening.Runs

/-!
# The kernel remembers its rows (Sections 2.2 and 8)

"There are many ways to shorten": if a row has `h` bits, then a long run in dimension `K` has nearly `2 ^ (h K)` possible
kernels. We prove the contrapositive, which is Lemma 8.3. Almost every kernel has an expert, who guesses
the rows of the run at almost no cost. If there are few kernels then there are few experts, and an observer who follows
their advice predicts the next row.
-/

noncomputable section

namespace RandomShortening

open Finset Kernel Module Submodule

variable {F : Type} [Field F] [Finite F] (p : Params F) {K ω e : ℕ} {f h : ℝ}

namespace Kernel

variable {p} {ν : Law (Fin K → F)} {Ω : Finset (Fin K → F)} {P : Predictor F (Fin K → F)} {b : ℕ}

omit [Finite F] in
/-- Over a long run, the surprise averages out. -/
theorem pr_surprising_run_le (known : Predicts p e f ν P) (long : p.g * p.D ^ 2 ≤ b) :
    (ν.iid (Fin b)).pr (fun u => b * (f + 1) < ∑ i, P.surprise p.D (u i)) ≤ p.β := by
  have sizes := p.sizes
  have b_pos : (0 : ℝ) < b := Nat.cast_pos.2 ((Nat.mul_pos (by omega) (Nat.pow_pos p.D_pos)).trans_le long)
  have hoeffding := Law.hoeffding_mean_upper (μ := ν) (ι := Fin b) (X := P.surprise p.D)
    (fun x => ⟨P.surprise_nonneg p.D x, P.surprise_le p.D x⟩) zero_le_one
  rw [Fintype.card_fin] at hoeffding
  refine (Law.pr_mono _ fun u many => (le_div_iff₀ b_pos).2 ?_).trans (hoeffding.trans ?_)
  · linarith [mul_le_mul_of_nonneg_left known.value b_pos.le]
  · rw [Params.β, half_pow, Real.rpow_def_of_pos two_pos, Real.exp_le_exp, mul_neg, neg_le_neg_iff, sub_zero,
      le_div_iff₀ (pow_pos p.D_pos_real 2), mul_assoc]
    have long : (p.g : ℝ) * p.D ^ 2 ≤ b := by exact_mod_cast long
    linarith [mul_le_mul (Real.log_le_sub_one_of_pos two_pos) long (by positivity) (by norm_num)]

omit [Finite F] in
/-- An expert on `Φ` explains every typical run inside `Φ`. -/
theorem IsExpert.explains {Φ Θ : Submodule F (Fin K → F)} {Q : Law (Fin K → F)} (expert : IsExpert p Ω P Φ Θ Q)
    {u : Fin b → Fin K → F} (inside : ∀ i, u i ∈ Φ) (typical : ∑ i, P.surprise p.D (u i) ≤ b * f) :
    Explains Ω Θ (22 / p.ℓ ^ 6 * (f + 3 * p.g)) Q u := by
  have fraction : (0 : ℝ) ≤ 22 / p.ℓ ^ 6 := by positivity
  calc _ ≤ (2 : ℝ) ^ ∑ i, -(22 / p.ℓ ^ 6 * (P.surprise p.D (u i) + 3 * p.g)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [sum_neg_distrib, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left typical fraction]
    _ ≤ ∏ i, likelihood Ω Θ Q (u i) := by
        rw [Real.rpow_sum_of_pos two_pos]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
        unfold likelihood
        split_ifs with listed
        · exact expert _ listed (inside i)
        · exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two <| neg_nonpos.2 <|
            mul_nonneg fraction (add_nonneg (P.surprise_nonneg ..) (by positivity))

variable (p Ω P) in
/-- An expert on `Φ` who works modulo `Θ`, chosen once and for all if there is one. -/
def expert (Φ Θ : Submodule F (Fin K → F)) : Law (Fin K → F) := @Classical.epsilon _ ⟨P.guess⟩ (IsExpert p Ω P Φ Θ)

/-- Almost always, every subspace that is hardly larger than the kernel of the run has an expert who explains the run. -/
theorem pr_unexplained_le (bias : SmallBias F p.β ν) (short : #Ω ≤ 2 ^ p.D) (known : Predicts p e f ν P)
    (hK : K ≤ 2 ^ p.κ) (run : b + ω = K) (he : 1 ≤ e) (hω : e * p.D ^ 4 ≤ ω) (long : ω * p.D ^ 2 ≤ b) :
    (ν.iid (Fin b)).pr (fun u => ¬∀ Φ, rowSpan F u ≤ Φ → ω ≤ codim Φ + e → ∃ B ∈ smallSubsets Ω (e * p.D ^ 2),
      Explains Ω (span F (B : Set (Fin K → F))) (22 / p.ℓ ^ 6 * (f + 1 + 3 * p.g)) (expert p Ω P Φ (span F B)) u) ≤
        (2 * b + 7) * p.β := by
  have sizes := p.sizes
  have e_powers := powers p he
  have ω_powers := powers p (e := ω) (by omega)
  have dim : finrank F (Fin K → F) = K := by simp
  have dependent := (bias.flat p.β_pos.le).pr_dependent_le (ι := Fin b) p.β_pos.le ⊥ (room := p.g)
    (by rw [codim, dim, finrank_bot, Fintype.card_fin]; omega)
  have no_expert := pr_no_expert_le (ι := Fin b) bias dim hK (by rwa [Fintype.card_fin]) (by omega) he hω short known.excess
  have surprising := pr_surprising_run_le known ((Nat.mul_le_mul_right _ (by omega)).trans long)
  have any := (Law.pr_or_le ..).trans (add_le_add dependent ((Law.pr_or_le ..).trans (add_le_add no_expert surprising)))
  refine le_trans (Law.pr_mono _ fun u => not_imp_comm.1 fun fine Φ inside tight => ?_)
    (any.trans_eq (by rw [Fintype.card_fin, ← Params.β]; ring))
  rw [not_or, not_or, not_not, not_not, not_lt, bot_sup_eq, finrank_bot, Fintype.card_fin] at fine
  obtain ⟨independent, experts, typical⟩ := fine
  obtain ⟨B, hB, exists_expert⟩ := experts Φ inside (by have := finrank_add_codim Φ; omega)
  exact ⟨B, hB, IsExpert.explains (Classical.epsilon_spec exists_expert) (fun i => inside (subset_span ⟨i, rfl⟩)) typical⟩

variable (p Ω P) in
open Classical in
/-- The experts, one for each of the given kernels, who work modulo the list entries `B`. -/
def experts (kernels : Finset (Submodule F (Fin K → F))) (B : Finset (Fin K → F)) : Finset (Law (Fin K → F)) :=
  kernels.image fun Φ => expert p Ω P Φ (span F B)

/-- If a run often falls into one of the kernels, then by the pigeonhole principle there are a few list entries modulo
which the experts explain it with a probability that is not too small. -/
theorem exists_often_explained (bias : SmallBias F p.β ν) (short : #Ω ≤ 2 ^ p.D) (known : Predicts p e f ν P)
    (hK : K ≤ 2 ^ p.κ) (he : 1 ≤ e) (hω : e * p.D ^ 4 ≤ ω) (long : ω * p.D ^ 2 + ω ≤ K)
    {kernels : Finset (Submodule F (Fin K → F))} (tight : ∀ Φ ∈ kernels, ω ≤ codim Φ + e)
    (often : p.chance ^ 3 ≤ runPr ν ω fun ψ => ∃ Φ ∈ kernels, LinearMap.ker ψ ≤ Φ) :
    ∃ B ∈ smallSubsets Ω (e * p.D ^ 2), 2⁻¹ ^ ω ≤ (ν.iid (Fin (K - ω))).pr fun u => ∃ Q ∈ experts p Ω P kernels B,
      Explains Ω (span F (B : Set (Fin K → F))) (22 / p.ℓ ^ 6 * (f + 1 + 3 * p.g)) Q u := by
  classical
  by_contra never
  simp only [not_exists, not_and, not_le] at never
  have explained := (Law.pr_exists_mem_le_card_mul _ _ fun B hB => (never B hB).le).trans
    (card_smallSubsets_mul_le short ((entries_cheap p he).trans hω))
  have unexplained := pr_unexplained_le (b := K - ω) bias short known hK (by omega) he hω (by omega)
  have either := (Law.pr_or_le ..).trans (add_le_add unexplained explained)
  obtain ⟨u, -, ⟨ψ, -, kills, Φ, hΦ, inside⟩, neither⟩ :=
    Law.exists_of_pr_lt _ ((either.trans_lt (negligible_lt_chance p (by omega))).trans_le often)
  rw [not_or, not_not] at neither
  obtain ⟨B, hB, explains⟩ := neither.1 Φ (span_le.2 (Set.range_subset_iff.2 fun i => inside (kills i))) (tight Φ hΦ)
  exact neither.2 ⟨B, hB, _, mem_image_of_mem _ hΦ, explains⟩

end Kernel

/-- **The kernel remembers its rows.** Suppose that the kernel of a run falls, with noticeable probability, into one of
only `2 ^ (h K)` subspaces that are hardly larger than it. Then the rows can be predicted to within about `h` bits. The
loss is a tiny fraction of the value `f` of a predictor that was known before. -/
theorem kernel_remembers (hK : K ≤ 2 ^ p.κ) (he : 1 ≤ e) (hω : e * p.D ^ 4 ≤ ω) (long : ω * p.D ^ 4 ≤ K)
    (h_nonneg : 0 ≤ h) (h_le : h ≤ 2 * p.D) (Ω : Finset (Fin K → F)) (P : Predictor F (Fin K → F))
    (kernels : Finset (Submodule F (Fin K → F))) (few : #kernels ≤ (2 : ℝ) ^ (h * K))
    (tight : ∀ Φ ∈ kernels, ω ≤ codim Φ + e) :
    CanName (3 * p.D * K)
      {ν | SmallBias F p.β ν ∧ HasList p ν Ω ∧ Predicts p e f ν P ∧
        p.chance ^ 3 ≤ runPr ν ω fun ψ => ∃ Φ ∈ kernels, LinearMap.ker ψ ≤ Φ}
      (Predicts p ω (h + 100 * (f + p.g) / p.ℓ ^ 6)) := by
  classical
  have e_powers := powers p he
  have ω_powers := powers p (e := ω) (by omega)
  have K_powers := powers p (e := K) (by omega)
  refine .of_nonempty fun ν₀ ⟨_, ⟨short, _⟩, known₀, _⟩ => ?_
  have f_nonneg : 0 ≤ f := (ν₀.ex_nonneg _ (P.surprise_nonneg _)).trans known₀.value
  let Helps (ν : Law (Fin K → F)) (B : Finset (Fin K → F)) : Prop :=
    #B ≤ e * p.D ^ 2 ∧ 2⁻¹ ^ ω ≤ (ν.iid (Fin (K - ω))).pr fun u => ∃ Q ∈ experts p Ω P kernels B,
      Explains Ω (span F (B : Set (Fin K → F))) (22 / p.ℓ ^ 6 * (f + 1 + 3 * p.g)) Q u
  refine (CanName.bind (σ := ω) (σ' := ((p.D + 2) * (K - ω) : ℕ)) (R := Helps) ?entries fun B => ?guess).mono ?bits
  case entries =>
    -- First name the few list entries modulo which the experts work.
    refine ⟨smallSubsets Ω (e * p.D ^ 2), ?_, fun ν ⟨bias, _, known, often⟩ => ?_⟩
    · rw [Real.rpow_natCast]
      exact (card_smallSubsets_le short).trans (pow_le_pow_right₀ one_le_two (by have := entries_cheap p he; omega))
    · obtain ⟨B, hB, explained⟩ := exists_often_explained bias short known hK he hω (by omega) tight often
      exact ⟨B, hB, (mem_smallSubsets.1 hB).2, explained⟩
  case guess =>
    -- Then follow their advice.
    have few_experts : #(experts p Ω P kernels B) ≤ (2 : ℝ) ^ ((h + 1) * (K - ω : ℕ)) := by
      refine (Nat.cast_le.2 card_image_le).trans (few.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
      have : (2 : ℝ) * (ω * p.D) + ω ≤ K := by exact_mod_cast (by omega : 2 * (ω * p.D) + ω ≤ K)
      rw [Nat.cast_sub (by omega)]
      linarith [mul_le_mul_of_nonneg_right h_le (Nat.cast_nonneg ω)]
    have few_blanks : (p.D : ℝ) / K * p.D ≤ 1 := by
      have : p.D ^ 2 ≤ K := (Nat.le_mul_of_pos_left _ he).trans (by omega)
      rw [div_mul_eq_mul_div, ← sq, div_le_one (Nat.cast_pos.2 (by omega))]
      exact_mod_cast this
    have advice := predict_of_experts (Θ := span F (B : Set (Fin K → F))) (τ := ω)
      (L := 22 / p.ℓ ^ 6 * (f + 1 + 3 * p.g)) p.D_pos (by omega : 0 < K - ω) (by omega) short _ few_experts
    refine (advice.subset ?_).map (Predictor.mk (span F B)) ?_
    · exact fun ν ⟨⟨_, list, _⟩, _, often⟩ =>
        ⟨(mul_le_mul_of_nonneg_right list.misses p.D_pos_real.le).trans few_blanks, often⟩
    · exact fun ν ⟨_, small, _⟩ Q value =>
        ⟨(finrank_span_finset_le_card B).trans (by omega), value.trans (loss_le p f_nonneg)⟩
  case bits =>
    have : ω + (p.D + 2) * (K - ω) ≤ 3 * p.D * K := by
      have := Nat.mul_le_mul_left (p.D + 2) (Nat.sub_le K ω)
      linarith [K_powers.2.1, (by omega : ω ≤ K)]
    exact_mod_cast this

end RandomShortening
