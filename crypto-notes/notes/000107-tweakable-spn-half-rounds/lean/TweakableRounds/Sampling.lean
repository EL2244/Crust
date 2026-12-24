import TweakableRounds.Sampling.Procedure

/-!
# Filling in the S-boxes (Section 6)

The ratio p_re / p_id is at least the probability that the procedure completes every query. Each step that it carries out multiplies
the real probability by at least as much as the ideal one.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting

variable {τ : Setting} {o : Outcome τ} {j : τ.ι} {k : ℕ}

namespace History

/-- The probability W(G) that S-boxes with the known entries join all the queries. -/
def success (h : History o) : ℝ := h.fill.pr fun S => ∀ ℓ, τ.Joins o.T S ℓ

variable {h : History o}

/-- To join all the queries, the S-boxes must join `j`, and then the rest. -/
theorem success_eq (j : τ.ι) : h.success = h.fill.pr (τ.Joins o.T · j) * (h.step j).ex success := by
  have chain : h.success = h.fill.pr (τ.Joins o.T · j) * (h.fill.cond (τ.Joins o.T · j)).pr fun S => ∀ ℓ, τ.Joins o.T S ℓ := by
    rw [Law.pr_mul_pr_cond]
    exact Law.pr_congr _ fun S => ⟨fun all => ⟨all j, all⟩, And.right⟩
  rcases (h.fill.pr_nonneg (τ.Joins o.T · j)).eq_or_lt with zero | pos
  · rw [chain, ← zero, zero_mul, zero_mul]
  refine chain.trans (congrArg _ (ex_fill_fill pos (K' := fun S => (h.after j S).known) (fun S S' same i hi => ?_)
    (fun S S' same ⟨allows, joins⟩ => ⟨?_, ?_⟩) _).symm)
  · exact Allows.used_eq (h := h.after j S) same (mem_Icc.1 hi).2 fun ℓ hℓ => (mem_union.1 hℓ).imp_left Outcome.mem_active.1
  · exact allows.trans (same.anti fun i hi => Allows.known_subset allows (mem_Icc.1 hi).2)
  · rwa [Joins, Allows.output_eq (h := h.after j S) same le_rfl (.inr (mem_insert_self _ _))]

/-- An ideal cipher chooses the ciphertext of `j` uniformly among Nⱼ possibilities. -/
theorem Next.card_mul_ideal_le (next : h.Next j) : #(h.possible j (o.m j)) * τ.ideal (insert j h.done) ≤ τ.ideal h.done := by
  let finish : Perm τ.State := o.T τ.r (τ.t j) * τ.upTo o.T h.S (τ.t j) τ.r * (τ.upTo o.T h.S (τ.t j) (o.m j)).symm
  rw [ideal.eq_1 τ h.done, Law.pr_eq_sum_fiber _ _ fun E : Tweakable τ.Tw τ.State => E (τ.t j) (τ.x j), ← Equiv.sum_comp finish,
    ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun v hv => le_of_eq ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Law.pr_nonneg _ _)
  let exchange : Tweakable τ.Tw τ.State := fun t => if t = τ.t j then Equiv.swap (τ.y j) (finish v) else 1
  have fixes (ℓ) (hℓ : ℓ ∈ h.done) (z) : exchange (τ.t ℓ) z = τ.y ℓ ↔ z = τ.y ℓ := by
    by_cases tweak : τ.t ℓ = τ.t j
    · have finishes : finish (h.state ℓ (o.m j)) = τ.y ℓ := by
        simpa [finish, Joins, state, output, tweak] using next.valid.joins ℓ hℓ
      simp only [exchange, ite_eq_left tweak]
      rw [swap_apply_eq_iff, swap_apply_of_ne_of_ne (fun e => next.not_done (τ.ciphertexts_distinct (Prod.ext tweak e) ▸ hℓ))
        fun e => mem_possible.1 hv ℓ hℓ tweak (finish.injective (finishes.trans e)).symm]
    · simp [exchange, tweak]
  rw [ideal, ← pr_unif_equiv (piCongrRight fun t => Equiv.mulLeft (exchange t))]
  refine Law.pr_congr _ fun E => (forall_mem_insert ..).trans (and_congr ?_ (forall₂_congr fun ℓ hℓ => fixes ℓ hℓ _))
  show exchange (τ.t j) (E (τ.t j) (τ.x j)) = τ.y j ↔ _
  simp [exchange, swap_apply_eq_iff]

/-- The network joins `j` at least as often as an ideal cipher does, but for the factor `survival`. -/
theorem Next.survival_mul_ideal_le (next : h.Next j) :
    h.survival j * τ.ideal (insert j h.done) ≤ h.fill.pr (τ.Joins o.T · j) * τ.ideal h.done := by
  have fresh := next.freshCount_pos le_rfl
  have : h.survival j ≤ h.fill.pr (τ.Joins o.T · j) * #(h.possible j (o.m j)) := by
    rw [next.pr_joins, div_mul_eq_mul_div, le_div_iff₀ fresh,
      ← div_le_iff₀ (fresh.trans_le freshCount_le_card_possible), mul_div_assoc]
    exact next.survival_mul_fair_le
  refine (mul_le_mul_of_nonneg_right this (Law.pr_nonneg _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left next.card_mul_ideal_le (Law.pr_nonneg _ _)

end History

namespace Outcome

theorem mean_success_le (hk : k ≤ τ.q) : (o.mean k fun h => τ.ideal h.done * h.success) ≤ o.start.success := by
  induction k with
  | zero => exact mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _)
  | succ k ih =>
    rw [mean_succ]
    refine le_trans (mean_mono (by omega) fun h valid done => ?_) (ih (by omega))
    split_ifs with bad
    · rfl
    calc _ = h.survival (o.order k) * τ.ideal (insert (o.order k) h.done) * (h.step (o.order k)).ex History.success := by
          rw [mul_assoc, ← Law.ex_const_mul _ (τ.ideal _)]
          rfl
      _ ≤ h.fill.pr (τ.Joins o.T · (o.order k)) * τ.ideal h.done * (h.step (o.order k)).ex History.success :=
          mul_le_mul_of_nonneg_right (next_order valid hk (done bad)).survival_mul_ideal_le
            (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
      _ = _ := by rw [h.success_eq (o.order k)]; ring

theorem le_mean_one (hk : k ≤ τ.q) : 1 - ∑ k' ∈ range k, o.meanError k' ≤ o.mean k fun _ => 1 := by
  induction k with
  | zero => simp [mean_zero]
  | succ k ih =>
    rw [sum_range_succ, ← sub_sub]
    refine (sub_le_sub_right (ih (by omega)) _).trans ?_
    rw [meanError, ← mean_sub, mean_succ]
    exact mean_mono (by omega) fun h _ _ => by split_ifs <;> simp [History.survival]

/-- **Proposition 6.6,** for one outcome of the forward phase. -/
theorem le_success (o : Outcome τ) : (1 - ∑ k ∈ range τ.q, o.meanError k - o.badChance) * τ.ideal univ ≤ o.start.success := by
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (le_mean_one le_rfl) _) (Law.pr_nonneg _ _))
    (le_trans ?_ (mean_success_le le_rfl))
  rw [badChance, ← mean_sub, mul_comm, ← mean_const_mul]
  refine mean_mono le_rfl fun h valid done => ?_
  split_ifs with bad
  · rw [sub_self, mul_zero]
    exact mul_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)
  · have all : h.done = univ := (done bad).trans (eq_univ_of_card _ (card_first le_rfl))
    rw [all, sub_zero, History.success, Law.pr_eq_one_iff (μ := h.fill) |>.2 fun S hS ℓ =>
      valid.joins_of_allows (History.allows_of_mem_fill hS) (all ▸ mem_univ ℓ)]

end Outcome

/-- Equation (6.5): the entries that the forward phase has not used are still uniform. -/
theorem Setting.ex_fill_forward (T : τ.Layers) (φ : τ.SBoxes → ℝ) :
    (τ.sboxes.ex fun S => (τ.fill (fun i => τ.used T S (τ.active T S i) i) S).ex φ) = τ.sboxes.ex φ := by
  rw [← τ.sboxes.cond_true]
  refine ex_fill_fill (by simp) (fun S S' same i hi => ?_) (fun S S' same contains =>
    ⟨contains.1.trans (same.anti fun _ _ => asked_subset_used), trivial⟩) φ
  rw [same.active_eq (mem_Icc.1 hi).2]
  exact congrArg (τ.asked i ∪ ·) (biUnion_congr rfl fun ℓ hℓ => by
    rw [same.output_eq (fun i => active_anti i.le_succ) (mem_Icc.1 hi).2 hℓ])

end TweakableRounds
