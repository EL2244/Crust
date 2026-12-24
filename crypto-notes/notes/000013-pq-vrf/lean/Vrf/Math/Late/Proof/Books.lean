import Vrf.Math.Late.Proof.Until
/-! # Good tables, and books that spoil -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
variable {G Z St P K : Type} {RG : G → Type} {V : Z → Type}

theorem abs_le_of {x y e : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (he : e ≠ ⊤) (l : x ≤ y + e) (r : y ≤ x + e) :
    |x.toReal - y.toReal| ≤ e.toReal :=
  abs_sub_le_iff.2 ⟨by linarith [toReal_le_add hy he l], by linarith [toReal_le_add hx he r]⟩

theorem Proof.congr : Congr := by
  intro G Z St P K RG V side once τ serve serve' p good same
  have one (s s' : Table V → St → PMF (Out V P K)) (e : ∀ g, good g → s g = s' g) :
      mean (play side once τ s p) (fun r => ind r.1) ≤
        mean (play side once τ s' p) (fun r => ind r.1) + mean τ fun g => ind (¬ good g) := by
    simp only [play, mean_bind]
    exact mean_le_add_bad _ (fun _ => mean_ind_le_one _ _) fun g _ hg => by rw [e g (not_not.1 hg)]
  exact abs_le_of (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)
    (one _ _ fun g hg => funext fun s => same g s hg) (one _ _ fun g hg => funext fun s => (same g s hg).symm)

theorem bad_cons {y : St × Out V P K} {l : Book V St P K} :
    Bad (y :: l) ↔ Bad l ∨ y.2.flag ∨ ∃ k ∈ y.2.key, ∃ y' ∈ l, k ∈ y'.2.key := by
  unfold Bad
  rw [List.exists_mem_cons_iff]
  generalize (∃ y ∈ l, y.2.flag) = F
  cases e : y.2.key with
  | none => simp only [List.filterMap_cons, e, Option.not_mem_none, false_and, exists_false, or_false]; tauto
  | some k =>
    simp only [List.filterMap_cons, e, List.nodup_cons, List.mem_filterMap, Option.mem_def, Option.some.injEq, exists_eq_left']
    generalize (∃ y ∈ l, y.2.key = some k) = F'
    tauto

theorem Proof.spoils : Spoils := by
  intro G Z St P K α RG V side once τ serve p n η δ hη hδ calls flag clash
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [play, mean_bind]
  refine mean_le _ fun g _ => ?_
  let Ψ (l : Book V St P K) : ℝ≥0∞ := ind (Bad l) + ∑ i ∈ Finset.Ico l.length n, (ENNReal.ofReal η + (i : ℝ≥0∞) * ENNReal.ofReal δ)
  have := mean_lawWith_le_calls (h := desk side once g (serve g)) (Ψ := Ψ) (δ := 0)
    (Inv := fun m l => l.length + m ≤ n ∧ ∀ y ∈ l, y.2 ∈ (serve g y.1).support) (fun x l m hm i r hr => ?_)
    (fun x l m hm i => ?_) calls calls (s := []) (by simp)
  · refine (mean_mono _ fun r _ => le_self_add).trans (this.trans ?_)
    have e : ∑ i ∈ Finset.range n, (η + i * δ) ≤ n * η + n ^ 2 / 2 * δ := by
      clear this calls Ψ
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; push_cast; nlinarith
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal e)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    simp only [Ψ, ind_neg (show ¬ Bad ([] : Book V St P K) by simp [Bad]), List.length_nil, zero_add, mul_zero, add_zero,
      Finset.range_eq_Ico]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.ofReal_add hη (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  · cases x with
    | other x => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact i
    | hash z => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact i
    | prove s u =>
      simp only [desk] at hr
      split at hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨le_trans (by simp) i.1, i.2⟩
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        refine ⟨?_, List.forall_mem_cons.2 ⟨hy, i.2⟩⟩
        have := i.1
        simp at hm ⊢; omega
  · cases x with
    | other x => simp [desk]
    | hash z => simp [desk]
    | prove s u =>
      simp only [desk, mul_zero, add_zero]
      split
      · simp
      · rename_i e
        have lt : l.length < n := by have := i.1; simp at hm; omega
        have new : once → ∀ y ∈ l, y.1 ≠ s := fun o y hy h => by simpa [o, h] using List.find?_eq_none.1 e y hy
        simp only [mean_map, Ψ, mean_add_const, List.length_cons]
        rw [Finset.sum_eq_sum_Ico_succ_bot lt, ← add_assoc]
        refine add_le_add ((mean_mono _ fun r _ => (ind_mono bad_cons.1).trans ((ind_or_le ..).trans
          (add_le_add le_rfl (ind_or_le ..)))).trans ?_) le_rfl
        rw [mean_add, mean_add, mean_const]
        exact add_le_add le_rfl (add_le_add (flag g s) (clash g s l new i.2))
end Vrf.Late
