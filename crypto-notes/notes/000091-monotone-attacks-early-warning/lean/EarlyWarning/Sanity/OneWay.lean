import EarlyWarning.Statements.Sanity
import EarlyWarning.Security.Simulators

/-! # Steps count, and not only the length of a program -/

set_option exponentiation.threshold 512

noncomputable section
namespace EarlyWarning

open Classical in
/-- A union bound over a short list, when being listed is independent of being good. -/
theorem ex_pr_good_le {Ω R X : Type} [Finite X] (μ : Law Ω) (W : Ω → Law R) (out : R → X) (asked : R → Finset X)
    (good : Ω → X → Prop) {ε T : ℝ} (nonneg : 0 ≤ ε) (few : ∀ O, ∀ r ∈ (W O).support, (asked r).card ≤ T)
    (fresh : ∀ p, (μ.ex fun O => if good O p then (W O).pr fun r => out r = p ∨ p ∈ asked r else 0) =
      ε * μ.ex fun O => (W O).pr fun r => out r = p ∨ p ∈ asked r) :
    (μ.ex fun O => (W O).pr fun r => good O (out r)) ≤ ε * (T + 1) := by
  letI := Fintype.ofFinite X
  calc _ ≤ μ.ex fun O => ∑ p, if good O p then (W O).pr fun r => out r = p ∨ p ∈ asked r else 0 := by
        refine Law.ex_mono _ fun O => ?_
        have : (∑ p, if good O p then (W O).pr fun r => out r = p ∨ p ∈ asked r else 0) =
            ∑ p, (W O).pr fun r => good O p ∧ (out r = p ∨ p ∈ asked r) :=
          Finset.sum_congr rfl fun p _ => by by_cases h : good O p <;> simp [h]
        rw [this, ← Law.ex_card_filter, Law.pr_eq]
        refine Law.ex_mono _ fun r => ?_
        split_ifs with h
        · exact Nat.one_le_cast.2 (Finset.card_pos.2 ⟨out r, by simp [h]⟩)
        · exact Nat.cast_nonneg _
    _ = ε * μ.ex fun O => ∑ p, (W O).pr fun r => out r = p ∨ p ∈ asked r := by
        rw [Law.ex_sum, Law.ex_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => fresh p
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun O => ?_) nonneg
        rw [← Law.ex_card_filter]
        refine Law.ex_le_const_support _ fun r hr => le_trans ?_ (add_le_add (few O r hr) le_rfl)
        rw [← Nat.cast_succ]
        refine Nat.cast_le.2 ((Finset.card_le_card (t := insert (out r) (asked r)) fun p hp => ?_).trans (Finset.card_insert_le _ _))
        exact Finset.mem_insert.2 ((Finset.mem_filter.1 hp).2.imp_left Eq.symm)

theorem hash_is_one_way : HashIsOneWay := by
  intro ops A T time key
  obtain ⟨W, watched, output⟩ := time.exists_watched
  have keys : (Nat.card Key : ℝ) = 2 ^ 256 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
    norm_num
  simp only [output, Law.pr_map]
  rw [← keys, div_eq_inv_mul, ← one_div]
  refine ex_pr_good_le _ (W · key) Prod.fst Prod.snd (fun O p => (Hashes.F O p).2 = key) (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (fun O => watched.few O key) fun p => ?_
  have same (O : Hashes) (hash) :
      ((W (O.withHash p hash) key).pr fun r => r.1 = p ∨ p ∈ r.2) = (W O key).pr fun r => r.1 = p ∨ p ∈ r.2 := by
    have := watched.until_asked (O.withHash p hash) O p rfl (fun _ ne => O.withHash_of_ne ne hash) key fun b => ¬b = p
    simp only [← not_or, Law.pr_not] at this
    exact sub_right_injective this
  conv_lhs => rw [unif_hashes_eq_withHash (fun _ => p) fun _ _ _ => rfl]
  rw [Law.ex_bind, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun O => ?_
  simp only [ex_law, same, Hashes.withHash_self, Law.ex_ite, mul_zero, add_zero]
  rw [← mass_unif' key, Law.mass_def, ← pr_unif_snd (Ξ := Tag) (· = key)]

end EarlyWarning
