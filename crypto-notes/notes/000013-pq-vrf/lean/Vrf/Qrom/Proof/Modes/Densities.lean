import Vrf.Qrom.Proof.Modes.Finders
/-! # Densities, and seeds that users share -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal
variable {K Ky Hv Us Sd Z : Type} {M : K → Type}
theorem work_mono {q d c c' : ℝ} (h : c ≤ c') : work q d c ≤ work q d c' := by unfold work; gcongr
theorem work_depth {q d d' c : ℝ} (hq : 0 ≤ q) (h : d ≤ d') : work q d c ≤ work q d' c := by unfold work; gcongr
theorem plain_of_reads {Q β : Type} {R : Q → Type} {o : Q → Bool} {f : Prog Q R β} {j} (u : Reads o o f j) : Law.Plain o f j := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact u
  | ask x k ih =>
    obtain ⟨a, b, c⟩ := u
    simp only [a, Bool.toNat_true] at b c
    exact ⟨a, b, fun r => ih r (c r)⟩
theorem mass_le_one {β : Type} (p : PMF β) (S : Set β) : Core.mass p S ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one ((mean_ind p (· ∈ S)).ge.trans ((mean_ind_le_one _ _).trans (by simp)))
theorem gap_le_one {β γ : Type} (p : PMF β) (p' : PMF γ) (S S') : |Core.mass p S - Core.mass p' S'| ≤ 1 :=
  abs_sub_le_iff.2 ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (mass_le_one _ _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (mass_le_one _ _)⟩

section
variable [Fintype Us] [Fintype Sd] [Nonempty Sd] (pt : Sd ↪ Z)
theorem meet {u u' : Us} (ne : u ≠ u') (φ : (Us → Sd) → ℝ≥0∞) (h : ∀ w k, φ (update w u k) = φ w) :
    Common.mean (unif (Us → Sd)) (fun w => ind (w u = w u') * φ w) = (Fintype.card Sd : ℝ≥0∞)⁻¹ * Common.mean (unif _) φ := by
  rw [unif_update u]
  simp only [h, update_self, update_of_ne ne.symm, mean_mul_const, mean_ind_eq, unif_apply, Common.mean_mul]
theorem avg_le {β : Type} [Fintype β] [Nonempty β] {f : β → ℝ} (h0 : ∀ w, 0 ≤ f w) {c : ℝ} (hc : 0 ≤ c)
    (h : Common.mean (unif β) (fun w => .ofReal (f w)) ≤ .ofReal c) : (∑ w, f w) / Fintype.card β ≤ c := by
  rwa [mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun w _ => h0 w, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_le_ofReal_iff hc] at h
theorem pairs_le : Common.mean (unif (Us → Sd)) (fun w => (pairs (pt ∘ w)).card) ≤ Fintype.card Us ^ 2 / Fintype.card Sd := by
  have e (w : Us → Sd) : ((pairs (pt ∘ w)).card : ℝ≥0∞) = ∑ p : Us × Us, ind (p.1 ≠ p.2 ∧ w p.1 = w p.2) := by
    rw [pairs, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ => by simp [ind]
  simp only [e, Common.mean_sum]
  refine (Finset.sum_le_card_nsmul _ _ (Fintype.card Sd : ℝ≥0∞)⁻¹ fun p _ => ?_).trans (by simp [sq, div_eq_mul_inv])
  by_cases c : p.1 = p.2
  · simp [c]
  · simpa [c] using (meet (Sd := Sd) c (fun _ => 1) fun _ _ => rfl).le
theorem triple_le : Common.mean (unif (Us → Sd)) (fun w => ind (Triple (pt ∘ w))) ≤ Fintype.card Us ^ 3 / Fintype.card Sd ^ 2 := by
  refine le_trans (mean_ind_mono _ (E' := fun w => ∃ u ∈ (Finset.univ : Finset (Fin 3 → Us)),
    Injective u ∧ w (u 1) = w (u 0) ∧ w (u 2) = w (u 0)) fun w _ ⟨u, inj, h⟩ =>
      ⟨u, Finset.mem_univ _, inj, pt.injective (h 1), pt.injective (h 2)⟩) ((mean_ind_exists_le _ _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card Sd : ℝ≥0∞) ^ 2)⁻¹ fun u _ => ?_).trans (by simp [div_eq_mul_inv])
  by_cases c : Injective u
  · have n (i j : Fin 3) (h : i ≠ j) : u i ≠ u j := fun e => h (c e)
    have a := meet (Sd := Sd) (n 1 0 (by decide)) (fun w => ind (w (u 2) = w (u 0))) fun w k => by
      rw [update_of_ne (n 2 1 (by decide)), update_of_ne (n 0 1 (by decide))]
    have b := meet (Sd := Sd) (n 2 0 (by decide)) (fun _ => 1) fun _ _ => rfl
    simp only [mul_one, Common.mean_const] at b
    simp only [c, true_and, ind_and, a, b]
    rw [ENNReal.inv_pow, sq]
  · simp [c]
end

theorem densities (hR : Keyed.InGames) (hS : Select) : Densities := by
  intro K Ky Hv M _ _ _ _ _ _ _ F Q μ γ δ hμ h0 hγ hδ
  have d0 := close_nonneg F hδ
  have fixed : F.Each Q (2 * μ / Fintype.card Ky) fun q d h b r gap _ _ =>
      gap ≤ F.value Q μ (Fintype.card Ky) γ δ r (work q (max d b) (h + Q + (μ + 1 : ℕ))) := by
    intro Us T Z G α U RG _ _ home test ρ p A q d h b V h3 ht hA e hb
    obtain ⟨a, a'⟩ := finders hR K Ky Hv M F Q μ γ δ hμ h0 hγ hδ Us T Z G α U RG home test ρ p A q d h b V h3 ht hA e hb
    have up (t : ℕ) (ht : t ≤ μ + 1) : work q d (h + Q + t) ≤ work q (max d b) (h + Q + (μ + 1 : ℕ)) :=
      (work_depth (by positivity) (le_max_left _ _)).trans (work_mono (by gcongr))
    have sel (t : ℕ) (ht : t ≤ μ + 1) (X : Set (Fin t → Hv)) :
        found ρ Injective X ((finder F test Q home Injective X A).shadow ()) ≤
        work q (max d b) (h + Q + (μ + 1 : ℕ)) ^ t * Core.mass (unif _) X :=
      (hS Z G Hv RG ρ t X _ q d _ (counts K Ky Hv Us T Z G α M U RG F test Q home t _ X A q d h hA)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (work_nonneg ..) (by simpa using up t ht) t) ENNReal.toReal_nonneg)
    have w : √(8 * μ * work q (max d b) h / Fintype.card Ky) ≤
        √(8 * μ * work q (max d b) (h + Q + (μ + 1 : ℕ)) / Fintype.card Ky) := by
      gcongr; exact work_mono (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    have s1 := sel _ le_rfl (F.Crowd (μ + 1))
    have s2 := sel 2 (by omega) F.Twin
    have s3 := a'.trans (mul_le_mul_of_nonneg_right (up 2 (by omega)) (by positivity))
    dsimp only [Mode.value] at a ⊢
    linarith
  refine ⟨fixed, fun S hS0 Us Sd T Z G α U RG _ _ _ _ pt test ρ p q d h b V hU hSd ht hp => ?_⟩
  set W := work q (max d b) (h + Q + (μ + 1 : ℕ))
  have W0 : 0 ≤ W := work_nonneg ..
  have v0 : 0 ≤ F.value Q μ (Fintype.card Ky) γ δ 0 W := by
    have (X : Set (Fin (μ + 1) → Hv)) : 0 ≤ Core.mass (unif _) X := ENNReal.toReal_nonneg
    have := this (F.Crowd _)
    have : 0 ≤ Core.mass (unif _) F.Twin := ENNReal.toReal_nonneg
    unfold Mode.value; positivity
  have sp : (0 : ℝ) < S := by exact_mod_cast hS0
  dsimp only
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans (avg_le (fun _ => abs_nonneg _) ?_ ?_)
  · have : F.value Q μ (Fintype.card Ky) γ δ (Q ^ 2 / S) W = F.value Q μ (Fintype.card Ky) γ δ 0 W + W * δ * (Q ^ 2 / S) := by
      unfold Mode.value; ring
    rw [this]; positivity
  refine le_trans (Common.mean_mono _ (g' := fun w => .ofReal (F.value Q μ (Fintype.card Ky) γ δ 0 W) +
    .ofReal (W * δ) * (pairs (pt ∘ w)).card + ind (Triple (pt ∘ w))) fun w _ => ?_) ?_
  · by_cases c : Triple (pt ∘ w)
    · exact le_add_left ((ENNReal.ofReal_le_one.2 (gap_le_one ..)).trans (ind_pos c).ge)
    · obtain ⟨⟨A, m, e⟩, hb⟩ := hp w
      have := fixed Us T Z G α U RG (pt ∘ w) test ρ (p w) A q d h b V c ht
        ⟨m.1, fun i => (m.2 i).mono (fun _ => plain_of_reads) le_rfl le_rfl le_rfl⟩ e hb
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add v0 (by positivity)]
      exact le_add_right (ENNReal.ofReal_le_ofReal (this.trans (le_of_eq (by unfold Mode.value; ring))))
  · have e1 : F.value Q μ (Fintype.card Ky) γ δ (Q ^ 2 / S) W = F.value Q μ (Fintype.card Ky) γ δ 0 W + W * δ * (Q ^ 2 / S) := by
      unfold Mode.value; ring
    rw [Common.mean_add, Common.mean_add, Common.mean_const, Common.mean_mul, e1, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add v0 (by positivity), ENNReal.ofReal_mul (p := W * δ) (by positivity), ENNReal.ofReal_div_of_pos sp,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    gcongr
    · exact (pairs_le pt).trans (by gcongr)
    · exact (triple_le pt).trans (by gcongr)

end Vrf.Qrom.Modes
