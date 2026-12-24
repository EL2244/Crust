import Vrf.Select.Proof.Chernoff
/-! # The expansion lemma -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Finset
open scoped ENNReal

theorem crowded_le {C D Y A : Type} [Fintype C] [Fintype D] [Fintype A] [Nonempty A] (L : C → D → Set Y) (str : D → A → Y)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (h : ∀ c s, mean (unif A) (fun a => ind (str s a ∈ L c s)) ≤ .ofReal r) :
    Core.mass (unif (D → A)) {t | Crowded L ((1 + δ) * r) fun s => str s (t s)} ≤ Fintype.card C * tail δ r (Fintype.card D) :=
  union_le _ _ (tail_pos ..).le fun c => by
    convert chernoff (unif (D → A)) (fun s t => str s (t s) ∈ L c s) hr hδ (pi_all (fun s a => str s a ∈ L c s) (h c))
theorem expandHash : ExpandHash := fun _ _ _ _ _ _ _ L _ _ hδ hε h =>
  crowded_le L (fun _ y => y) hε hδ fun c s => le_of_mass (h c s)
theorem expandCipher : ExpandCipher := fun _ _ _ _ _ _ _ _ _ ctr L _ _ _ hδ hε hκ hx h k =>
  crowded_le L (fun _ (P : Equiv.Perm _) i => P (ctr i)) (mul_nonneg hκ hε) hδ fun c s => perm_ratio hx _ hκ (h c s) k
theorem Crowded.mono {C D Y : Type} [Fintype D] {L : C → D → Set Y} {r r' : ℝ} (l : r' ≤ r) {str} (u : Crowded L r str) :
    Crowded L r' str := u.imp fun _ v => (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)).trans_lt v
theorem mass_mono {Ω : Type} (p : PMF Ω) {T T' : Set Ω} (h : T ⊆ T') : Core.mass p T ≤ Core.mass p T' := by
  rw [mass_eq, mass_eq]; exact ENNReal.toReal_mono (mean_ind_ne_top p _) (mean_ind_mono p fun w _ u => h u)
theorem tail_le {δ r n b : ℝ} (hδ : 0 ≤ δ) (h : b * (2 + δ) ≤ δ ^ 2 * r * n) : tail δ r n ≤ Real.exp (-b) :=
  Real.exp_le_exp.2 (neg_le_neg ((le_div_iff₀ (by linarith)).2 h))
theorem contexts_le {n a b : ℝ} (h0 : 0 ≤ n) (h : Real.logb 2 n ≤ a) (ha : 0 ≤ a) : n * Real.exp (-b) ≤ Real.exp (-(b - a)) := by
  have : n ≤ Real.exp a := by
    rcases h0.eq_or_lt with rfl | p
    · exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp p]
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)] at h
      exact h.trans (mul_le_of_le_one_right ha (by linarith [Real.log_two_lt_d9]))
  rw [neg_sub, sub_eq_add_neg, Real.exp_add]; gcongr
theorem expandAt : ExpandAt := by
  intro C D _ _ ε hD hε b
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have t {κ : ℝ} (k : 1 ≤ κ) : Fintype.card C * tail (1 / 2 ^ 20) (κ * ε) (Fintype.card D) ≤ b := by
    refine mul_le_mul_of_nonneg_left (tail_le (by positivity) ?_) (Nat.cast_nonneg _)
    have : 1 / 2 ^ 150 ≤ κ * ε := hε.trans (le_mul_of_one_le_left ε0 k)
    rw [hD]; push_cast
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity))
  refine ⟨fun h => (contexts_le (Nat.cast_nonneg _) h (by positivity)).trans (Real.exp_le_exp.2 (by norm_num)),
    fun Y _ _ L h => ?_, fun ι B _ _ _ ctr L hι hB hx h => ?_⟩
  · refine (mass_mono _ fun _ u => Crowded.mono (mul_le_mul_of_nonneg_right (by norm_num) ε0) u).trans
      ((expandHash C D Y L ε (1 / 2 ^ 20) (by positivity) ε0 h).trans ?_)
    simpa only [one_mul] using t le_rfl
  · refine (mass_mono _ fun _ u => Crowded.mono ?_ u).trans ((expandCipher C D ι B ctr L ε (1 / 2 ^ 20) (1 + 1 / 2 ^ 88)
      (by positivity) ε0 (by positivity) hx h ?_).trans (t (by norm_num)))
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) ε0
    · have : (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card B) ≤ (2 ^ 20) ^ 2 / (2 * 2 ^ 128) := by
        rw [hB]; push_cast; gcongr <;> first | exact_mod_cast hι | norm_num
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (sub_le_sub_left this 1) (by positivity))
theorem share_le {A : Type} [Fintype A] [Nonempty A] (E : A → Prop) {r : ℝ}
    (h : ¬ r * Fintype.card A < (univ.filter E).card) : mean (unif A) (fun a => ind (E a)) ≤ .ofReal r :=
  le_of_mass (T := {a | E a}) (by
    rw [mass_unif, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]; convert not_lt.1 h; rfl)
theorem expandShare : ExpandShare := fun _ _ _ _ _ _ _ _ h c => share_le _ fun u => h ⟨c, by convert u⟩
end Vrf.Select
