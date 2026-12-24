import Vrf.Qrom.Proof.Modes.Densities
/-! # The densities of the Ascon and AES modes, and the values -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal
set_option exponentiation.threshold 512
variable {K Ky Hv A : Type} {M : K → Type}

section
variable [Fintype Hv] [Nonempty Hv]
theorem mean_cons {n : ℕ} (φ : (Fin (n + 1) → Hv) → ℝ≥0∞) :
    Common.mean (unif _) φ = Common.mean (unif Hv) fun a => Common.mean (unif (Fin n → Hv)) fun v => φ (Fin.cons a v) := by
  simp only [unif_pi, each_succ, mean_bind', mean_pure']
theorem all_le (S : Set Hv) {δ : ℝ≥0∞} (h : Common.mean (unif Hv) (fun a => ind (a ∈ S)) ≤ δ) (n : ℕ) :
    Common.mean (unif (Fin n → Hv)) (fun v => ind (∀ i, v i ∈ S)) ≤ δ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [mean_cons, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, Common.mean_mul, mean_mul_const]
    rw [pow_succ']; gcongr
theorem set_le (S : Set Hv) {k : ℕ} (h : S.encard ≤ k) : Core.mass (unif Hv) S ≤ k / Fintype.card Hv := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_ind _ _).ge.trans ((mean_unif_set S k h).trans (le_of_eq ?_)))
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
/-- Each later place lies in a set of k values that the first place fixes. -/
theorem tuples_le {n k : ℕ} (X : Set (Fin (n + 1) → Hv)) (S : Hv → Set Hv) (hS : ∀ a, (S a).encard ≤ k)
    (hX : ∀ v ∈ X, ∀ i : Fin n, v i.succ ∈ S (v 0)) : Core.mass (unif _) X ≤ (k / Fintype.card Hv) ^ n := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_ind _ _).ge.trans ?_)
  rw [mean_cons, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact Common.mean_le _ fun a _ => (mean_ind_mono _ fun v _ hv i => hX _ hv i).trans (all_le (S a) (mean_unif_set _ k (hS a)) n)
end
theorem range_le [Fintype Ky] {β : Type} (f : Ky → β) : (Set.range f).encard ≤ Fintype.card Ky := by
  rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans (by simp)
theorem sigma_eq {k : K} {a b : M k} (h : (⟨k, a⟩ : Sigma M) = ⟨k, b⟩) : a = b := eq_of_heq (Sigma.mk.inj h).2

variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Fintype Ky] [AddCommGroup Ky]
section
variable (k₀ : K) (inn out : Ky →+ M k₀) (hi : Injective inn) (ho : Injective out)
theorem ascon_crowd (n : ℕ) : Core.mass (unif _) ((ascon k₀ inn out hi ho).Crowd (n + 1)) ≤
    (Fintype.card Ky / Fintype.card (M k₀)) ^ n :=
  tuples_le _ (fun u => Set.range fun k => u + inn k) (fun _ => range_le _) fun v ⟨_, hv⟩ i => by
    obtain ⟨k, e⟩ := hv 0
    obtain ⟨k', e'⟩ := hv i.succ
    have : v 0 + inn k = v i.succ + inn k' := sigma_eq (e.trans e'.symm)
    exact ⟨k - k', by simp only [map_sub]; rw [← add_sub_assoc, this, add_sub_cancel_right]⟩
theorem ascon_close : (ascon k₀ inn out hi ho).Close (Fintype.card Ky / Fintype.card (M k₀)) := fun u =>
  set_le _ (le_trans (Set.encard_le_encard fun v ⟨_, hv⟩ => by
    obtain ⟨k, e⟩ := hv 0
    obtain ⟨k', e'⟩ := hv 1
    have : u + inn k = v + inn k' := sigma_eq (e.trans e'.symm)
    exact ⟨k - k', by simp only [map_sub]; rw [← add_sub_assoc, this, add_sub_cancel_right]⟩) (range_le fun k => u + inn k))
theorem ascon_twin : Core.mass (unif _) (ascon k₀ inn out hi ho).Twin ≤ ((1 : ℕ) / Fintype.card (M k₀)) ^ 1 :=
  tuples_le _ (fun u => {u}) (fun _ => by simp) fun v ⟨k, e⟩ i => by
    have : v 0 + inn k = v 1 + inn k := sigma_eq e
    rw [Subsingleton.elim i 0]; exact (add_right_cancel this).symm
theorem ascon_apart : (ascon k₀ inn out hi ho).Apart (Fintype.card Ky / Fintype.card (M k₀)) :=
  .inr fun _ _ (y' : M k₀) => set_le (Hv := M k₀) _ (le_trans (Set.encard_le_encard fun (y : M k₀) ⟨k, k', e⟩ => by
    have : y - out k = y' - out k' := sigma_eq e
    exact ⟨k - k', by simp only [map_sub]; rw [sub_eq_iff_eq_add.1 this]; abel⟩) (range_le fun k => y' + out k))
end
section
variable [Fintype A] [Nonempty A] (e : A ↪ K) (j : ∀ a, Ky ≃+ M (e a))
theorem aes_crowd (n : ℕ) : Core.mass (unif _) ((aes e j).Crowd (n + 1)) ≤ (Fintype.card Ky / Fintype.card (A × Ky)) ^ n :=
  tuples_le _ (fun u => Set.range fun k => (u.1, k)) (fun _ => range_le _) fun v ⟨_, hv⟩ i => by
    obtain ⟨k, h⟩ := hv 0
    obtain ⟨k', h'⟩ := hv i.succ
    exact ⟨(v i.succ).2, Prod.ext (e.injective (congrArg Sigma.fst (h.trans h'.symm))) rfl⟩
theorem aes_close : (aes e j).Close (Fintype.card Ky / Fintype.card (A × Ky)) := fun u =>
  set_le _ (le_trans (Set.encard_le_encard fun v ⟨_, hv⟩ => by
    obtain ⟨k, h⟩ := hv 0
    obtain ⟨k', h'⟩ := hv 1
    exact ⟨v.2, Prod.ext (e.injective (congrArg Sigma.fst (h.trans h'.symm))) rfl⟩) (range_le fun k => (u.1, k)))
theorem aes_twin : Core.mass (unif _) (aes e j).Twin ≤ ((1 : ℕ) / Fintype.card (A × Ky)) ^ 1 :=
  tuples_le _ (fun u => {u}) (fun _ => by simp) fun v ⟨k, h⟩ i => by
    rw [Subsingleton.elim i 0]
    show v 1 = v 0
    generalize v 0 = a, v 1 = b at h
    obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    obtain rfl : a = b := e.injective (congrArg Sigma.fst h)
    exact congrArg _ (add_left_cancel ((j a).injective (sigma_eq h))).symm
theorem aes_apart : (aes e j).Apart 0 := .inl fun v => (j _).surjective.comp (add_right_surjective v.2)
end

variable {Ky : Type} [Fintype Ky] [Nonempty Ky] [Fintype Hv] [Nonempty Hv]
/-- A bound may be replaced by a larger one, or by one that is at least 1. -/
theorem Mode.Secure.imp {F : Mode M Ky Hv} {Q t S η η'} {f g : ℝ → ℝ} (h : F.Secure Q t S η f) (hη : η' ≤ η)
    (fg : ∀ W, 0 ≤ W → f W ≤ g W ∨ 1 ≤ g W) : F.Secure Q t S η' g := by
  intro Us Sd T Z G α U RG _ _ _ _ pt test ρ p q d c b V hU hS ht hp
  rcases fg _ (work_nonneg q (max d b) (c + Q + t)) with u | u
  · exact (h Us Sd T Z G α U RG pt test ρ p q d c b V hU hS (fun x => (ht x).trans hη) hp).trans u
  · dsimp only
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    refine le_trans (div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)) u
    exact (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun w _ => gap_le_one ..).trans (by simp)
theorem to_page {F : Mode M Ky Hv} {W γ δ N : ℝ} {Q : ℕ} (hN : N = 2 ^ 128) (hW : 0 ≤ W) (hQ : Q ≤ 2 ^ 64) (g0 : 0 ≤ γ)
    (hγ : γ ≤ 1 / 2 ^ 192) (d0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 192) (hc : Core.mass (unif _) (F.Crowd (2 + 1)) ≤ 1 / 2 ^ 384)
    (ht : Core.mass (unif _) F.Twin ≤ 1 / 2 ^ 320) :
    F.value Q 2 N γ δ (Q ^ 2 / (2 ^ 128 : ℕ)) W + Q ^ 3 / (2 ^ 128 : ℕ) ^ 2 ≤ page W ∨ 1 ≤ page W := by
  unfold page Mode.value
  subst hN
  have hQ : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ
  generalize Core.mass (unif _) (F.Crowd (2 + 1)) = c, Core.mass (unif _) F.Twin = t at *
  rw [Nat.cast_pow, Nat.cast_two]
  rcases le_total W (2 ^ 128) with h | h
  · have a : (Q : ℝ) ^ 2 * γ ≤ (2 ^ 64) ^ 2 * (1 / 2 ^ 192) := by gcongr
    have b : W ^ 3 * c ≤ W ^ 3 * (1 / 2 ^ 384) := by gcongr
    have d : W ^ 2 * t ≤ (2 ^ 128) ^ 2 * (1 / 2 ^ 320) := (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by gcongr)
    have e : (W / 2 ^ 128) ^ 3 = W ^ 3 * (1 / 2 ^ 384) := by ring
    have f : W * ((Q : ℝ) ^ 2 / 2 ^ 128 * δ) ≤ 2 ^ 128 * ((2 ^ 64) ^ 2 / 2 ^ 128 * (1 / 2 ^ 192)) := by gcongr
    have g : (Q : ℝ) ^ 3 / (2 ^ 128) ^ 2 ≤ (2 ^ 64) ^ 3 / (2 ^ 128) ^ 2 := by gcongr
    rw [show (8 : ℝ) * 2 = 16 by norm_num, e]
    have i : 3 * (Q : ℝ) * 2 / 2 ^ 128 ≤ 3 * 2 ^ 64 * 2 / 2 ^ 128 := by gcongr
    left; norm_num at a b d f g i ⊢; linarith
  · have : (1 : ℝ) ≤ (W / 2 ^ 128) ^ 3 := one_le_pow₀ ((one_le_div (by positivity)).2 h)
    right; have := Real.sqrt_nonneg (16 * W / 2 ^ 128); have : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
    linarith
theorem ascon_secure (hD : Densities) : Ascon := by
  intro K Ky M _ _ _ _ _ k₀ inn out hi ho Q hk hm hQ
  have k' : (Fintype.card Ky : ℝ) = 2 ^ 128 := by rw [hk]; norm_num
  have m' : (Fintype.card (M k₀) : ℝ) = 2 ^ 320 := by rw [hm]; norm_num
  refine ((hD K Ky _ M (ascon k₀ inn out hi ho) Q 2 _ _ le_rfl (by positivity) (ascon_apart k₀ inn out hi ho)
    (ascon_close k₀ inn out hi ho)).2 _ (by positivity)).imp (by rw [k']; norm_num) fun W hW => to_page k' hW hQ
      (by positivity) ?_ (by positivity) ?_ ((ascon_crowd k₀ inn out hi ho 2).trans ?_) ((ascon_twin k₀ inn out hi ho).trans ?_)
  all_goals simp only [k', m']; norm_num
theorem aes_secure (hD : Densities) : Aes := by
  intro K Ky A M _ _ _ _ _ _ _ e j Q hk
  have k' : (Fintype.card Ky : ℝ) = 2 ^ 128 := by rw [hk]; norm_num
  have D := fun μ hμ => (hD K Ky _ M (aes e j) Q μ 0 _ hμ le_rfl (aes_apart e j) (aes_close e j)).2 (2 ^ 128) (by positivity)
  refine ⟨fun ha hQ => (D 2 le_rfl).imp (by rw [k']; norm_num) fun W hW => to_page k' hW hQ le_rfl (by norm_num)
    (by positivity) ?_ ((aes_crowd e j 2).trans ?_) ((aes_twin e j).trans ?_),
    fun ha μ hμ => (D μ hμ).imp (by rw [k']) fun W hW => .inl ?_⟩
  iterate 3 rw [Fintype.card_prod, hk, ha]; norm_num
  have a := mul_le_mul_of_nonneg_left (aes_crowd e j μ) (pow_nonneg hW (μ + 1))
  have b := mul_le_mul_of_nonneg_left (aes_twin e j) (pow_nonneg hW 2)
  rw [Fintype.card_prod, ha, ← hk, Nat.cast_mul, k'] at a b
  rw [narrow, Mode.value, Fintype.card_prod, ha, ← hk, Nat.cast_mul, k', show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num]
  generalize hN : (2 : ℝ) ^ 128 = N at a b ⊢
  have : N ≠ 0 := by rw [← hN]; positivity
  have e1 : W ^ (μ + 1) * (N / (N * N)) ^ μ = N * (W / N) ^ (μ + 1) := by
    rw [div_mul_cancel_left₀ this, div_pow, pow_succ N, inv_pow]; field_simp
  have e2 : W ^ 2 * (((1 : ℕ) : ℝ) / (N * N)) ^ 1 = (W / N) ^ 2 := by push_cast; field_simp
  have e3 : W * ((Q : ℝ) ^ 2 / N * (N / (N * N))) = W / N * (Q ^ 2 / N) := by field_simp
  linarith

end Vrf.Qrom.Modes
