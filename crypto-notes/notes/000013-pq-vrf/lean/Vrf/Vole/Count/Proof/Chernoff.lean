import Vrf.Vole.Count.Proof.Tree
import Common.Tools.Product
/-! # Chernoff's bound for the sums of m - 1 -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Finset
open scoped ENNReal
variable {S H C ι : Type}

theorem unif_inst {A : Type} (i j : Fintype A) [Nonempty A] : @unif A i _ = @unif A j _ := by rw [Subsingleton.elim i j]
section Pi
variable {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype ((i : ι) → A i)] [Nonempty ((i : ι) → A i)]
theorem unif_eq_pi  :
    unif ((i : ι) → A i) = Subgaussian.pi fun i => unif (A i) := by
  ext y
  simp only [Subgaussian.pi_apply, PMF.uniformOfFintype_apply, ← Nat.card_eq_fintype_card, Nat.card_pi, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib fun _ _ _ _ _ => .inl (by simp [Nat.card_pos.ne'])
theorem mean_unif_prod_pi  (f : (i : ι) → A i → ℝ≥0∞) :
    mean (unif ((i : ι) → A i)) (fun y => ∏ i, f i (y i)) = ∏ i, mean (unif (A i)) (f i) := by
  simp only [unif_eq_pi, mean, Subgaussian.pi_apply, ← prod_mul_distrib]
  exact Subgaussian.tsum_pi fun i b => unif (A i) b * f i b
/-- One coordinate of a uniform tuple is uniform. -/
theorem mean_unif_at  (i) (f : A i → ℝ≥0∞) :
    mean (unif ((i : ι) → A i)) (fun y => f (y i)) = mean (unif (A i)) f := by
  rw [← mean_unif_congr (Equiv.piSplitAt i A).symm, mean_unif_prod]
  simp
end Pi
variable [Fintype S] [Fintype C] [Nonempty C]
theorem mult_sub (h : S → C) (s) : mult h s - 1 = ∑ s' : {s' // s' ≠ s}, if h s' = h s then 1 else 0 := by
  rw [mult, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← add_sum_erase _ _ (mem_univ s), if_pos rfl,
    Nat.add_sub_cancel_left, sum_subtype (p := (· ≠ s)) _ (by simp)]
/-- The generating function of m - 1. -/
theorem mgf_mult [Fintype (S → C)] [Nonempty (S → C)] (s : S) {y ρ : ℝ} (hy : 1 ≤ y) (hρ : Fintype.card S / Fintype.card C ≤ ρ) :
    mean (unif (S → C)) (fun h => .ofReal y ^ (mult h s - 1)) ≤ .ofReal (Real.exp ((y - 1) * ρ)) := by
  have M : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [← mean_unif_congr (Equiv.funSplitAt s C).symm, mean_unif_prod]
  refine mean_le _ fun c _ => ?_
  have one : mean (unif C) (fun b => if b = c then ENNReal.ofReal y else 1) ≤ .ofReal (Real.exp ((y - 1) / Fintype.card C)) := by
    have : ∀ b, (if b = c then ENNReal.ofReal y else 1) = .ofReal (y - 1) * ind (b = c) + 1 := fun b => by
      split_ifs with e
      · rw [ind_pos e, mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one, sub_add_cancel]
      · simp [ind_neg e]
    simp only [this]
    rw [mean_add_const, mean_mul, mean_ind_eq, PMF.uniformOfFintype_apply, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos M, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (Real.add_one_le_exp _)
  calc _ = mean (unif ({s' // s' ≠ s} → C)) fun h => ∏ s', if h s' = c then ENNReal.ofReal y else 1 := by
        congr 1; funext h
        rw [mult_sub, ← prod_pow_eq_pow_sum]
        refine prod_congr rfl fun s' _ => ?_
        simp [Equiv.funSplitAt, Equiv.piSplitAt, s'.2]
    _ ≤ .ofReal (Real.exp ((y - 1) / Fintype.card C)) ^ Fintype.card {s' // s' ≠ s} := by
        rw [mean_unif_prod_pi (fun _ b => if b = c then ENNReal.ofReal y else 1)]
        exact (prod_le_prod' fun _ _ => one).trans (by simp)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : (Fintype.card {s' // s' ≠ s} : ℝ) ≤ Fintype.card S := Nat.cast_le.2 (Fintype.card_subtype_le _)
        calc _ = (y - 1) * (Fintype.card {s' // s' ≠ s} / Fintype.card C) := by ring
          _ ≤ _ := by gcongr; exact le_trans (by gcongr) hρ
/-- Markov's inequality for a count. -/
theorem tail_le {A : Type} (p : PMF A) (f : A → ℕ) {y x β : ℝ} (hy : 1 ≤ y)
    (h : mean p (fun a => .ofReal y ^ f a) ≤ .ofReal β) : mean p (fun a => ind (¬ (f a : ℝ) < x)) ≤ .ofReal (β / y ^ x) := by
  have pos : 0 < y ^ x := Real.rpow_pos_of_pos (by linarith) _
  rw [ENNReal.ofReal_div_of_pos pos, ENNReal.le_div_iff_mul_le (.inl (by simpa)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (mul_le_mul_right (mean_ind_mono p fun a _ k => ?_) _) ((markov p _ _).trans h)
  rw [← ENNReal.ofReal_pow (by linarith), ← Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hy (not_lt.1 k))
theorem chernoff_eq {μ x : ℝ} (h0 : 0 < μ) (h : μ < x) : Real.exp ((x / μ - 1) * μ) / (x / μ) ^ x = chernoff μ x := by
  have hx : 0 < x := h0.trans h
  rw [chernoff, mul_div_assoc, Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, ← mul_assoc, ← Real.exp_add,
    div_eq_mul_inv, ← Real.inv_rpow (by positivity), inv_div]
  congr 2; field_simp; ring
variable [Fintype H] (T : Nodes H)
/-- One level: a union over its nodes and the seeds. -/
theorem level {A : Type} [Fintype A] [Nonempty A] {n : ℕ} (f : Idx n → Bits H → A → ℕ) {y x β : ℝ} (hy : 1 ≤ y) 
    (h : ∀ p s, mean (unif A) (fun a => .ofReal y ^ f p s a) ≤ .ofReal β) :
    mean (unif (Idx n → A)) (fun u => ind (¬ ∀ p s, (f p s (u p) : ℝ) < x)) ≤
      .ofReal (2 ^ (n + 1) * (2 ^ Fintype.card H * (β / y ^ x))) := by
  have : ∀ u : Idx n → A, (¬ ∀ p s, (f p s (u p) : ℝ) < x) ↔ ∃ c ∈ (univ : Finset (Idx n × Bits H)), ¬ (f c.1 c.2 (u c.1) : ℝ) < x :=
    fun u => by simp
  simp only [this]
  refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (.ofReal (β / y ^ x)) fun c _ => ?_).trans (le_of_eq ?_))
  · exact (mean_unif_at (A := fun _ => A) c.1 fun a => ind (¬ (f c.1 c.2 a : ℝ) < x)).le.trans (tail_le _ _ hy (h _ _))
  · rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    simp
/-- The tables of a level, two by two. -/
def twos (n : ℕ) (A : Type) : (Idx n → F2 → A) ≃ (Idx (n + 1) → A) :=
  (Equiv.curry ..).symm.trans (((Equiv.prodComm ..).trans (Fin.snocEquiv fun _ => F2)).arrowCongr (.refl A))
theorem twos_snoc {n : ℕ} {A : Type} (v : Idx n → F2 → A) (p b) : twos n A v (Fin.snoc p b) = v p b := by
  simp [twos, Fin.snocEquiv, Function.uncurry]
theorem light_rare {y x : ℝ} (hy : 1 ≤ y) (n : ℕ) : ∀ {A : Type} [Fintype A] [Nonempty A] (f : Idx n → Bits H → A → ℕ) {β : ℝ},
    1 ≤ β → (∀ p s, mean (unif A) (fun a => .ofReal y ^ f p s a) ≤ .ofReal β) →
    mean (unif (Idx n → A)) (fun u => ind (¬ Light T x n fun p s => f p s (u p))) ≤
      .ofReal (2 * 2 ^ (n + 1) * (2 ^ Fintype.card H * (β ^ 2 ^ n / y ^ x))) := by
  have pos : 0 < y ^ x := Real.rpow_pos_of_pos (by linarith) _
  induction n with
  | zero =>
    intro A _ _ f β hβ h
    refine (level f hy h).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_zero, pow_one β]; gcongr; norm_num
  | succ n ih =>
    intro A _ _ f β hβ h
    simp only [Light, not_and_or]
    refine (mean_ind_or_le ..).trans ((add_le_add (level f hy h) ?_).trans
      (b := _ + .ofReal (2 * 2 ^ (n + 1) * (2 ^ Fintype.card H * ((β ^ 2) ^ 2 ^ n / y ^ x)))) ?_)
    · rw [← mean_unif_congr (twos n A)]
      simp only [twos_snoc]
      refine ih (A := F2 → A) (fun p s a => ∑ b, f (Fin.snoc p b) (kid T p s b) (a b)) (one_le_pow₀ hβ) fun p s => ?_
      simp only [← prod_pow_eq_pow_sum]
      rw [mean_unif_prod_pi (A := fun _ => A) fun b a => ENNReal.ofReal y ^ f (Fin.snoc p b) (kid T p s b) a]
      exact (prod_le_prod' fun _ _ => h _ _).trans (by simp [ENNReal.ofReal_pow (zero_le_one.trans hβ)])
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← pow_mul, ← pow_succ' 2 n]
      refine ENNReal.ofReal_le_ofReal ?_
      have : β ≤ β ^ 2 ^ (n + 1) := le_self_pow₀ hβ (by positivity)
      have k : β / y ^ x ≤ β ^ 2 ^ (n + 1) / y ^ x := by gcongr
      rw [pow_succ (2 : ℝ) (n + 1)]
      have := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 2 ^ (n + 1) * 2 * 2 ^ Fintype.card H by positivity)
      linarith
theorem heavyRare : HeavyRare := by
  intro H C _ _ _ T n μ x hμ hx
  have M : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hy : 1 ≤ x / μ := (one_le_div h0).2 hx.le
  refine (light_rare T hy n (fun _ s h => mult h s - 1) (β := Real.exp ((x / μ - 1) * (μ / 2 ^ n)))
    (Real.one_le_exp (mul_nonneg (by linarith) (by positivity))) fun _ s => mgf_mult s hy ?_).trans (le_of_eq ?_)
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hμ
    simp; ring
  · rw [← Real.exp_nat_mul, ← chernoff_eq h0 hx, mul_assoc _ (2 ^ Fintype.card H : ℝ)]
    congr 5; push_cast; field_simp
theorem lemma2 : Lemma2 := by
  intro n c x cap T
  have h := heavyRare (Fin 128) (Bits (Fin c)) T n _ x (le_of_eq (by
    rw [Fintype.card_fin, pow_succ (2 : ℝ) 127, pow_succ (2 : ℝ) n]; simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; ring)) cap.1
  refine (mean_ind_mono (E' := Heavy T x) _ ?_).trans
    (((congrArg (mean · _) (unif_inst ..)).trans_le h).trans (ENNReal.ofReal_le_ofReal ?_))
  · exact fun com _ ⟨c, amb, k⟩ => by_contra fun l => (openings_le _ _ T n com c x l amb).not_gt k
  · refine (mul_le_mul_of_nonneg_left cap.2 (by positivity)).trans (le_of_eq ?_)
    rw [Fintype.card_fin, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, show (268 : ℕ) = 128 + 140 from rfl, pow_add (2 : ℝ) 128]
    field_simp
end Vrf.Vole.Count
