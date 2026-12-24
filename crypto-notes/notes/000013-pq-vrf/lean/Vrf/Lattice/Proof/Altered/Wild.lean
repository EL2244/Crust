import Vrf.Lattice.Proof.Altered.Plan
import Vrf.Math.TableGauss.Main
import Vrf.Math.Streams.Rare
import Vrf.Math.Streams.Swap
import Vrf.Math.Cosets.Share
/-! # Ends that are not fine are rare -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Common.Gauss Vrf.Lattice.Streams Vrf.Streams Real
open scoped ENNReal

/-- A Gaussian of width at least 2 is a multiple of 4 with a chance of at most 3/8. -/
theorem four_dvd {σ : ℝ} (h : 2 ≤ σ) : mean (gauss σ) (fun x => ind (4 ∣ x)) ≤ 3 / 8 := by
  have s0 : 0 < σ := by linarith
  have e : exp (-2 * π ^ 2 * (1 / 2) ^ 2) ≤ 1 / 5 := by
    rw [show -2 * π ^ 2 * (1 / 2) ^ 2 = -(π ^ 2 / 2) by ring, exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by linarith [pi_sq_gt]) (add_one_le_exp _))
  have d : delta (σ / 4) ≤ 1 / 2 := by
    refine (delta_antitone (a := 1 / 2) (by norm_num) (by linarith)).trans ((delta_le_geom (by norm_num)).trans ?_)
    generalize exp _ = r at e
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  have c := TableGauss.mean_class (gauss σ) (m := 4) (by norm_num) 0
  rw [tsum_gauss_class s0.ne' 0 (by norm_num)] at c
  rw [mean_congr _ fun x _ => (by simp only [ind, Int.modEq_zero_iff_dvd]; congr : ind (4 ∣ x) = if x ≡ 0 [ZMOD 4] then 1 else 0), c,
    show (3 / 8 : ℝ≥0∞) = .ofReal (3 / 8) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have := delta_nonneg (σ / 4)
  push_cast
  calc _ ≤ σ / 4 * √(2 * π) * (1 + delta (σ / 4)) / (σ * √(2 * π)) := by
        gcongr
        exacts [(theta_mem (by linarith) le_rfl _).2, le_theta_zero s0]
    _ = (1 + delta (σ / 4)) / 4 := by field_simp
    _ ≤ _ := by linarith
/-- A tail in powers of two. -/
theorem tail_two {ν k : ℕ} {b : ℤ} (hν : 0 < ν) (hb : 0 ≤ b) (h : k * (2 * ν) ≤ b ^ 2) :
    mean (gauss √ν) (fun x => ind (b < |x|)) ≤ 2 * 2⁻¹ ^ k := by
  have n0 : (0 : ℝ) < ν := by exact_mod_cast hν
  refine (mean_ind_mono _ fun x _ hx => by exact_mod_cast hx.le).trans
    ((tail_abs (T := b) (sqrt_pos.2 n0).ne' (by exact_mod_cast hb)).trans ?_)
  rw [show (2 * 2⁻¹ ^ k : ℝ≥0∞) = .ofReal (2 * 2⁻¹ ^ k) by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos]; simp]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have h' : (k : ℝ) * (2 * ν) ≤ b ^ 2 := by exact_mod_cast h
  calc _ ≤ exp (k * -1) := exp_le_exp.2 (by rw [sq_sqrt n0.le, div_le_iff₀ (by positivity)]; linarith)
    _ = exp (-1) ^ k := exp_nat_mul ..
    _ ≤ _ := by
      gcongr
      rw [exp_neg]; exact inv_anti₀ two_pos (by linarith [add_one_le_exp 1])
theorem blocks_exists (p : PMF ℤ) (r n : ℕ) (E : Fin r → ℤ → Prop) {ε : ℝ≥0∞} (h : ∀ d, mean p (fun x => ind (E d x)) ≤ ε) :
    mean (blocksLaw p r n) (fun m => ind (∃ d i k, E d (m d i k))) ≤ (256 * r * n : ℕ) * ε := by
  refine (mean_ind_mono _ (E' := fun m => ∃ t ∈ (Finset.univ : Finset (Fin r × Fin n × Fin 256)), E t.1 (m t.1 t.2.1 t.2.2))
    fun m _ ⟨d, i, k, e⟩ => ⟨(d, i, k), Finset.mem_univ _, e⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ ε fun t _ => le_trans (le_of_eq ?_) (h t.1)).trans_eq ?_
  · refine (mean_each_coord _ t.1 fun v : Vec n => ind (E t.1 (v t.2.1 t.2.2))).trans ?_
    refine (mean_each_coord _ t.2.1 fun v : R => ind (E t.1 (v t.2.2))).trans ?_
    exact mean_each_coord _ t.2.2 fun v => ind (E t.1 v)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; congr 2; ring

/-- The masks of a layer have room: each W is wide against their deviation. -/
def MaskRoom (v : ℕ) (M : Masked) (n e k : ℕ) : Prop :=
  (∀ d, (k * (2 * (v * M.Λ : ℕ)) : ℤ) ≤ M.width d ^ 2) ∧ 8 * (256 * (M.ℓ + 1) * n) * 2 ^ e ≤ 2 ^ k
instance (v M n e k) : Decidable (MaskRoom v M n e k) := inferInstanceAs (Decidable (_ ∧ _))
theorem le_half_pow {a b e : ℕ} (hb : b ≠ 0) (h : a * 2 ^ e ≤ b) : (a : ℝ≥0∞) / b ≤ 2⁻¹ ^ e := by
  rw [ENNReal.div_le_iff (by simpa) (by simp), ← ENNReal.inv_pow, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast h
theorem untame {v : ℕ} (hv : 0 < v) {M : Masked} {n e k : ℕ} (h : MaskRoom v M n e k) :
    mean (blocksLaw (gauss √(v * M.Λ)) (M.ℓ + 1) n) (fun m => ind (¬ TameFor M m)) ≤ 2⁻¹ ^ (e + 2) := by
  simp only [TameFor, not_forall, not_le]
  refine (blocks_exists _ _ _ (fun d x => M.width d < |x|) (ε := 2 * 2⁻¹ ^ k) fun d => ?_).trans ?_
  · rw [← Nat.cast_mul]
    exact tail_two (Nat.mul_pos hv (by unfold Masked.Λ; omega)) (by unfold Masked.width; split_ifs <;> positivity) (h.1 d)
  · refine le_of_eq_of_le ?_ (le_half_pow (a := 256 * (M.ℓ + 1) * n * 2) (b := 2 ^ k) (by positivity) (le_of_eq_of_le (by ring) h.2))
    rw [Nat.cast_mul _ 2, Nat.cast_pow, div_eq_mul_inv, mul_assoc (_ : ℝ≥0∞), ENNReal.inv_pow]; rfl

theorem wild_of {P : Params} {e k : ℕ} (hκ : 0 < P.κ) (hv : 4 * P.κ ≤ P.var) (hc : 3 ^ P.T * 2 ^ (e + 1) ≤ 8 ^ P.T)
    (h1 : MaskRoom P.var P.L1 P.n1 e k) (h2 : MaskRoom P.var P.L2 P.n2 e k) : Wild P e := by
  have κ0 : (0 : ℝ) < P.κ := by exact_mod_cast hκ
  have c : mean (each P.T fun _ => gauss √(P.var / P.κ)) (fun c => ind (∀ j, 4 ∣ c j)) ≤ 2⁻¹ ^ (e + 1) := by
    simp only [Math.Cosets.ind_forall]
    rw [mean_each_prod _ fun x => ind (4 ∣ x)]
    refine (pow_le_pow_left' (four_dvd (le_sqrt_of_sq_le ?_)) _).trans (le_of_eq_of_le ?_ (le_half_pow (by positivity) hc))
    · rw [le_div_iff₀ κ0]; exact_mod_cast hv
    · rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]; push_cast; rfl
  have v0 : 0 < P.var := by omega
  unfold Wild ends
  simp only [mean_bind', mean_pure']
  refine (mean_mono _ (g' := fun y => ind (∀ j, 4 ∣ y.1 j) + (ind (¬ TameFor P.L1 y.2.2.1) + ind (¬ TameFor P.L2 y.2.2.2)))
    fun y _ => mean_le _ fun keep _ => le_trans (ind_mono ?_) ((ind_or_le ..).trans (add_le_add_right (ind_or_le ..) _))).trans ?_
  · rintro ⟨y', e, b, f⟩
    obtain rfl : y = y' := by cases keep <;> simp_all
    by_contra n
    simp only [not_or, not_not, not_forall] at n
    exact f ⟨b, n.2, n.1⟩
  · simp only [Draw.parts, both, mean_bind, mean_map, mean_add, mean_const]
    refine (add_le_add c (add_le_add (untame v0 h1) (untame v0 h2))).trans (le_of_eq ?_)
    have t (x : ℝ≥0∞) : x * 2⁻¹ + x * 2⁻¹ = x := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    rw [pow_succ _ (e + 1), t, pow_succ, t]
theorem wilds : Wilds :=
  ⟨wild_of (k := 222) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    wild_of (k := 225) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    wild_of (k := 300) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    wild_of (k := 222) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
end Vrf.Lattice.Altered
