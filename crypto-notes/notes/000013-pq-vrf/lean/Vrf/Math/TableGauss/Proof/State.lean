import Vrf.Math.TableGauss.Proof.Table
import Vrf.Math.TableGauss.Proof.Facts
import Common.Tools.LatticeSum
import Common.Tools.Product
/-! # All the draws of a state -/
noncomputable section
namespace Vrf.TableGauss
open Common Common.Gauss Real Finset
open scoped ENNReal
variable {C Z M₁ M₂ : Type} [Fintype C] [Fintype Z] [Fintype M₁] [Fintype M₂]

theorem parts_eq (c z m₁ m₂ : PMF ℤ) : parts C Z M₁ M₂ c z m₁ m₂ = (indep fun _ => c).bind fun a =>
    ((indep fun _ => z).bind fun b => ((indep fun _ => m₁).bind fun d => (indep fun _ => m₂).map (d, ·)).map (b, ·)).map (a, ·) := by
  simp only [PMF.map_bind, PMF.map_comp]; rfl

theorem pair_apply {α β : Type} (p : PMF α) (q : PMF β) (y : α × β) : (p.bind fun a => q.map (a, ·)) y = p y.1 * q y.2 := by
  rw [← mean_ind_eq, mean_bind, ← mean_ind_eq p, ← mean_ind_eq q, ← mean_mul_const]
  refine mean_congr _ fun a _ => ?_
  rw [mean_map, ← mean_mul]
  exact mean_congr _ fun b _ => by rw [← ind_and]; exact ind_congr Prod.ext_iff

theorem parts_apply (c z m₁ m₂ : PMF ℤ) (y) : parts C Z M₁ M₂ c z m₁ m₂ y =
    (∏ i, c (y.1 i)) * ((∏ i, z (y.2.1 i)) * ((∏ i, m₁ (y.2.2.1 i)) * ∏ i, m₂ (y.2.2.2 i))) := by
  simp only [parts_eq, pair_apply, indep_apply]

theorem statDist_copies {ι : Type} [Fintype ι] {p p' : PMF ℤ} {ε : ℝ} (h : statDist p p' ≤ ε) :
    statDist (indep fun _ : ι => p) (indep fun _ => p') ≤ Fintype.card ι * ε := by
  refine (product ι ℤ _ _).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]; gcongr

theorem Kinds.within {w : Widths} {c z m₁ m₂ : ℝ} (h : Kinds w c z m₁ m₂) (T n f₁ f₂ : ℕ) :
    Within w T n f₁ f₂ (T * c + n * z + f₁ * m₁ + f₂ * m₂) := fun C Z M₁ M₂ _ _ _ _ hC hZ h₁ h₂ => by
  subst hC hZ h₁ h₂
  rw [drawn, exact, parts_eq, parts_eq, add_assoc, add_assoc]
  exact (statDist_pair ..).trans <| add_le_add (statDist_copies h.1) <| (statDist_pair ..).trans <|
    add_le_add (statDist_copies h.2.1) <| (statDist_pair ..).trans <| add_le_add (statDist_copies h.2.2.1) (statDist_copies h.2.2.2)

theorem Within.mono {w : Widths} {T n f₁ f₂ : ℕ} {ε ε' : ℝ} (h : Within w T n f₁ f₂ ε) (l : ε ≤ ε') : Within w T n f₁ f₂ ε' :=
  fun C Z M₁ M₂ _ _ _ _ a b c d => (h C Z M₁ M₂ a b c d).trans l

theorem statDist_mask (p p' : PMF ℤ) (l : ℤ) : statDist (mask p l) (mask p' l) ≤ 2 * statDist p p' :=
  (statDist_conv ..).trans (by linarith [statDist_map p p' (l * ·)])

theorem state : State := fun w a b hB hκ h₁ h₂ ha hb => by
  intro c z m
  have hν : 0 < w.ν := by nlinarith [sq_nonneg (w.l₁ : ℝ)]
  have hz := precision w.B b w.ν hB hν hb
  have hm : ∀ l : ℤ, 1 + (l : ℝ) ^ 2 ≤ w.ν → statDist (mask (table w.B w.ν) l) (gauss √(w.ν * (1 + l ^ 2))) ≤ m l := fun l hl =>
    (statDist_triangle _ (mask (gauss √w.ν) l) _).trans <|
      add_le_add ((statDist_mask ..).trans (by gcongr)) (masked w.ν l hl).2
  have k : Kinds w c z (m w.l₁) (m w.l₂) := ⟨by
    rw [← doubled _ (by positivity)]
    exact (statDist_map ..).trans (precision w.B a _ hB (by positivity) ha), hz, hm _ h₁, hm _ h₂⟩
  exact ⟨k, k.within⟩

theorem prod_gauss {ι : Type} [Fintype ι] {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (x : ι → ℤ) :
    ∏ i, ENNReal.ofReal (rho √ν (x i) / K) = .ofReal (exp (-(∑ i, (x i : ℝ) ^ 2) / (2 * ν)) / K ^ Fintype.card ι) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (div_pos (rho_pos _ _) hK).le, prod_div_distrib, prod_const, card_univ]
  simp only [rho, sq_sqrt hν.le]
  rw [← exp_sum, ← sum_div, sum_neg_distrib]

theorem byWeight : ByWeight := fun w C Z M₁ M₂ _ _ _ _ hν hκ => by
  have l₁ : 0 < 1 + (w.l₁ : ℝ) ^ 2 := by positivity
  have l₂ : 0 < 1 + (w.l₂ : ℝ) ^ 2 := by positivity
  have g : ∀ {v : ℝ}, 0 < v → ∀ x : ℤ, gauss √v 0 x = .ofReal (rho √v x / theta √v 0) := fun h x => by
    rw [gauss_apply (by positivity), sub_zero]
  have t : ∀ {v : ℝ}, 0 < v → 0 < theta √v 0 := fun h => theta_pos (by positivity) 0
  have tc : 0 < theta (√(w.ν / w.κ) / 2) 0 := theta_pos (by positivity) 0
  have t0 := t hν
  have t1 := t (mul_pos hν l₁)
  have t2 := t (mul_pos hν l₂)
  refine ⟨theta (√(w.ν / w.κ) / 2) 0 ^ Fintype.card C * (theta √w.ν 0 ^ Fintype.card Z *
    (theta √(w.ν * (1 + w.l₁ ^ 2)) 0 ^ Fintype.card M₁ * theta √(w.ν * (1 + w.l₂ ^ 2)) 0 ^ Fintype.card M₂)),
    by positivity, fun y => ?_⟩
  rw [exact, parts_apply, ← doubled' (by positivity)]
  simp only [doubled_apply (show 0 < √(w.ν / w.κ) by positivity)]
  split_ifs with h
  · simp only [h, if_true, g hν, g (mul_pos hν l₁), g (mul_pos hν l₂)]
    rw [prod_gauss (div_pos hν hκ) tc, prod_gauss hν t0, prod_gauss (mul_pos hν l₁) t1, prod_gauss (mul_pos hν l₂) t2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add, ← exp_add, weight]
    congr 3
    field_simp
    ring
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ i) (if_neg hi), zero_mul]

theorem ripple_mask {ν : ℝ} {l : ℤ} {L k : ℕ} (hl : |l| ≤ L) (h0 : 0 ≤ ν) (h : 0.6931471808 * k + 0.75 ≤ 19.7392 * (ν / (1 + L ^ 2))) :
    2.1 * ripple (ν / (1 + l ^ 2)) ≤ 1 / 2 ^ k := by
  have : (l : ℝ) ^ 2 ≤ L ^ 2 := by exact_mod_cast sq_le_sq' (abs_le.1 hl).1 (abs_le.1 hl).2
  exact ripple_le (by positivity) (h.trans (by gcongr))

theorem ripples : Ripples := ⟨fun _ h => ripple_mask (L := 10) h (by norm_num) (by norm_num),
  fun _ h => ripple_mask (L := 14) h (by norm_num) (by norm_num), fun _ h => ripple_mask (L := 19) h (by norm_num) (by norm_num)⟩

theorem entry_zero_num {ν : ℝ} (hν : 0 < ν) (B i : ℕ) (hB : 1 ≤ B) (h : 2 * 0.6931471808 * B * ν < i ^ 2) : entry B ν i = 0 :=
  entry_zero hν B i hB (lt_of_le_of_lt (by have := log_two_lt_d9; gcongr) h)

theorem kinds_of (w : Widths) (a b : ℕ) {r : ℝ} (hB : 1 ≤ w.B) (hκ : 0 < w.κ) (h₁ : 1 + (w.l₁ : ℝ) ^ 2 ≤ w.ν)
    (h₂ : 1 + (w.l₂ : ℝ) ^ 2 ≤ w.ν) (ha : 2 * 0.6931471808 * w.B * (w.ν / w.κ / 4) < (a + 1 : ℕ) ^ 2)
    (hb : 2 * 0.6931471808 * w.B * w.ν < (b + 1 : ℕ) ^ 2) (r₁ : 2.1 * ripple (w.ν / (1 + w.l₁ ^ 2)) ≤ r)
    (r₂ : 2.1 * ripple (w.ν / (1 + w.l₂ ^ 2)) ≤ r) {c z m : ℝ} (hc : c = a + 2) (hz : z = b + 2) (hm : m = 2 * z) :
    Kinds w (c / 2 ^ w.B) (z / 2 ^ w.B) (m / 2 ^ w.B + r) (m / 2 ^ w.B + r) := by
  have hν : 0 < w.ν := by nlinarith [sq_nonneg (w.l₁ : ℝ)]
  obtain ⟨k1, k2, k3, k4⟩ := (state w a b hB hκ h₁ h₂ (entry_zero_num (by positivity) _ _ hB ha) (entry_zero_num hν _ _ hB hb)).1
  subst hc hz hm
  exact ⟨k1, k2, k3.trans (add_le_add (mul_div_assoc ..).ge r₁), k4.trans (add_le_add (mul_div_assoc ..).ge r₂)⟩

theorem setKinds : SetKinds :=
  ⟨kinds_of one 16 507 (by decide) (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) (by norm_num [one])
      (by norm_num [one]) (ripples.1 5 (by decide)) (ripples.1 10 (by decide)) (by norm_num) (by norm_num) (by norm_num),
    kinds_of three 16 623 (by decide) (by norm_num [three]) (by norm_num [three]) (by norm_num [three]) (by norm_num [three])
      (by norm_num [three]) (ripples.2.1 4 (by decide)) (ripples.2.1 14 (by decide)) (by norm_num) (by norm_num) (by norm_num),
    kinds_of five 15 569 (by decide) (by norm_num [five]) (by norm_num [five]) (by norm_num [five]) (by norm_num [five])
      (by norm_num [five]) (ripples.2.2 7 (by decide)) (ripples.2.2 19 (by decide)) (by norm_num) (by norm_num) (by norm_num),
    kinds_of wide 18 567 (by decide) (by norm_num [wide]) (by norm_num [wide]) (by norm_num [wide]) (by norm_num [wide])
      (by norm_num [wide]) (ripples.1 5 (by decide)) (ripples.1 10 (by decide)) (by norm_num) (by norm_num) (by norm_num)⟩

set_option exponentiation.threshold 500 in
theorem sets : Sets := ⟨(setKinds.1.within _ _ _ _).mono (by norm_num), (setKinds.2.1.within _ _ _ _).mono (by norm_num),
  (setKinds.2.2.1.within _ _ _ _).mono (by norm_num), (setKinds.2.2.2.within _ _ _ _).mono (by norm_num)⟩

theorem indep_eq_pi {ι β : Type} [Fintype ι] (p : ι → PMF β) : indep p = Subgaussian.pi p :=
  PMF.ext fun y => by rw [indep_apply, Subgaussian.pi_apply]

theorem indep_map {ι β γ : Type} [Fintype ι] (p : ι → PMF β) (f : ι → β → γ) :
    (indep fun i => (p i).map (f i)) = (indep p).map fun y i => f i (y i) := by
  rw [indep_eq_pi, indep_eq_pi, Subgaussian.pi_map]

theorem indep_unif {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] :
    (indep fun _ : ι => unif β) = unif (ι → β) := PMF.ext fun y => by
  simp only [indep_apply, unif_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

theorem mask_table (B : ℕ) (ν : ℝ) (l : ℤ) : mask (table B ν) l =
    (unif (Fin (2 ^ B) × Fin (2 ^ B))).map fun u => read B ν u.1.val + l * read B ν u.2.val := ext_mean fun g => by
  simp only [mask, conv, table, mean_bind', mean_pure', mean_map, mean_unif_prod]

theorem words : Words := fun B ν l ι _ _ => by
  simp only [mask_table]
  simp only [table, indep_map, indep_unif, and_self]
end Vrf.TableGauss
