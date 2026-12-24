import Vrf.Qrom.Proof.Rerand.Games
/-! # Module-LWE, and the form in numbers -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Function Finset Vrf.Core
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G H α : Type}

/-- An onto additive map keeps the uniform law. -/
theorem unif_hom [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] (f : G →+ H) (hf : Surjective f) :
    (unif G).map f = unif H := by
  have shift (h : H) : ((unif G).map f).map (h + ·) = (unif G).map f := by
    obtain ⟨g, rfl⟩ := hf h
    rw [PMF.map_comp, show (f g + ·) ∘ f = f ∘ (g + ·) from funext fun x => (map_add f g x).symm, ← PMF.map_comp, unif_map_add]
  refine ext_mean fun φ => ?_
  rw [← Common.mean_const (unif H) (Common.mean _ φ), ← funext fun h => congrArg (Common.mean · φ) (shift h)]
  simp only [Common.mean_map _ (_ + ·)]
  rw [Common.mean_comm]
  exact (mean_congr _ fun x _ => mean_unif_equiv (Equiv.addRight x) φ).trans (Common.mean_const ..)
theorem mean_split [Fintype α] [Nonempty α] (r m : ℕ) (φ : (Fin (r + m) → α) → ℝ≥0∞) : Common.mean (unif (Fin (r + m) → α)) φ =
    Common.mean (unif (Fin r → α)) fun a => Common.mean (unif (Fin m → α)) fun b => φ (Fin.append a b) := by
  rw [← mean_unif_congr (Fin.appendEquiv r m), mean_unif_prod]; rfl
theorem mean_rows [CommRing α] [Fintype α] (r m k : ℕ) (φ : Matrix (Fin (r + m)) (Fin k) α → ℝ≥0∞) :
    Common.mean (unif (Matrix (Fin (r + m)) (Fin k) α)) φ = Common.mean (unif (Matrix (Fin r) (Fin k) α)) fun a =>
      Common.mean (unif (Fin m → Fin k → α)) fun b => φ (.of (Fin.append a b)) := by
  let e : Matrix (Fin r) (Fin k) α × (Fin m → Fin k → α) ≃ Matrix (Fin (r + m)) (Fin k) α := Fin.appendEquiv r m
  rw [← mean_unif_congr e, mean_unif_prod]; rfl
theorem module : Module := by
  intro A T V C Y W X Z Q R _ _ _ _ _ _ _ _ _ _ k r m χ ψ π₀ π hash guess value g fragile near E P hπ top low S
  have sub (a : Matrix (Fin r) (Fin k) A) (b : Fin m → Fin k → A) : (Matrix.of (Fin.append a b)).submatrix (Fin.castAdd m) id = a :=
    funext fun i => Fin.append_left a b i
  have top' (a : Matrix (Fin r) (Fin k) A) (b : Fin m → Fin k → A) (s i) :
      (Matrix.of (Fin.append a b)).mulVec s (.castAdd m i) = a.mulVec s i := congrArg (· ⬝ᵥ s) (Fin.append_left a b i)
  have low' (a : Matrix (Fin r) (Fin k) A) (b : Fin m → Fin k → A) (s n) :
      (Matrix.of (Fin.append a b)).mulVec s (.natAdd r n) = s ⬝ᵥ b n := (congrArg (· ⬝ᵥ s) (Fin.append_right a b n)).trans (dotProduct_comm ..)
  have row (a : Matrix (Fin r) (Fin k) A) (b : Fin m → Fin k → A) (n) : Matrix.of (Fin.append a b) (.natAdd r n) = b n :=
    Fin.append_right a b n
  simp only [Setting.lwe, mlweShown, Common.tell, pr_draw, S, mean_bind', mean_pure', top, low]
  congr 2
  · rw [Common.mean_comm _ χ]
    refine congrArg _ (funext fun s => ?_)
    rw [Common.mean_comm _ ψ]
    refine congrArg _ (funext fun e => ?_)
    rw [mean_rows]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
    simp only [sub, Pi.add_apply, top', low', row, map_add]
    rfl
  · rw [mean_rows]
    refine congrArg _ (funext fun a => ?_)
    simp only [mean_split, sub, Fin.append_left, Fin.append_right, row]
    rw [Common.mean_comm (unif (Fin m → Fin k → A))]
    refine congrArg _ (funext fun u => ?_)
    rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin k → A) fun _ => V).symm, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [← unif_hom (π.compLeft (Fin m)) (hπ.comp_left), Common.mean_map]
    rfl

variable {K I B V X Z : Type} [AddCommGroup B] [AddCommGroup V] [Fintype B] [Fintype V] {m c : ℕ}
/-- Chernoff's bound for one coordinate of a subset sum. -/
theorem coordinate_tail {Ω : Type} {χ : PMF Ω} {e : Ω → Fin m → Fin c → ℤ} {σ : ℝ} (hσ : 0 < σ) (hm : 0 < m)
    (h : Subgaussian.Proxy χ (fun s (i : Fin m × Fin c) => e s i.1 i.2) (σ ^ 2)) (u : Fin m → Bool) (i : Fin c) (z : ℝ) (hz : z ^ 2 = 1) :
    Common.mean χ (fun s => ind (20 * σ * √m < z * subsum (e s) u i)) ≤ .ofReal (Real.exp (-200)) := by
  have hr : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have sq : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m.cast_nonneg
  set l := 20 / (σ * √m) with hl
  have l0 : 0 < l := by positivity
  have key := h fun j => if u j.1 ∧ j.2 = i then l * z else 0
  have e1 (s) : ∑ j : Fin m × Fin c, (if u j.1 ∧ j.2 = i then l * z else 0) * (e s j.1 j.2 : ℝ) = l * (z * subsum (e s) u i) := by
    simp only [Fintype.sum_prod_type, subsum, Finset.sum_apply, Int.cast_sum, mul_sum, ite_and]
    exact sum_congr rfl fun n _ => by cases u n <;> simp [mul_assoc]
  have e2 : σ ^ 2 * (∑ j : Fin m × Fin c, (if u j.1 ∧ j.2 = i then l * z else 0) ^ 2) / 2 ≤ 200 := by
    have : ∑ j : Fin m × Fin c, (if u j.1 ∧ j.2 = i then l * z else 0) ^ 2 ≤ ∑ _n : Fin m, l ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun n _ => by rcases Bool.eq_false_or_eq_true (u n) with a | a <;> simp [a, mul_pow, hz, sq_nonneg]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (sq_nonneg σ)) two_pos.le).trans_eq ?_
    rw [hl, div_pow, mul_pow, sq]; field_simp; norm_num
  simp only [e1] at key
  have mk := (markov χ _ (.ofReal (Real.exp 400))).trans (key.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 e2)))
  have e3 : ENNReal.ofReal (Real.exp 200) = .ofReal (Real.exp 400) * .ofReal (Real.exp (-200)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; norm_num
  rw [e3, ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top] at mk
  refine (mean_ind_mono _ fun s _ hs => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans mk
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs.le l0.le)
  rw [hl]; field_simp; norm_num
theorem exp_small : 2 ^ 11 * Real.exp (-200) ≤ 1 / 2 ^ 277 := by
  have : (2 : ℝ) ^ 288 ≤ Real.exp 200 := by
    rw [show (200 : ℝ) = (200 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 200)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith [show (2 : ℝ) ^ 11 * 2 ^ 277 = 2 ^ 288 by norm_num]
omit [Fintype B] [Fintype V] in
theorem sum_noisy (f : B →+ V) (ι : (Fin c → ℤ) →+ V) (b : Fin m → B) (e : Fin m → Fin c → ℤ) (u : Fin m → Bool) :
    (subsum (fun n => (b n, f (b n) + ι (e n))) u).2 = f (subsum (fun n => (b n, f (b n) + ι (e n))) u).1 + ι (subsum e u) := by
  simp only [subsum, Prod.snd_sum, Prod.fst_sum, map_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rcases Bool.eq_false_or_eq_true (u n) with a | a <;> simp [a]
theorem page_sound {ι : (Fin c → ℤ) →+ V} {χ : PMF (K × I × (Fin m → Fin c → ℤ))} {μ} {dot : K → B →+ V} {g : X → V → Z} {fragile}
    {σ : ℝ} (hc : c ≤ 2 ^ 10) (hσ : 0 < σ) (hm : 0 < m)
    (h : Subgaussian.Proxy χ (fun s (i : Fin m × Fin c) => s.2.2 i.1 i.2) (σ ^ 2))
    (st : ∀ x w δ, ¬ fragile x w → (∀ i, |(δ i : ℝ)| ≤ 20 * σ * √m) → g x (w + ι δ) = g x w) (all) :
    (page ι χ μ dot g fragile (20 * σ * √m)).Sound all (1 / 2 ^ 277) where
  exact := ext_mean fun φ => by rw [Common.mean_map, mean_unif_prod]; exact Common.mean_const (unif Unit) (Common.mean (unif (B × V)) φ)
  steady := by
    rintro (x : X) y (w : V) _ ⟨δ, hδ, rfl⟩ f
    cases all
    · have := st x (w + ι δ) (-δ) f fun i => by simpa using hδ i
      rw [map_neg, add_neg_cancel_right] at this
      exact this
    · exact (st x w δ f hδ).symm
  tail := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← mean_ind]
    simp only [mean_bind', mean_pure']
    refine (Common.mean_map ..).trans_le ?_
    rw [Common.mean_comm]
    refine Common.mean_le _ fun b _ => ?_
    rw [Common.mean_comm]
    refine Common.mean_le _ fun (u : (Fin m → Bool) × Unit) _ => ?_
    refine (mean_ind_mono χ (E' := fun s => ∃ j ∈ (univ : Finset (Fin c × Bool)),
      20 * σ * √m < (cond j.2 1 (-1) : ℝ) * (subsum s.2.2 u.1 : Fin c → ℤ) j.1) fun s _ hs => by_contra fun n => hs ⟨subsum s.2.2 u.1, fun i => ?_, ?_⟩).trans
      ((mean_ind_exists_le ..).trans ((sum_le_sum fun j _ => coordinate_tail hσ hm h u.1 j.1 (cond j.2 1 (-1)) (by cases j.2 <;> simp)).trans ?_))
    · push Not at n
      have a := n (i, true) (mem_univ _); have b := n (i, false) (mem_univ _)
      simp only [cond] at a b
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact sum_noisy (dot s.1) ι b s.2.2 u.1
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) exp_small)
      exact_mod_cast (by omega : c * 2 ≤ 2 ^ 11)
theorem loss_small {q d c ε : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 256) (hW : work q d c ≤ 2 ^ 128) :
    loss 1 q d c ε ≤ 1 / 2 ^ 61 := by
  have r : √c + 2 * √(q * d) ≤ 2 ^ 64 := le_of_sq_le_sq (hW.trans_eq (by norm_num)) (by positivity)
  have r1 := Real.sqrt_nonneg c; have r2 := Real.sqrt_nonneg (q * d)
  have c1 : c ≤ 2 ^ 128 := by nlinarith [Real.sq_sqrt hc]
  have s : √ε ≤ 1 / 2 ^ 128 := Real.sqrt_le_iff.2 ⟨by positivity, hε.trans_eq (by norm_num)⟩
  rw [loss, one_mul, Real.sqrt_mul' _ h0]
  have a := mul_le_mul c1 hε h0 (by positivity)
  have b := mul_le_mul (show 2 * √(q * d) ≤ 2 ^ 64 by linarith) s (Real.sqrt_nonneg _) (by positivity)
  norm_num at a b ⊢; linarith
theorem loss_add {j q d c x y : ℝ} (h : 0 ≤ j * q * d) (hx : 0 ≤ x) (hy : 0 ≤ y) : loss j q d c (x + y) ≤ loss j q d c x + loss j q d c y := by
  have : √(j * q * d * (x + y)) ≤ √(j * q * d * x) + √(j * q * d * y) := by
    have a := Real.sq_sqrt (mul_nonneg h hx); have b := Real.sq_sqrt (mul_nonneg h hy)
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg (Real.sqrt_nonneg (j * q * d * x)) (Real.sqrt_nonneg (j * q * d * y))]⟩
  simp only [loss]; linarith
/-- The price in terms of work. -/
theorem loss_le_work {j q d c ε : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ ε) : min (loss j q d c ε) 2 ≤ 2 * √(work (j * q) d c * ε) := by
  rw [work, Real.sqrt_mul' _ h0, Real.sqrt_sq (by positivity), add_mul, ← Real.sqrt_mul hc, mul_assoc 2, ← Real.sqrt_mul' _ h0]
  have r := Real.sqrt_nonneg (j * q * d * ε)
  by_cases h : c * ε ≤ 1
  · refine (min_le_left ..).trans ?_
    have : c * ε ≤ √(c * ε) := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hc h0])
    rw [loss]; linarith
  · linarith [min_le_right (loss j q d c ε) 2, Real.one_le_sqrt.2 (not_le.1 h).le]
theorem pr_mem {Q : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R Prop) : 0 ≤ E.Pr p ∧ E.Pr p ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using Setting.law_le p)⟩
theorem pr_four {Q : Type} {R : Q → Type} (E : Env Q R) (a b c d : Prog Q R Prop) : |E.Pr a - E.Pr b - (E.Pr c - E.Pr d)| ≤ 2 :=
  abs_le.2 ⟨by linarith [pr_mem E a, pr_mem E b, pr_mem E c, pr_mem E d], by linarith [pr_mem E a, pr_mem E b, pr_mem E c, pr_mem E d]⟩
theorem pageClaim : Page := by
  intro K I B V X Z Q R _ _ _ _ L c ι χ μ dot g fragile σ η bound S hL hc hσ hη h st rare E a A q d n₀ hE D
  have e : bound = 20 * σ * √((L + 512 : ℕ) : ℝ) := by simp [bound]
  have sound (all) : S.Sound all (1 / 2 ^ 277) := by
    have := page_sound (μ := μ) (dot := dot) (ι := ι) (g := g) (fragile := fragile) hc hσ (by omega) h (e ▸ st) all
    rwa [← e] at this
  have l0 := Setting.leftover_nonneg (S := S)
  have left : S.leftover ≤ 1 / 2 ^ 257 := by
    have : (Fintype.card (B × V) : ℝ) / 2 ^ (L + 512) ≤ (1 / 2 ^ 256) ^ 2 := by
      rw [div_le_iff₀ (by positivity), pow_add, mul_left_comm]
      exact le_trans (b := 2 ^ L) (by exact_mod_cast hL) (le_of_eq (by norm_num))
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, this⟩) two_pos.le).trans_eq (by norm_num)
  have small {c : ℝ} (h0 : 0 ≤ c) (hW : work q d c ≤ 2 ^ 128) : loss 1 q d c (S.leftover + 1 / 2 ^ 277) + loss 1 q d c S.leftover ≤ 1 / 2 ^ 60 := by
    linarith [loss_small h0 (ε := S.leftover + 1 / 2 ^ 277) (by positivity) (by norm_num at left ⊢; linarith) hW,
      loss_small h0 l0 (left.trans (by norm_num)) hW]
  refine ⟨fun n u v hW => ?_, fun β u hW hβ => ?_⟩
  · have := classical S Q R E a D 1 q d (n₀ + n) hE ((usual S Q R a A 1 q d _ 0).2.2 _ ((usual S Q R a A 1 q d n₀ n).1 u v)) _ η n (sound _) ⟨hη, fun x _ => rare x⟩ v
    simp only [Nat.cast_one, Nat.cast_add] at this
    have s := small (by positivity) hW
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have := superposed S Q R E a D 1 q d n₀ hE ((usual S Q R a A 1 q d _ 0).2.2 _ ((usual S Q R a A 1 q d n₀ 0).2.1 u)) _ η β (sound _) ⟨hη, le_trans ?_ hβ⟩
  · simp only [Nat.cast_one] at this
    have s := small (by positivity) hW
    have w := loss_le_work (j := 1) (q := q) (d := d) (Nat.cast_nonneg n₀) hη
    have ad := loss_add (j := 1) (q := q) (d := d) (c := n₀) (by positivity) hη (show 0 ≤ S.leftover + 1 / 2 ^ 277 by positivity)
    have b0 : 0 ≤ β := ENNReal.toReal_nonneg.trans hβ
    rw [one_mul] at w; rw [← add_assoc] at ad
    rcases min_le_iff.1 w with w | w
    · linarith
    · exact (pr_four E _ _ _ _).trans (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 60 by positivity])
  refine ENNReal.toReal_mono (event_ne_top _ _) ?_
  rw [← mean_ind, ← mean_ind]
  refine (Common.mean_map ..).trans_le (mean_ind_mono _ fun s _ ⟨x, hx⟩ hs => hx.not_ge (le_trans (le_of_eq ?_) (rare x)))
  rw [Core.mass, Core.mass, ← unif_hom _ hs, PMF.toOuterMeasure_map_apply]; rfl
end Vrf.Qrom.Rerand
