import PrivacyLifting.SearchBound
open Finset Classical
noncomputable section
namespace SearchSampler
variable {X Y V Ω U : Type}

theorem sum_iid_prod [Fintype X] (ν f : X → ℝ) (n : ℕ) :
    ∑ b, iid ν n b * ∏ i, f (b i) = (∑ x, ν x * f x) ^ n := by
  rw [Fintype.sum_pow]; simp only [iid, prod_mul_distrib]
theorem pr_mono [Fintype X] {p : X → ℝ} (hp : IsLaw p) {E F : X → Prop} (h : ∀ x, E x → F x) : pr p E ≤ pr p F := by
  rw [pr_eq, pr_eq]
  refine avg_le hp fun x => ?_
  by_cases e : E x
  · rw [ind_pos e, ind_pos (h x e)]
  · rw [ind_neg e]; exact ind_nonneg _
theorem pr_compl [Fintype X] {p : X → ℝ} (hp : IsLaw p) (E : X → Prop) : pr p E + pr p (fun x => ¬ E x) = 1 := by
  rw [pr_eq, pr_eq, ← sum_add_distrib, ← hp.2]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : E x
  · rw [ind_pos e, ind_neg (not_not.mpr e)]; ring
  · rw [ind_neg e, ind_pos e]; ring
theorem pr_append [Fintype X] (ν : X → ℝ) (t s : ℕ) (E : (Fin (t + s) → X) → Prop) :
    pr (iid ν (t + s)) E = pr (both (iid ν t) (iid ν s)) (fun z => E (Fin.append z.1 z.2)) := by
  rw [pr_eq, pr_eq]
  refine (Fintype.sum_equiv (Fin.appendEquiv t s) _ _ fun z => ?_).symm
  have : (Fin.appendEquiv t s) z = Fin.append z.1 z.2 := rfl
  rw [this]
  simp only [both, iid, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ (1 + y)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])

theorem rep : Repeat := by
  intro X V _ ν g k n hν hn
  obtain ⟨s, t, rfl, hst, hts⟩ : ∃ s t, n = t + s ∧ s ≤ t ∧ t ≤ s + 1 := ⟨n / 2, n - n / 2, by omega, by omega, by omega⟩
  have hks : (k : ℝ) ≤ s * s := by
    have a : (t : ℝ) ≤ s + 1 := by exact_mod_cast hts
    have b : √(k : ℝ) ≤ s := by push_cast at hn; linarith
    have c := Real.mul_self_sqrt (show (0 : ℝ) ≤ k by positivity)
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  set p : X → ℝ := fun x => pr ν (fun y => g y = g x) with hp
  have p0 : ∀ x, 0 ≤ p x := fun x => pr_nonneg hν _
  have eγ : pr (both ν ν) (fun z => g z.1 = g z.2) = ∑ x, ν x * p x := by
    rw [pr_both]; simp only [hp, eq_comm]
  rw [eγ]
  set γ := ∑ x, ν x * p x with hγ
  have γ0 : 0 ≤ γ := sum_nonneg fun x _ => mul_nonneg (hν.1 x) (p0 x)
  have pr' : ∀ x, p x ≤ √γ := fun x => by
    refine Real.le_sqrt_of_sq_le ?_
    calc p x ^ 2 = ∑ y, ν y * (ind (g y = g x) * p x) := by
          simp only [← mul_assoc, ← sum_mul]; rw [← pr_eq, sq]
      _ ≤ γ := avg_le hν fun y => by
          by_cases e : g y = g x
          · rw [ind_pos e, one_mul]; simp only [hp, e, le_refl]
          · rw [ind_neg e, zero_mul]; exact p0 y
  have r0 := Real.sqrt_nonneg γ
  have rr := Real.mul_self_sqrt γ0
  generalize √γ = r at pr' r0 rr
  have s0 : (0 : ℝ) ≤ s := by positivity
  have d0 : 0 < 1 + s * r := by positivity
  have fx : ∀ x, Real.exp (-(s * p x)) ≤ 1 - s / (1 + s * r) * p x := fun x => by
    have a : 0 ≤ s * p x := mul_nonneg s0 (p0 x)
    refine (exp_neg_le a).trans ?_
    have b : s * p x / (1 + s * r) ≤ s * p x / (1 + s * p x) :=
      div_le_div_of_nonneg_left a (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left (pr' x) s0])
    have c : (1 + s * p x)⁻¹ = 1 - s * p x / (1 + s * p x) := by field_simp; ring
    rw [c, div_mul_eq_mul_div]; linarith
  have q : pr (iid ν (t + s)) (fun b => ¬ Rep fun i => g (b i)) ≤ (1 + s * (s / (1 + s * r) * γ))⁻¹ := by
    rw [pr_append, pr_both]
    calc _ ≤ ∑ a, iid ν t a * ∏ i, Real.exp (-(s * p (a i))) := avg_le (law_iid hν t) fun a => by
          by_cases inj : Function.Injective fun i => g (a i)
          · obtain ⟨m, m0, m1, e⟩ := fixed hν g (fun i => g (a i)) s (univ.image fun i => g (a i)) (fun v hv => by simpa using hv)
            rw [sum_image (fun i _ j _ h => inj h)] at m1
            refine (pr_mono (law_iid hν s) fun b hb i j h => hb ⟨Fin.castAdd s i, Fin.natAdd t j, ?_, ?_⟩).trans
              (e.le.trans ((pow_le_exp s m0 m1).trans (le_of_eq ?_)))
            · rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum, mul_neg]
            · intro c; have := congrArg Fin.val c; simp at this; omega
            · simpa only [Fin.append_left, Fin.append_right] using h
          · refine le_trans (pr_mono (F := fun _ => False) (law_iid hν s) fun b hb => inj fun i j h => ?_) ?_
            · by_contra c
              exact hb ⟨Fin.castAdd s i, Fin.castAdd s j, fun e => c (Fin.castAdd_injective _ _ e),
                by simpa only [Fin.append_left] using h⟩
            · simp only [pr, ite_false, sum_const_zero]; positivity
      _ = (∑ x, ν x * Real.exp (-(s * p x))) ^ t := sum_iid_prod ν (fun x => Real.exp (-(s * p x))) t
      _ ≤ Real.exp (t * (-(s / (1 + s * r) * γ))) := by
          refine pow_le_exp t (sum_nonneg fun x _ => mul_nonneg (hν.1 x) (Real.exp_pos _).le) ((avg_le hν fx).trans (le_of_eq ?_))
          simp only [mul_sub, mul_one, sum_sub_distrib, hν.2, hγ, mul_sum, mul_left_comm]
      _ ≤ Real.exp (-(s * (s / (1 + s * r) * γ))) := by
          have a : (s : ℝ) ≤ t := by exact_mod_cast hst
          have b : 0 ≤ s / (1 + s * r) * γ := by positivity
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := exp_neg_le (by positivity)
  have c := pr_compl (law_iid hν (t + s)) (fun b => Rep fun i => g (b i))
  have P0 := pr_nonneg (law_iid hν (t + s)) (fun b => Rep fun i => g (b i))
  generalize pr (iid ν (t + s)) (fun b => Rep fun i => g (b i)) = P at c P0 ⊢
  have kx : k * γ ≤ (s * r) * (s * r) := by nlinarith [mul_le_mul_of_nonneg_right hks γ0]
  have e : (1 + s * (s / (1 + s * r) * γ))⁻¹ = (1 + s * r) / (1 + s * r + s * r * (s * r)) := by
    rw [← rr]; field_simp
  have x0 : 0 ≤ s * r := by positivity
  rw [e] at q
  generalize s * r = x at q kx x0
  have key : x * x ≤ P * (1 + x + x * x) := by
    have : 1 - P ≤ (1 + x) / (1 + x + x * x) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  by_cases hx : x ≤ 3 / 4
  · refine (min_le_right _ _).trans ?_
    have : 1 + x + x * x ≤ 5 / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this P0]
  · refine (min_le_left _ _).trans ?_
    have hx := not_le.mp hx
    have : 1 + x + x * x ≤ 5 * (x * x) := by nlinarith
    have a := mul_le_mul_of_nonneg_left this P0
    have b : 0 < x * x := by positivity
    by_contra d
    nlinarith [not_le.mp d]
end SearchSampler
