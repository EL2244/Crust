import Vrf.Math.Streams.Swap
/-! # Ternary vectors of fixed weight, drawn one entry after the other -/
noncomputable section
namespace Vrf.Streams
open Classical Common Finset Function
open scoped ENNReal

/-- Whether a uniform number below `K` is below `m`. -/
def under (K m : ℕ) [NeZero K] : PMF Bool := (unif (Fin K)).map fun u => decide (u.val < m)
/-- Zero, or a uniform sign. -/
def signed (p : PMF Bool) : PMF ℤ := (both p (unif Bool)).map fun x => if x.1 then (if x.2 then -1 else 1) else 0
/-- Draws the entries in order. `c i w` is the law of the next one when `i` more follow and the weight `w` is left. -/
def chain (c : ℕ → ℕ → PMF ℤ) : (n w : ℕ) → PMF (Fin n → ℤ)
  | 0, _ => pure Fin.elim0
  | n + 1, w => (c n w).bind fun a => (chain c n (if a = 0 then w else w - 1)).map (Fin.cons (α := fun _ => ℤ) a)
theorem statDist_chain {c c' : ℕ → ℕ → PMF ℤ} {ε : ℝ} (h : ∀ i w, statDist (c i w) (c' i w) ≤ ε) :
    ∀ n w, statDist (chain c n w) (chain c' n w) ≤ n * ε
  | 0, _ => by simp [chain]
  | n + 1, w => by
    refine (statDist_bind_le_add (ε := n * ε) _ _ fun a _ => (statDist_map ..).trans (statDist_chain h n _)).trans ?_
    have := h n w; push_cast; linarith

theorem under_true (K m : ℕ) [NeZero K] : under K m true = (min K m : ℕ) / K := by
  rw [under, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply,
    Fintype.card_subtype, Fintype.card_fin, ← Fin.card_filter_val_lt]
  congr 3; ext u; simp
theorem bool_sum (p : PMF Bool) : p true + p false = 1 := by
  have := p.tsum_coe; rwa [tsum_fintype, Fintype.sum_bool] at this
theorem statDist_bool (p p' : PMF Bool) : statDist p p' = |(p true).toReal - (p' true).toReal| := by
  have e (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
    have := congrArg ENNReal.toReal (bool_sum p)
    rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at this; linarith
  rw [statDist_eq_half_sum, Fintype.sum_bool, e, e, show ∀ a b : ℝ, 1 - a - (1 - b) = -(a - b) from fun a b => by ring, abs_neg]
  ring
theorem statDist_signed (p p' : PMF Bool) : statDist (signed p) (signed p') ≤ statDist p p' :=
  (statDist_map ..).trans ((statDist_both ..).trans (by simp))
/-- `⌊u (i + 1)/K⌋ < w` holds with chance within `1/K` of `w/(i + 1)`. -/
theorem statDist_under (K i w : ℕ) [NeZero K] : statDist (under K ((w * K + i) / (i + 1))) (under (i + 1) w) ≤ 1 / K := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  have hi : (0 : ℝ) < (i + 1 : ℕ) := by positivity
  rw [statDist_bool, under_true, under_true]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  rcases le_total w (i + 1) with h | h
  · have a : (w * K + i) / (i + 1) * (i + 1) ≤ w * K + i := Nat.div_mul_le_self ..
    have b : w * K + i < ((w * K + i) / (i + 1) + 1) * (i + 1) := by
      rw [mul_comm _ (i + 1)]; exact Nat.lt_mul_div_succ _ (by omega)
    have c : (w * K + i) / (i + 1) ≤ K := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith))
    rw [min_eq_right c, min_eq_right h]
    generalize (w * K + i) / (i + 1) = m at a b
    have a' : (m : ℝ) * (i + 1 : ℕ) ≤ w * K + (i + 1 : ℕ) := by exact_mod_cast a.trans (by omega)
    have b' : (w : ℝ) * K ≤ m * (i + 1 : ℕ) := by exact_mod_cast (by nlinarith : w * K ≤ m * (i + 1))
    rw [div_sub_div _ _ hK.ne' hi.ne', abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_div_iff₀ (by positivity) hK]
    nlinarith
  · have c : K ≤ (w * K + i) / (i + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    rw [min_eq_left c, min_eq_left h, div_self hK.ne', div_self hi.ne']; simp
theorem div_lt_iff_under {K : ℕ} (hK : 0 < K) (u i w : ℕ) : u * (i + 1) / K < w ↔ u < (w * K + i) / (i + 1) := by
  rw [Nat.div_lt_iff_lt_mul hK, Nat.lt_iff_add_one_le (m := u), Nat.le_div_iff_mul_le (by omega), add_mul]; omega

theorem signed_apply (p : PMF Bool) (a : ℤ) :
    signed p a * 2 = if a = 0 then p false * 2 else if a = -1 ∨ a = 1 then p true else 0 := by
  have h : ∀ x : ℝ≥0∞, x * 2⁻¹ * 2 = x := fun x => by rw [mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  rw [← mean_ind_eq]
  simp only [signed, both, mean_map, mean_bind]
  simp only [mean, tsum_fintype, Fintype.sum_bool, unif_apply, Fintype.card_bool, ind, if_true, Bool.false_eq_true, if_false]
  by_cases h0 : a = 0
  · subst h0; simp [ENNReal.inv_two_add_inv_two]
  by_cases h1 : a = -1
  · subst h1; simp [h]
  by_cases h2 : a = 1
  · subst h2; simp [h]
  simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
theorem under_true_mul (i w : ℕ) (h : w ≤ i + 1) : under (i + 1) w true * (i + 1 : ℕ) = w := by
  rw [under_true, min_eq_right h, ENNReal.div_mul_cancel (by simp) (by simp)]
theorem under_false_mul (i w : ℕ) (h : w ≤ i + 1) : under (i + 1) w false * (i + 1 : ℕ) = (i + 1 - w : ℕ) := by
  have := congrArg (· * ((i + 1 : ℕ) : ℝ≥0∞)) (bool_sum (under (i + 1) w))
  simp only [add_mul, under_true_mul i w h, one_mul] at this
  refine (ENNReal.add_right_inj (ENNReal.natCast_ne_top w)).1 (this.trans ?_)
  rw [← Nat.cast_add, Nat.add_sub_cancel' h]

/-- A ternary vector of weight `w`. -/
def Fits {n : ℕ} (w : ℕ) (v : Fin n → ℤ) : Prop := #{i | v i ≠ 0} = w ∧ ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1
theorem card_cons {n : ℕ} (a : ℤ) (v : Fin n → ℤ) :
    #{i | Fin.cons (α := fun _ => ℤ) a v i ≠ 0} = (if a = 0 then 0 else 1) + #{i | v i ≠ 0} := by
  simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ne_eq, ite_not]
theorem fits_cons {n w : ℕ} (a : ℤ) (v : Fin n → ℤ) : Fits w (Fin.cons (α := fun _ => ℤ) a v) ↔
    (if a = 0 then 0 else 1) + #{i | v i ≠ 0} = w ∧ (a = -1 ∨ a = 0 ∨ a = 1) ∧ ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1 := by
  rw [Fits, card_cons, Fin.forall_fin_succ]; rfl
theorem chain_cons (c : ℕ → ℕ → PMF ℤ) (n w : ℕ) (a : ℤ) (v : Fin n → ℤ) :
    chain c (n + 1) w (Fin.cons a v) = c n w a * chain c n (if a = 0 then w else w - 1) v := by
  rw [chain, PMF.bind_apply, tsum_eq_single a fun b hb => ?_]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single v fun u hu => ?_, if_pos rfl]
    exact if_neg fun e => hu (Fin.cons_right_injective (α := fun _ => ℤ) a e).symm
  · rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun u => ?_, mul_zero]
    exact if_neg fun e => hb (congrFun e 0).symm
theorem chain_apply : ∀ (n w : ℕ), w ≤ n → ∀ v : Fin n → ℤ,
    chain (fun i w => signed (under (i + 1) w)) n w v * (n.choose w * 2 ^ w : ℕ) = ind (Fits w v)
  | 0, w, h, v => by
    obtain rfl : w = 0 := by omega
    rw [ind_pos ⟨by simp, fun i => i.elim0⟩, Subsingleton.elim v Fin.elim0]
    simp [chain, pure]
  | n + 1, w, h, v => by
    rw [← Fin.cons_self_tail v]
    generalize v 0 = a; generalize Fin.tail v = u
    refine (ENNReal.mul_left_inj (c := 2 * (n + 1 : ℕ)) (by simp) (ENNReal.mul_ne_top (by simp) (by simp))).1 ?_
    have le : #{i | u i ≠ 0} ≤ n := by simpa using card_le_univ (s := {i | u i ≠ 0})
    rw [chain_cons, show ∀ a b c d : ℝ≥0∞, a * b * c * (2 * d) = a * 2 * d * b * c from fun _ _ _ _ => by ring, signed_apply,
      fits_cons]
    by_cases h0 : a = 0
    · simp only [if_pos h0]
      rw [mul_right_comm _ 2, under_false_mul n w h]
      rcases h.eq_or_lt with rfl | h
      · rw [ind_neg fun f => by omega]; simp
      · rw [ind_congr (p' := Fits w u) (by simp [Fits, h0]), ← chain_apply n w (by omega) u]
        have := congrArg (Nat.cast (R := ℝ≥0∞)) (Nat.choose_mul_succ_eq n w)
        simp only [Nat.cast_mul] at this ⊢
        generalize chain _ n w u = x
        calc _ = x * (((n + 1).choose w : ℝ≥0∞) * (n + 1 - w : ℕ)) * (2 ^ w : ℕ) * 2 := by ring
          _ = _ := by rw [← this]; ring
    · simp only [if_neg h0]
      by_cases h1 : a = -1 ∨ a = 1
      · rw [if_pos h1, under_true_mul n w h]
        obtain _ | w := w
        · rw [ind_neg fun f => by omega]; simp
        · rw [ind_congr (p' := Fits w u) ⟨fun f => ⟨by omega, f.2.2⟩, fun f => ⟨by rw [f.1, add_comm], by omega, f.2⟩⟩,
            ← chain_apply n w (by omega) u, Nat.add_sub_cancel]
          have := congrArg (Nat.cast (R := ℝ≥0∞)) (Nat.add_one_mul_choose_eq n w)
          simp only [Nat.cast_mul, pow_succ, Nat.cast_ofNat] at this ⊢
          generalize chain _ n w u = x
          calc _ = x * (((n + 1).choose (w + 1) : ℝ≥0∞) * (w + 1 : ℕ)) * (2 ^ w : ℕ) * 2 := by ring
            _ = _ := by rw [← this]; ring
      · rw [if_neg h1, ind_neg fun f => by omega]; simp

theorem tern_apply (a : ℤ) : tern a = 3⁻¹ * ind (a = -1 ∨ a = 0 ∨ a = 1) := by
  rw [← mean_ind_eq]
  change mean (PMF.map (fun v : Fin 3 => (-1 : ℤ) + v.val) (unif (Fin 3))) _ = _
  rw [mean_map]
  simp only [mean, tsum_fintype, Fin.sum_univ_three, unif_apply, Fintype.card_fin, ind]
  by_cases h0 : a = 0
  · subst h0; simp
  by_cases h1 : a = -1
  · subst h1; simp
  by_cases h2 : a = 1
  · subst h2; simp
  simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
theorem each_tern {n : ℕ} (v : Fin n → ℤ) : each n (fun _ => tern) v = 3⁻¹ ^ n * ind (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) := by
  rw [each_apply]
  simp only [tern_apply, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  by_cases h : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1
  · rw [ind_pos h]; exact prod_eq_one fun i _ => ind_pos (h i)
  · rw [ind_neg h]; obtain ⟨i, hi⟩ := not_forall.1 h; exact prod_eq_zero (mem_univ i) (ind_neg hi)
/-- Two laws with proportional masses are equal. -/
theorem eq_of_scaled {α : Type} {p p' : PMF α} {f : α → ℝ≥0∞} {k k' : ℝ≥0∞} (h : ∀ x, p x = k * f x) (h' : ∀ x, p' x = k' * f x) :
    p = p' := by
  have s := p.tsum_coe; have s' := p'.tsum_coe
  simp only [h, h', ENNReal.tsum_mul_left] at s s'
  obtain rfl : k = k' := (ENNReal.eq_inv_of_mul_eq_one_left s).trans (ENNReal.eq_inv_of_mul_eq_one_left s').symm
  exact PMF.ext fun x => (h x).trans (h' x).symm
/-- Choosing each entry nonzero with chance (weight left)/(entries left) gives the uniform law of weight `w`. -/
theorem chain_eq_weighted {n w : ℕ} (h : w ≤ n) : chain (fun i w => signed (under (i + 1) w)) n w = weighted n w := by
  have z : (each n fun _ => tern).toOuterMeasure {v | #{i | v i ≠ 0} = w} ≠ 0 := by
    obtain ⟨v, hv⟩ := (chain (fun i w => signed (under (i + 1) w)) n w).support_nonempty
    have f : Fits w v := by
      by_contra c
      have := chain_apply n w h v
      rw [ind_neg c, mul_eq_zero] at this
      exact this.elim hv (Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.choose_pos h) (by positivity)).ne')
    refine event_ne_zero_iff.2 ⟨v, f.1, ?_⟩
    rw [PMF.mem_support_iff, each_tern, ind_pos f.2]; simp
  refine eq_of_scaled (f := fun v => ind (Fits w v)) (k := ((n.choose w * 2 ^ w : ℕ) : ℝ≥0∞)⁻¹)
    (k' := 3⁻¹ ^ n * ((each n fun _ => tern).toOuterMeasure {v | #{i | v i ≠ 0} = w})⁻¹) (fun v => ?_) fun v => ?_
  · rw [← chain_apply n w h v, mul_left_comm, ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.choose_pos h) (by positivity)).ne') (ENNReal.natCast_ne_top _), mul_one]
  · rw [weighted, given_apply z, each_tern, Fits, ind_and]
    by_cases c : #{i | v i ≠ 0} = w
    · rw [if_pos c, ind_pos c]; ring
    · rw [if_neg c, ind_neg c]; ring
/-- The sampler that compares `⌊u (i + 1)/K⌋` with the weight left is within `n/K` of uniform. -/
theorem statDist_weighted (K : ℕ) [NeZero K] {n w : ℕ} (h : w ≤ n) :
    statDist (chain (fun i w => signed (under K ((w * K + i) / (i + 1)))) n w) (weighted n w) ≤ n / K := by
  rw [← chain_eq_weighted h, div_eq_mul_one_div]
  exact statDist_chain (fun i w => (statDist_signed ..).trans (statDist_under K i w)) n w
/-- A uniform number below `2 K` is a uniform number below `K` and a uniform low bit. -/
theorem unif_halves {N K : ℕ} [NeZero K] [Nonempty (Fin N)] (h : N = K * 2) :
    (unif (Fin N)).map Fin.val = (both (unif (Fin K)) (unif Bool)).map fun x => x.2.toNat + 2 * x.1.val := by
  subst h
  rw [both_unif, ← unif_map_equiv ((Equiv.prodCongr (.refl (Fin K)) finTwoEquiv.symm).trans finProdFinEquiv), PMF.map_comp]
  congr 1; funext ⟨a, b⟩; cases b <;> rfl
/-- The next entry, from the word `u`. -/
def pick (K i w u : ℕ) : ℤ := if u / 2 * (i + 1) / K < w then (-1) ^ u else 0
theorem pick_law {N K : ℕ} [NeZero K] [Nonempty (Fin N)] (h : N = K * 2) (i w : ℕ) :
    ((unif (Fin N)).map Fin.val).map (pick K i w) = signed (under K ((w * K + i) / (i + 1))) := by
  rw [unif_halves h, signed, under, ← PMF.map_id (unif Bool), ← both_map, PMF.map_id, PMF.map_comp, PMF.map_comp]
  congr 1; funext ⟨a, b⟩
  have : (b.toNat + 2 * a.val) / 2 = a.val := by cases b <;> simp <;> omega
  simp only [comp, pick, this, div_lt_iff_under (NeZero.pos K), id, decide_eq_true_eq, pow_add, pow_mul]
  cases b <;> simp
/-- All entries, from the words `u`. -/
def picks (K : ℕ) : (n w : ℕ) → (Fin n → ℕ) → Fin n → ℤ
  | 0, _, _ => Fin.elim0
  | n + 1, w, u => Fin.cons (α := fun _ => ℤ) (pick K n w (u 0)) (picks K n (if pick K n w (u 0) = 0 then w else w - 1) (Fin.tail u))
theorem picks_law (K : ℕ) (p : PMF ℕ) : ∀ n w, (each n fun _ => p).map (picks K n w) = chain (fun i w => p.map (pick K i w)) n w
  | 0, _ => PMF.pure_map ..
  | n + 1, w => ext_mean fun g => by
    simp only [chain, each_cons, mean_map, mean_bind, ← picks_law K p n, picks, Fin.cons_zero, Fin.tail_cons]
theorem statDist_picks {N K : ℕ} [NeZero K] [Nonempty (Fin N)] (e : N = K * 2) {n w : ℕ} (h : w ≤ n) :
    statDist ((each n fun _ => (unif (Fin N)).map Fin.val).map (picks K n w)) (weighted n w) ≤ n / K := by
  simp only [picks_law, pick_law e]
  exact statDist_weighted K h
end Vrf.Streams
