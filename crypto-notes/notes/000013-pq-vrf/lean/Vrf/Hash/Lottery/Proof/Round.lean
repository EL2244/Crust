import Vrf.Hash.Bias.Proof.Chance
import Vrf.Hash.Lottery.Proof.Gap
/-! # The law of a gap, and the chance of a win -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook Vrf.Hash.Bias MeasureTheory
variable {α : Type}
theorem pr_split (p : PMF α) (E F : α → Prop) : pr p E = pr p (fun a => E a ∧ F a) + pr p fun a => E a ∧ ¬ F a := by
  rw [pr_mean, pr_mean, pr_mean, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← mean_add]
  congr 2; funext a; by_cases E a <;> by_cases F a <;> simp [ind, *]
theorem pr_congr (p : PMF α) {E F : α → Prop} (h : ∀ a, E a ↔ F a) : pr p E = pr p F := by
  rw [show E = F from funext fun a => propext (h a)]
theorem pr_step (p : PMF ℕ) (j : ℕ) : pr p (j ≤ ·) = pr p (j + 1 ≤ ·) + pr p (· = j) := by
  rw [pr_split p _ (j + 1 ≤ ·)]
  congr 1 <;> exact pr_congr _ fun a => by omega
theorem pr_point (p : PMF α) (a : α) : pr p (· = a) = (p a).toReal := by rw [pr_mean, mean_ind_eq]
theorem pr_true (p : PMF α) : pr p (fun _ => True) = 1 := by simp [pr_mean]
theorem pr_fin (n c : ℕ) [NeZero n] (h : c ≤ n) : pr (unif (Fin n)) (·.val < c) = c / n := by
  rw [pr_mean, mean_unif]
  have : ∑ a : Fin n, ind (a.val < c) = c := by
    have := Fin.card_filter_val_lt (n := n) (m := c)
    rw [min_eq_right h] at this
    refine Eq.trans ?_ (congrArg Nat.cast this)
    rw [Finset.card_filter]; push_cast; exact Finset.sum_congr rfl fun a _ => by simp [ind]
  rw [this]; simp
/-- A hash is a uniform number below 2^256. -/
theorem pr_val (c : ℕ) (h : c ≤ 2 ^ 256) : pr (unif Node) (val · < c) = c / 2 ^ 256 := by
  let e : Node ≃ Fin (256 ^ 32) := (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv
  have := pr_fin (256 ^ 32) c (h.trans (by norm_num))
  rw [← unif_map_equiv e, pr_map] at this
  rw [show ((2 : ℝ) ^ 256) = (256 ^ 32 : ℕ) by norm_num, ← this]
  exact pr_congr _ fun y => by rw [Terms.val_eq]; rfl
theorem pr_val_real {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ≤ pr (unif Node) (fun y => (val y : ℝ) < x * 2 ^ 256) ∧ pr (unif Node) (fun y => (val y : ℝ) < x * 2 ^ 256) ≤ x + 1 / 2 ^ 256 := by
  have N : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [pr_congr _ (F := (val · < ⌈x * 2 ^ 256⌉₊)) fun y => Nat.lt_ceil.symm,
    pr_val _ (Nat.ceil_le.2 (by rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith)), le_div_iff₀ N, div_le_iff₀ N, add_mul, one_div_mul_cancel N.ne']
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
theorem tails (p p' : PMF ℕ) (k : ℕ) (D : ℝ) (h : ∀ j ≤ k, |pr p (j ≤ ·) - pr p' (j ≤ ·)| ≤ D) :
    statDist (p.map (min · k)) (p'.map (min · k)) ≤ (k + 1) * D := by
  let f (g : ℕ) : Fin (k + 1) := ⟨min g k, by omega⟩
  have e (p : PMF ℕ) : p.map (min · k) = (p.map f).map Fin.val := by rw [PMF.map_comp]; rfl
  have m (p : PMF ℕ) (x : Fin (k + 1)) : (p.map f x).toReal = pr p (x.val ≤ ·) - if x.val < k then pr p (x.val + 1 ≤ ·) else 0 := by
    rw [← pr_point, pr_map]
    split_ifs with c
    · rw [pr_step, add_sub_cancel_left]
      exact pr_congr _ fun a => by simp only [f, Fin.ext_iff]; omega
    · rw [sub_zero]; exact pr_congr _ fun a => by have := x.2; simp only [f, Fin.ext_iff]; omega
  rw [e, e, statDist_map_injective _ _ Fin.val_injective, statDist_eq_half_sum, div_le_iff₀ two_pos]
  refine (Finset.sum_le_card_nsmul _ _ (D * 2) fun x _ => ?_).trans (by simp; ring_nf; rfl)
  have a := abs_le.1 (h x (by omega))
  rw [m, m, abs_le]
  split_ifs with c
  · have b := abs_le.1 (h (x + 1) c); constructor <;> linarith
  · constructor <;> linarith
namespace Terms
variable (T : Terms)
theorem geometric_apply (g : ℕ) : T.geometric g = .ofReal (T.q ^ g * T.cap.real) := by
  have := T.p_pos; have := T.q_pos
  rw [geometric, PMF.normalize_apply, ENNReal.tsum_geometric, inv_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by exact T.q_pos.le)]
  simp [q]
theorem geometric_tail (j : ℕ) : pr T.geometric (j ≤ ·) = T.q ^ j := by
  induction j with
  | zero => simpa using pr_true _
  | succ j ih =>
    have := T.p_pos; have := T.q_pos
    rw [pr_step, pr_point, geometric_apply, ENNReal.toReal_ofReal (by positivity)] at ih
    rw [pow_succ, q] at *; linarith
theorem gap_tail (j : ℕ) (hj : j ≤ T.epoch) :
    |pr ((unif Node).map T.gap) (j ≤ ·) - pr T.geometric (j ≤ ·)| ≤ 4 * T.epoch / 2 ^ 256 := by
  have N : (0 : ℝ) < 2 ^ 256 := by positivity
  have E : (1 : ℝ) ≤ T.epoch := by exact_mod_cast T.epoch_pos
  rw [geometric_tail, pr_map]
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · simp [pr_true]; positivity
  obtain ⟨a0, a1⟩ := T.q_pow j
  have up := (pr_mono (unif Node) fun y => T.gap_ge j0).trans (pr_val_real a0 a1).2
  have D : 1 / 2 ^ 256 ≤ 4 * (T.epoch : ℝ) / 2 ^ 256 := by gcongr; linarith
  rw [abs_le]; refine ⟨?_, by linarith⟩
  by_cases c : T.q ^ j ≤ 4 * T.epoch / 2 ^ 256
  · linarith [pr_pos (unif Node) fun y => j ≤ T.gap y]
  · have := (pr_val_real (x := T.q ^ j - 4 * T.epoch / 2 ^ 256) (by linarith) (by linarith [show (0 : ℝ) < 1 / 2 ^ 256 by positivity])).1.trans
      (pr_mono (unif Node) (E' := fun y => j ≤ T.gap y) fun y hy => not_lt.1 fun l => by
        have := T.gap_lt hj l
        rw [sub_mul, div_mul_cancel₀ _ N.ne'] at hy; linarith)
    linarith
theorem gap_close (k : ℕ) (hk : k ≤ T.epoch) :
    statDist ((unif Node).map fun y => min (T.gap y) k) (T.geometric.map (min · k)) ≤ T.slip := by
  have := tails ((unif Node).map T.gap) T.geometric k _ fun j hj => T.gap_tail j (hj.trans hk)
  rw [PMF.map_comp] at this
  refine this.trans ?_
  have : (k : ℝ) ≤ T.epoch := by exact_mod_cast hk
  rw [slip, mul_comm, div_mul_eq_mul_div]; gcongr
theorem slip_nonneg : 0 ≤ T.slip := by unfold slip; positivity
theorem allows_iff (r : Rate) : T.allows r ↔ r.real ≤ T.cap.real := by
  have : (0 : ℝ) < r.den := by exact_mod_cast r.ok.2.1
  rw [allows, decide_eq_true_iff, Rate.real, Rate.real, div_le_div_iff₀ this T.den_pos]; norm_cast
theorem admits_iff (r : Rate) (y : Node) : T.admits r y ↔ (val y : ℝ) < r.real / T.cap.real * 2 ^ 256 := by
  have : (0 : ℝ) < r.den := by exact_mod_cast r.ok.2.1
  have := T.den_pos
  have : (0 : ℝ) < T.cap.num := by exact_mod_cast T.inside.1
  rw [admits, decide_eq_true_iff, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.cast_lt (α := ℝ), Rate.real, Rate.real,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (r.num : ℝ) / r.den / (T.cap.num / T.cap.den) * 2 ^ 256 = r.num * T.cap.den * 2 ^ 256 / (T.cap.num * r.den) by field_simp,
    lt_div_iff₀ (by positivity)]
/-- The mean over a trial. -/
theorem mean_trial (φ : Option Node → ENNReal) :
    mean T.trial φ = .ofReal T.cap.real * mean (unif Node) (fun y => φ (some y)) + .ofReal T.q * φ none := by
  have a := pr_fin T.cap.den T.cap.num T.cap.ok.1
  have b := pr_split (unif (Fin T.cap.den)) (fun _ => True) (·.val < T.cap.num)
  simp only [true_and, pr_true, a] at b
  have a' : mean (unif (Fin T.cap.den)) (fun i => ind (i.val < T.cap.num)) = .ofReal T.cap.real := by
    rw [Rate.real, ← a, pr_mean, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  have b' : mean (unif (Fin T.cap.den)) (fun i => ind (¬ i.val < T.cap.num)) = .ofReal T.q := by
    rw [q, Rate.real, show 1 - (T.cap.num : ℝ) / T.cap.den = _ from sub_eq_of_eq_add' b, pr_mean, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  rw [← a', ← b', ← mean_mul_const, ← mean_mul_const, ← mean_add, trial, mean_bind']
  congr 1; funext i; by_cases c : i.val < T.cap.num <;> simp [ind, c]
end Terms
theorem rounding : Rounding := fun T => ⟨T.gap_close, fun h => by
  have : (T.epoch : ℝ) ≤ 2 ^ 26 := by exact_mod_cast h
  calc T.slip ≤ 4 * 2 ^ 26 * (2 ^ 26 + 1) / 2 ^ 256 := by unfold Terms.slip; gcongr
    _ < _ := by norm_num, T.gapQuick_eq⟩
theorem realGap : RealGap := fun T g => ⟨T.geometric_apply g, by
  have q0 := T.q_pos; have q1 := T.q_lt
  have l : Real.log T.q < 0 := Real.log_neg q0 q1
  have key (u : ℝ) (hu : 0 < u) (j : ℕ) : (j : ℝ) ≤ Real.log u / Real.log T.q ↔ u ≤ T.q ^ j := by
    rw [le_div_iff_of_neg l, ← Real.log_pow, Real.log_le_log_iff hu (by positivity)]
  have : {u ∈ Set.Ioo (0 : ℝ) 1 | ⌊Real.log u / Real.log (1 - T.cap.real)⌋₊ = g} = Set.Ioc (T.q ^ (g + 1)) (T.q ^ g) \ {1} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
    have fl (h0 : 0 < u) (h1 : u < 1) : ⌊Real.log u / Real.log T.q⌋₊ = g ↔ T.q ^ (g + 1) < u ∧ u ≤ T.q ^ g := by
      rw [Nat.floor_eq_iff (div_nonneg_of_nonpos (Real.log_neg h0 h1).le l.le), key u h0, ← not_le (a := u), ← key u h0 (g + 1), not_le]
      push_cast; exact and_comm
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩; exact ⟨(fl h0 h1).1 h, h1.ne⟩
    · rintro ⟨h, h1⟩
      have h0 : 0 < u := (pow_pos q0 _).trans h.1
      have h1 : u < 1 := lt_of_le_of_ne (h.2.trans (T.q_pow g).2) h1
      exact ⟨⟨h0, h1⟩, (fl h0 h1).2 h⟩
  rw [this, measure_sdiff_null (by simp), Real.volume_Ioc, T.geometric_apply]
  congr 1; rw [pow_succ, Terms.q]; ring⟩
theorem wins : Wins := fun T r => ⟨T.allows_iff r, fun y => by
  have := T.p_pos
  rw [T.admits_iff, ← div_lt_iff₀ (by positivity), lt_div_iff₀ this, mul_comm], fun h => by
  have p := T.p_pos; have q := T.q_pos
  have r0 : 0 ≤ r.real := by unfold Rate.real; positivity
  obtain ⟨a, b⟩ := pr_val_real (x := r.real / T.cap.real) (by positivity) ((div_le_one p).2 ((T.allows_iff r).1 h))
  have e : pr T.trial (fun v => ∃ y ∈ v, T.admits r y) =
      T.cap.real * pr (unif Node) fun y => (val y : ℝ) < r.real / T.cap.real * 2 ^ 256 := by
    rw [pr_mean, T.mean_trial, pr_mean]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, ind_false, mul_zero,
      add_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.le, T.admits_iff]
  dsimp only; rw [e]
  rw [div_le_iff₀' p] at a
  refine ⟨a, (mul_le_mul_of_nonneg_left b p.le).trans ?_⟩
  rw [mul_add, mul_div_cancel₀ _ p.ne', zpow_neg, one_div]
  gcongr
  exact mul_le_of_le_one_left (by positivity) (by unfold Terms.q at q; linarith) |>.trans (by norm_num)⟩
end Vrf.Hash.Lottery
