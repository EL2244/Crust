import NearestPlaneDecoder
/-! Lemma 6: the multiplier is unique, the hypotheses hold at the prototype's a, C and K, and a small denominator escapes. -/
open Finset Real Classical Matrix
namespace QaryPoisson

theorem window_unique (C : ℕ) (hC : 0 < C) (a x : ℝ) (ha : a < 1 / 2) (u u' : ℤ)
    (h : |x - u / C| ≤ a / C) (h' : |x - u' / C| ≤ a / C) : u = u' := by
  have c : (0 : ℝ) < C := by exact_mod_cast hC
  have e : ∀ v : ℤ, |x - v / C| ≤ a / C → |x * C - v| ≤ a := fun v hv => by
    rw [le_div_iff₀ c, ← abs_of_pos c, ← abs_mul, abs_of_pos c] at hv
    convert hv using 2; field_simp
  have := abs_le.1 (e u h); have := abs_le.1 (e u' h')
  have : |((u - u' : ℤ) : ℝ)| < 1 := by push_cast; rw [abs_lt]; constructor <;> linarith
  have : |u - u'| < 1 := by exact_mod_cast this
  have := Int.abs_lt_one_iff.1 this; omega

/-- Dimension 1, Λ = qZ with q = 2^148, and a probe of width 2^30. -/
abbrev q0 : ℕ := 2 ^ 148
instance : NeZero q0 := ⟨by norm_num⟩
def r0 : Matrix (Fin 1) (Fin 1) ℝ := !![2 ^ 30]
theorem nrm0 (v : Fin 1 → ℤ) : ‖emb r0 q0 v‖ = 2 ^ 30 * |(v 0 : ℝ) / q0| := by
  have := nrm r0 q0 v
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), this, mul_pow, sq_abs]
  simp [r0, mulVec, dotProduct, mul_pow]
theorem mem0 (v : EuclideanSpace ℝ (Fin 1)) (h : v ∈ Lam r0 q0 ⊥) : ∃ n : ℤ, v = emb r0 q0 fun _ => q0 * n := by
  obtain ⟨w, hw, rfl⟩ := h
  have : ((w 0 : ℤ) : ZMod q0) = 0 := congrFun (AddSubgroup.mem_bot.1 hw) 0
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  exact ⟨n, congrArg _ (funext fun i => by rw [Subsingleton.elim i 0, hn])⟩
theorem nrm1 (n : ℤ) : ‖emb r0 q0 fun _ => q0 * n‖ = 2 ^ 30 * |(n : ℝ)| := by
  rw [nrm0, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne q0))]
theorem short0 : ∀ v ∈ Lam r0 q0 ⊥, ‖v‖ < 2 ^ 30 → v = 0 := by
  intro v hv h
  obtain ⟨n, rfl⟩ := mem0 v hv
  rw [nrm1] at h
  have : |(n : ℝ)| < 1 := by linarith
  have : |n| < 1 := by exact_mod_cast this
  rw [Int.abs_lt_one_iff.1 this]; exact map_zero (emb r0 q0)
theorem tail0 : (∑' v : Lam r0 q0 ⊥, if v = 0 then 0 else exp (-π * ‖v.1‖ ^ 2 / 4)) ≤ 1 / 2 ^ 50 := by
  choose n hn using fun v : Lam r0 q0 ⊥ => mem0 v.1 v.2
  have inj : Function.Injective n := fun v w e => Subtype.ext (by rw [hn v, hn w, e])
  have su : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 := summable_one_div_int_pow.2 (by norm_num)
  have to4 : ∑' k : ℤ, 1 / (k : ℝ) ^ 2 ≤ 6 := by
    rw [Summable.tsum_of_nat_of_neg (by simpa using hasSum_zeta_two.summable) (by simpa using hasSum_zeta_two.summable)]
    have := hasSum_zeta_two.tsum_eq
    simp only [Int.cast_natCast, Int.cast_neg, neg_sq, this]
    nlinarith [pi_le_four, pi_pos]
  have le : ∀ v : Lam r0 q0 ⊥, (if v = 0 then 0 else exp (-π * ‖v.1‖ ^ 2 / 4)) ≤ 1 / 2 ^ 58 * (1 / (n v : ℝ) ^ 2) := fun v => by
    split_ifs with h
    · positivity
    · have n0 : (n v : ℝ) ≠ 0 := fun e => h (Subtype.ext (by
        rw [hn v, show n v = 0 by exact_mod_cast e]; exact map_zero (emb r0 q0)))
      have p : 0 < (n v : ℝ) ^ 2 := by positivity
      rw [hn v, nrm1, mul_pow, sq_abs, show -π * ((2 ^ 30) ^ 2 * (n v : ℝ) ^ 2) / 4 = -(π * 2 ^ 58 * (n v) ^ 2) by ring,
        exp_neg, one_div_mul_one_div, one_div]
      refine inv_anti₀ (by positivity) (le_trans ?_ (add_one_le_exp _))
      nlinarith [pi_gt_three]
  refine tsum_le_of_sum_le' (by positivity) fun s => (sum_le_sum fun v _ => le v).trans ?_
  rw [← mul_sum, ← sum_image (f := fun k : ℤ => 1 / (k : ℝ) ^ 2) inj.injOn]
  have := (su.sum_le_tsum (s.image n) fun _ _ => by positivity).trans to4
  linarith
theorem far0 (δ k : ℕ) (Y : ℤ) (hY : Y * 2 ^ k = q0) (hk : k ≤ 30) (h : ¬ (2 ^ k : ℤ) ∣ δ) :
    1 ≤ ProbeExtraction.rho (Lam r0 q0 ⊥) (δ • emb r0 q0 fun _ => Y) := by
  refine (Metric.le_infDist ⟨0, zero_mem _⟩).2 fun v hv => ?_
  obtain ⟨n, rfl⟩ := mem0 v hv
  rw [dist_eq_norm, ← map_nsmul, ← map_sub, nrm0]
  have y : (Y : ℝ) * 2 ^ k = q0 := by
    have := congrArg (Int.cast : ℤ → ℝ) hY
    rwa [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at this
  have y0 : (Y : ℝ) ≠ 0 := fun e => by rw [e] at y; norm_num at y
  have : (((δ • (fun _ => Y) - (fun _ => (q0 : ℤ) * n) : Fin 1 → ℤ) 0 : ℤ) : ℝ) / q0 = ((δ - 2 ^ k * n : ℤ) : ℝ) / 2 ^ k := by
    show (((δ • Y - (q0 : ℤ) * n : ℤ)) : ℝ) / q0 = _
    rw [nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← y]; push_cast; field_simp
  rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ |((δ - 2 ^ k * n : ℤ) : ℝ)| := by
    have := Int.one_le_abs (z := δ - 2 ^ k * n) fun e => h ⟨n, sub_eq_zero.1 e⟩
    exact_mod_cast this
  have : (2 : ℝ) ^ k ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) hk
  nlinarith

/-- Lemma 6 at C = 262139, a = 16 / C and K = 2^23, for y = q / 2^17. -/
theorem probe_at_prototype : 0.394 * (16 / 262139 : ℝ) ≤ (∑' ψ, wt r0 q0 ⊥ ψ * if ∃ u : ℤ, ¬ ((262139 : ℕ) : ℤ) ∣ u ∧
    |((((∑ i, ψ i * 2 ^ 131 : ℤ) : ZMod q0).val : ℤ) : ℝ) / q0 - u / (262139 : ℕ)| ≤ 16 / 262139 / (262139 : ℕ) then 1 else 0) /
      ∑' ψ, wt r0 q0 ⊥ ψ := by
  refine probe_bound_gen r0 q0 ⊥ (by simp [r0]) (fun _ => 2 ^ 131) 262139 (2 ^ 23) (16 / 262139) 3 (2 ^ 30) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num) short0 (by norm_num) fun δ d1 d2 => le_trans (by norm_num) (far0 δ 17 _ (by norm_num) (by norm_num) ?_)
  · have a : exp (-π * 3 ^ 2) ≤ exp (-1) ^ 27 := by rw [← exp_nat_mul]; exact exp_le_exp.2 (by push_cast; nlinarith [pi_gt_three])
    have b : exp (-1) ^ 27 ≤ (1 / 2 : ℝ) ^ 27 := pow_le_pow_left₀ (exp_pos _).le (by
      rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])) _
    have := tail0
    norm_num at *; linarith
  · intro d
    have := Int.le_of_dvd (by omega) d
    have : (2 : ℝ) ^ 17 ≤ δ := by exact_mod_cast this
    norm_num at d2; linarith

/-- For y = q / 2 the vector itself is far from the lattice, yet the phase never lands in a nonzero window.
So the hypothesis is needed for δ = 2 as well. -/
theorem half_escapes : 1 ≤ ProbeExtraction.rho (Lam r0 q0 ⊥) (1 • emb r0 q0 fun _ => 2 ^ 147) ∧ ∀ ψ : Fin 1 → ℤ, ¬ ∃ u : ℤ, ¬ ((262139 : ℕ) : ℤ) ∣ u ∧
    |((((∑ i, ψ i * 2 ^ 147 : ℤ) : ZMod q0).val : ℤ) : ℝ) / q0 - u / (262139 : ℕ)| ≤ 16 / 262139 / (262139 : ℕ) := by
  refine ⟨far0 1 1 _ (by norm_num) (by norm_num) (by norm_num), fun ψ ⟨u, h1, h2⟩ => ?_⟩
  rw [ZMod.val_intCast, Fin.sum_univ_one, show ((q0 : ℕ) : ℤ) = 2 * 2 ^ 147 by norm_num, show ψ 0 * 2 ^ 147 % (2 * 2 ^ 147) = ψ 0 % 2 * 2 ^ 147 by omega] at h2
  rw [abs_le] at h2
  rcases Int.emod_two_eq_zero_or_one (ψ 0) with e | e <;> rw [e] at h2 <;> norm_num at h2 h1
  · have a : (u : ℝ) < 1 := by linarith [h2.1]
    have b : (-1 : ℝ) < u := by linarith [h2.2]
    have : u < 1 := by exact_mod_cast a
    have : -1 < u := by exact_mod_cast b
    omega
  · have a : (u : ℝ) < 131070 := by linarith [h2.1]
    have b : (131069 : ℝ) < u := by linarith [h2.2]
    have : u < 131070 := by exact_mod_cast a
    have : 131069 < u := by exact_mod_cast b
    omega
end QaryPoisson
#print axioms QaryPoisson.window_unique
#print axioms QaryPoisson.probe_at_prototype
#print axioms QaryPoisson.half_escapes
