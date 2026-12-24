import Common.Tools.StatDistBind
import Common.Laws
import Quantum.Proof.ReprogramGlueReal
/-! # Subset sums are a universal hash, and a law with a given first part -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Finset Function
open scoped ENNReal
variable {G Y W : Type} {m : ℕ}

/-- The sum of the members of `t` that `s` selects. -/
def subsum [AddCommMonoid G] (t : Fin m → G) (s : Fin m → Bool) : G := ∑ n, if s n then t n else 0
section
variable [AddCommGroup G] [Fintype G]
omit [Fintype G] in
theorem subsum_update (t : Fin m → G) (s : Fin m → Bool) (i : Fin m) (a : G) :
    subsum (update t i a) s = (if s i then a else 0) + ∑ n ∈ univ \ {i}, if s n then t n else 0 := by
  rw [subsum, ← sum_update_of_mem (mem_univ i)]
  exact sum_congr rfl fun n _ => by by_cases h : n = i <;> simp [h]
theorem universal {s s' : Fin m → Bool} (h : s ≠ s') :
    mean (unif (Fin m → G)) (fun t => ind (subsum t s = subsum t s')) ≤ (Fintype.card G : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi⟩ := ne_iff.1 h
  rw [unif_pi, mean_each_update _ i, mean_comm]
  refine mean_le _ fun t _ => ?_
  simp only [subsum_update]
  refine (mean_unif_set {a | _ + _ = _ + _} 1 (Set.encard_le_one_iff.2 fun a b ha hb => ?_)).trans (by simp)
  simp only [Set.mem_ofPred_eq] at ha hb
  cases e : s i <;> cases e' : s' i <;> simp only [e, e', ne_eq, not_true, if_true, Bool.false_eq_true, if_false, zero_add] at *
  · exact add_right_cancel (ha.symm.trans hb)
  · exact add_right_cancel (ha.trans hb.symm)
omit [AddCommGroup G] in
theorem dist_le_collision [Nonempty G] (p : PMF G) {l : ℝ} (hl : 0 < l) : excess p (unif G) + .ofReal (1 / (4 * l * Fintype.card G)) ≤
    .ofReal (1 / (4 * l)) * mean p (fun a => mean p fun b => ind (b = a)) + .ofReal (Fintype.card G * l / 4) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have e : mean p (fun a => mean p fun b => ind (b = a)) = .ofReal (∑ a, (p a).toReal ^ 2) := by
    simp only [mean_ind_eq]
    rw [mean, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact sum_congr rfl fun a _ => by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top a), sq]
  have one : ∑ a, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, ← tsum_fintype (L := .unconditional _), p.tsum_coe, ENNReal.toReal_one]
  have s0 := statDist_nonneg p (unif G)
  rw [e, ← ofReal_statDist]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [statDist_eq_half_sum]
  simp only [unif_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  set N : ℝ := (Fintype.card G : ℝ)
  have each (a : G) : |(p a).toReal - N⁻¹| ≤ 1 / (2 * l) * ((p a).toReal ^ 2 - 2 * N⁻¹ * (p a).toReal + N⁻¹ ^ 2) + l / 2 := by
    have : (p a).toReal ^ 2 - 2 * N⁻¹ * (p a).toReal + N⁻¹ ^ 2 = |(p a).toReal - N⁻¹| ^ 2 := by rw [sq_abs]; ring
    rw [this]
    set x := |(p a).toReal - N⁻¹|
    have : 0 ≤ (x - l) ^ 2 / (2 * l) := by positivity
    have e : (x - l) ^ 2 / (2 * l) = 1 / (2 * l) * x ^ 2 + l / 2 - x := by field_simp; ring
    linarith
  have := sum_le_sum fun a (_ : a ∈ univ) => each a
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, one, sum_const, card_univ, nsmul_eq_mul] at this
  refine (add_le_add_left (div_le_div_of_nonneg_right this two_pos.le) _).trans (le_of_eq ?_)
  change (1 / (2 * l) * (_ - _ + N * _) + N * _) / 2 + _ = _
  field_simp; ring
/-- The leftover hash lemma for subset sums. -/
theorem leftover_hash : mean (unif (Fin m → G)) (fun t => excess ((unif (Fin m → Bool)).map (subsum t)) (unif G)) ≤
    .ofReal (√(Fintype.card G / 2 ^ m) / 2) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have cp : mean (unif (Fin m → G)) (fun t => mean (unif (Fin m → Bool)) fun s => mean (unif (Fin m → Bool)) fun s' =>
      ind (subsum t s' = subsum t s)) ≤ .ofReal (1 / 2 ^ m) + .ofReal (1 / Fintype.card G) := by
    rw [mean_comm]
    refine mean_le _ fun s _ => ?_
    rw [mean_comm]
    refine (mean_le_add_bad _ (g' := fun _ => (Fintype.card G : ℝ≥0∞)⁻¹) (B := (· = s)) (fun _ => mean_ind_le_one _ _)
      fun s' _ h => universal h).trans (le_of_eq ?_)
    rw [mean_const, mean_ind_eq, unif_apply, add_comm, one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_inv_of_pos hN]
    simp
  have top := mean_ne_top (unif (Fin m → G)) fun t => excess_le_one ((unif (Fin m → Bool)).map (subsum t)) (unif G)
  rw [← ENNReal.ofReal_toReal top]
  refine ENNReal.ofReal_le_ofReal ((Quantum.Reset.le_of_all_t (u := Fintype.card G / 4) (v := 1 / 2 ^ m / 4) (by positivity) (by positivity)
    fun l hl => ?_).trans (le_of_eq ?_))
  · have := mean_mono (unif (Fin m → G)) fun t _ => dist_le_collision ((unif (Fin m → Bool)).map (subsum t)) hl
    simp only [mean_add, mean_const, mean_mul, mean_map] at this
    replace := this.trans (add_le_add_left (mul_le_mul_right cp _) _)
    rw [← ENNReal.ofReal_toReal top] at this
    have nn := ENNReal.toReal_nonneg (a := mean (unif (Fin m → G)) fun t => excess ((unif (Fin m → Bool)).map (subsum t)) (unif G))
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at this
    have e : 1 / (4 * l) * (1 / 2 ^ m + 1 / Fintype.card G) = 1 / 2 ^ m / 4 / l + 1 / (4 * l * Fintype.card G) := by field_simp
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this]
  · rw [show (Fintype.card G : ℝ) / 4 * (1 / 2 ^ m / 4) = Fintype.card G / 2 ^ m / 4 ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
end

/-- A law on pairs moves to one with the first part `u`, where new pairs have the form `(y, v y)`. -/
theorem with_first [Fintype Y] [Fintype W] (p : PMF (Y × W)) (u : PMF Y) (v : Y → W) : ∃ p' : PMF (Y × W),
    p'.map Prod.fst = u ∧ (∀ z ∈ p'.support, z ∈ p.support ∨ z.2 = v z.1) ∧ excess p p' ≤ excess (p.map Prod.fst) u := by
  set f := p.map Prod.fst
  have fst (p : PMF (Y × W)) (y) : p.map Prod.fst y = ∑ w, p (y, w) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, sum_eq_single y (fun b _ h => by simp [h.symm]) (by simp)]; simp
  have cut (y) : f y * min 1 (u y / f y) = min (f y) (u y) := by
    by_cases h : f y = 0
    · simp [h]
    · rw [mul_min, mul_one, ENNReal.mul_div_cancel h (f.apply_ne_top y)]
  let w (z : Y × W) := p z * min 1 (u z.1 / f z.1) + (u z.1 - f z.1) * ind (z.2 = v z.1)
  have row (y) : ∑ x, w (y, x) = u y := by
    simp only [w, sum_add_distrib, ← sum_mul, ← mul_sum, ← fst p y, ind, sum_ite_eq', mem_univ, if_true, mul_one]
    rw [cut, add_comm, min_comm, tsub_add_min]
  have all : ∑ z, w z = 1 := by rw [Fintype.sum_prod_type]; simp only [row]; rw [← tsum_fintype (L := .unconditional _), u.tsum_coe]
  refine ⟨.ofFintype w all, PMF.ext fun y => (fst _ y).trans (row y), fun z hz => ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hz (by simp [w, (PMF.apply_eq_zero_iff p z).2 h.1, ind, h.2])
  · rw [excess, excess, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    refine sum_le_sum fun y _ => ?_
    have : ∑ x, (p (y, x) - p (y, x) * min 1 (u y / f y)) + min (f y) (u y) = f y := by
      rw [← cut, fst p y, sum_mul, ← sum_add_distrib, ← fst p y]
      exact (sum_congr rfl fun x _ => tsub_add_cancel_of_le (mul_le_of_le_one_right' (min_le_left _ _))).trans (fst p y).symm
    refine (sum_le_sum fun x _ => tsub_le_tsub_left le_self_add _).trans (le_of_eq ?_)
    exact (ENNReal.add_left_inj (ne_top_of_le_ne_top (f.apply_ne_top y) (min_le_left _ _))).1 (this.trans tsub_add_min.symm)
end Vrf.Qrom.Rerand
