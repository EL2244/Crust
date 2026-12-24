import Vrf.Lattice.Proof.Rate.Cuts.Bound
import Vrf.Lattice.Proof.Rate.Cuts.Loop
/-! # Means of the charges of one call, and of the calls at one place -/
noncomputable section
namespace Vrf.Lattice.Rate.CutSums
open Classical Common Vrf.Math Vrf.Streams Finset
variable {v n t R : ℕ}

theorem sum_far (n : ℕ) (F : ℕ → ℝ) : ∑ s ∈ range (2 * n), F (far n s) = 2 * ∑ r ∈ range n, F r := by
  rw [two_mul, sum_range_add, two_mul, ← sum_range_reflect (fun r => F (far n (n + r)))]
  congr 1 <;> refine sum_congr rfl fun s hs => ?_ <;> rw [mem_range] at hs <;> congr 1 <;> unfold far <;> split_ifs <;> omega
/-- A function below lo + wt·[push] + κ·[the mask is large], where the weights end or are at most κ from R on. -/
theorem ex_le_total (hv : 0 < v) (hR : R < n) {f : ℤ × ℤ → ℝ} (hf : Bdd f) {lo wt : ℕ → ℕ} {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c)
    (h : ∀ s < 2 * n, ∀ a, c * f (4 * s, a) ≤ lo (far n s) + wt (far n s) * I (Push n s a) + κ * I (4 * n ≤ |a|))
    (late : ∀ r, R ≤ r → lo r = 0 ∧ wt r ≤ κ) :
    ex (both ((interval 0 (2 * n - 1)).map (4 * ·)) (gauss √v)) f ≤ (total v lo wt R / n + 2 * κ * Y v (4 * R + 1)) / c := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have y : Y v (4 * n) ≤ Y v (4 * R + 1) := Y_anti (by omega)
  have one (s : ℕ) (hs : s < 2 * n) : c * ex (gauss √v) (fun a => f (4 * s, a)) ≤
      (lo (far n s) + wt (far n s) * X v (4 * far n s + 1)) + κ * Y v (4 * R + 1) := by
    have p : (ex (gauss √v) fun a => I (Push n s a)) = X v (4 * far n s + 1) := by
      unfold Push; split_ifs
      · rfl
      · exact X_neg hv _
    rw [← ex_mul_left]
    refine (ex_mono _ ((Bdd.const c).mul (hf.comp _)) (by exact bdd) fun a _ => h s hs a).trans ?_
    rw [ex_add _ (by exact bdd) (by exact bdd), ex_affine _ (by exact bdd), ex_mul_left, p]
    gcongr; exact y
  have rest : ∑ r ∈ range n, (lo r + wt r * X v (4 * r + 1)) ≤ total v lo wt R + n * (κ * Y v (4 * R + 1)) := by
    rw [total, ← sum_range_add_sum_Ico _ hR.le, add_le_add_iff_left]
    refine (sum_le_card_nsmul _ _ (κ * Y v (4 * R + 1)) fun r hr => ?_).trans ?_
    · obtain ⟨a, b⟩ := late r (mem_Ico.1 hr).1
      rw [a, Nat.cast_zero, zero_add]
      exact mul_le_mul b ((X_anti (by have := (mem_Ico.1 hr).1; omega)).trans (X_le_Y _)) (X_nonneg _) hκ
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by simp) (mul_nonneg hκ ((X_nonneg _).trans (X_le_Y _)))
  have e : ex (both ((interval 0 (2 * n - 1)).map (4 * ·)) (gauss √v)) f =
      (∑ s ∈ range (2 * n), ex (gauss √v) fun a => f (4 * s, a)) / (2 * n) := by
    obtain ⟨C, hC⟩ := hf
    have b : Bdd fun x : ℤ => ex ((gauss √v).map (x, ·)) f := ⟨C, fun _ => abs_ex_le _ hC⟩
    rw [both, ex_bind _ _ ⟨C, hC⟩, ex_map _ _ b, interval, ex_map' _ _ (b.comp _), ex_fintype]
    simp only [ex_map _ _ ⟨C, hC⟩, unif_apply, zero_add, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun s => (((2 * n - 1 + 1 : ℕ) : ENNReal)⁻¹).toReal * ex (gauss √v) fun a => f (4 * s, a)),
      show 2 * n - 1 + 1 = 2 * n by omega, ← mul_sum, div_eq_inv_mul]
    simp
  rw [e, le_div_iff₀' hc, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_sum]
  refine (sum_le_sum fun s hs => one s (mem_range.1 hs)).trans ?_
  rw [sum_add_distrib, sum_far n fun r => lo r + wt r * X v (4 * r + 1), sum_const, card_range, nsmul_eq_mul]
  have : (total v lo wt R / n + 2 * κ * Y v (4 * R + 1)) * (2 * n) = 2 * total v lo wt R + 4 * n * (κ * Y v (4 * R + 1)) := by
    field_simp; ring
  push_cast; linarith

variable {M : Masked} {d : Fin (M.ℓ + 1)}
theorem hintCost_bounds (δ : ℕ) (W u a : ℤ) : 0 ≤ hintCost δ W u a ∧ hintCost δ W u a ≤ 16 := by
  unfold hintCost; split_ifs with b
  · refine ⟨(cost_le b _).1, (cost_le b _).2.trans ?_⟩
    obtain ⟨-, -, p, q, -⟩ := lists _ b
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by split_ifs <;> omega)
  · norm_num
theorem charge_nonneg (x : ℤ × ℤ) : 0 ≤ charge M d x := Real.iSup_nonneg fun _ => (hintCost_bounds ..).1
theorem bdd_charge : Bdd (charge M d) :=
  ⟨16, fun x => by rw [abs_of_nonneg (charge_nonneg x)]; exact ciSup_le fun _ => (hintCost_bounds ..).2⟩
theorem bdd_pow (e : ℕ) : Bdd fun x => charge M d x ^ e :=
  let ⟨C, h⟩ := bdd_charge (M := M) (d := d); ⟨C ^ e, fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h x) e⟩
variable {P : Params}
theorem callLaw_eq (hW : M.width d = 8 * n) (hv : P.var * M.Λ = v) :
    callLaw P M d = both ((interval 0 (2 * n - 1)).map (4 * ·)) (gauss √v) := by
  rw [callLaw, maskLaw, hW, ← hv, Nat.cast_mul, show (8 * n : ℤ).toNat / 4 = 2 * n by omega]
theorem charge_le (hW : M.width d = 8 * n) (hδ : M.step = 4 * t) (hv : P.var * M.Λ = v) (v0 : 0 < v) (t0 : 0 < t) (h1 : 32 * t ≤ R)
    (hR : R < n) {e : ℕ} (he : e ≠ 0) :
    ex (callLaw P M d) (fun x => charge M d x ^ e) ≤ total v (lo t e) (wt t e) R / n / (2 ^ 16) ^ e := by
  have := ex_le_total v0 hR (bdd_pow (M := M) (d := d) e) (lo := lo t e) (wt := wt t e) le_rfl (c := (2 ^ 16) ^ e) (by positivity)
    (fun s hs a => ?_) fun r hr => ?_
  · rw [callLaw_eq hW hv]; simpa using this
  · have c : charge M d (4 * s, a) ≤ _ := ciSup_le fun j => by rw [hW, hδ]; exact (hintCost_le hs j.2).2
    rw [le_div_iff₀' (by positivity)] at c
    have c' := pow_le_pow_left₀ (mul_nonneg (by positivity) (charge_nonneg _)) c e
    rw [mul_pow] at c'
    refine c'.trans ?_
    unfold lo wt
    split_ifs with b p
    · rw [I_pos p, Nat.cast_sub (Nat.pow_le_pow_left (lists _ b).2.2.1 e)]; simp
    · rw [I_neg p]; simp
    · simp [he]
  · have : ¬ r / t < 32 := by rw [Nat.div_lt_iff_lt_mul t0]; omega
    simp [lo, wt, this]
theorem lost_le (hW : M.width d = 8 * n) (hδ : M.step = 4 * t) (hv : P.var * M.Λ = v) (v0 : 0 < v) (hR : R < n) :
    Core.mass (callLaw P M d) {x | Lost M d x} ≤ total v (fun _ => 0) (beyond t) R / n + 2 * Y v (4 * R + 1) := by
  have := ex_le_total v0 hR (Bdd.ind (Lost M d)) (lo := fun _ => 0) (wt := beyond t) zero_le_one one_pos (fun s hs a => ?_) fun r _ => ?_
  · rw [callLaw_eq hW hv]; rw [← chance_eq] at this; simpa [Bounds.chance, Core.mass] using this
  · by_cases l : Lost M d (4 * s, a)
    · obtain ⟨j, hj⟩ := id l
      rw [hW, hδ] at hj
      have i1 := I_nonneg (Push n s a)
      have i2 := I_nonneg (4 * n ≤ |a|)
      rw [I_pos l]
      rcases lost_cases hs j.2 hj with ⟨b, p⟩ | y
      · simp only [beyond, if_neg (not_lt.2 b), I_pos p]; simpa using i2
      · rw [I_pos y]; simp; positivity
    · rw [I_neg l]
      have i1 := I_nonneg (Push n s a)
      have i2 := I_nonneg (4 * n ≤ |a|)
      simp; positivity
  · unfold beyond; split_ifs <;> simp

theorem sum_calls {n' : ℕ} (h1 : M.q / M.B = 8 * n) (h2 : M.B ^ M.ℓ = 8 * n') {F : Fin (M.ℓ + 1) → ℝ} {G : ℕ → ℝ}
    (h : ∀ d k, (k = n ∨ k = n') → M.width d = 8 * k → F d ≤ G k) : ∑ d, F d ≤ M.ℓ * G n + G n' := by
  rw [Fin.sum_univ_castSucc]
  refine add_le_add ((sum_le_card_nsmul _ _ (G n) fun d _ => h _ n (.inl rfl) ?_).trans (by simp)) (h _ n' (.inr rfl) ?_)
  · simp [Masked.width, -Int.natCast_ediv, h1]
  · simp only [Masked.width, Fin.val_last, lt_irrefl, if_false]; exact_mod_cast h2
/-- The three sums of a layer, from three runs of the recurrence. -/
theorem cuts_of (v t n n' R a A₁ A₂ A₀ : ℕ) {m s f : ℚ}
    (h : (M.q / M.B = 8 * n ∧ M.B ^ M.ℓ = 8 * n' ∧ M.step = 4 * t ∧ P.var * M.Λ = v ∧ 0 < v ∧ 0 < t ∧ 32 * t ≤ R ∧ R < n ∧ R < n') ∧
      (check v a (lo t 1) (wt t 1) R A₁ = true ∧ check v a (lo t 2) (wt t 2) R A₂ = true ∧ check v a (fun _ => 0) (beyond t) R A₀ = true) ∧
      (M.ℓ / n + 1 / n') * A₁ / 2 ^ 32 ≤ m ∧ (M.ℓ / n + 1 / n') * A₂ / 2 ^ 48 ≤ s ∧
      (M.ℓ / n + 1 / n') * A₀ / 2 ^ 16 + (M.ℓ + 1) / 2 ^ 42 ≤ f) : Cuts P M m s f := by
  obtain ⟨⟨h1, h2, hδ, hv, v0, t0, hR, hn, hn'⟩, ⟨c1, c2, c0⟩, b1, b2, b0⟩ := h
  have b1 := (Rat.cast_le (K := ℝ)).2 b1; have b2 := (Rat.cast_le (K := ℝ)).2 b2; have b0 := (Rat.cast_le (K := ℝ)).2 b0
  push_cast at b1 b2 b0
  have k (k : ℕ) (hk : k = n ∨ k = n') : R < k := by rcases hk with rfl | rfl <;> assumption
  refine ⟨(sum_calls h1 h2 (G := fun k => A₁ / 2 ^ 16 / k / (2 ^ 16) ^ 1) fun d j hj hW => ?_).trans (le_of_eq_of_le (by ring) b1),
    (sum_calls h1 h2 (G := fun k => A₂ / 2 ^ 16 / k / (2 ^ 16) ^ 2) fun d j hj hW => ?_).trans (le_of_eq_of_le (by ring) b2),
    (sum_calls h1 h2 (G := fun k => A₀ / 2 ^ 16 / k + 2 * (1 / 2 ^ 43)) fun d j hj hW => ?_).trans (le_of_eq_of_le (by ring) b0)⟩
  · have := charge_le hW hδ hv v0 t0 hR (k j hj) one_ne_zero
    simp only [pow_one] at this ⊢
    exact this.trans (by gcongr; exact (of_check v0 c1).1)
  · exact (charge_le hW hδ hv v0 t0 hR (k j hj) two_ne_zero).trans (by gcongr; exact (of_check v0 c2).1)
  · exact (lost_le hW hδ hv v0 (k j hj)).trans (by gcongr; exacts [(of_check v0 c0).1, (of_check v0 c0).2])
end Vrf.Lattice.Rate.CutSums
