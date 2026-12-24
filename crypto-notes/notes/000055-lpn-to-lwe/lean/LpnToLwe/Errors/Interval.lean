import LpnToLwe.Errors.Deconvolution

/-!
# Making a rare error uniform on an interval

Add the error to a random offset in the interval `{0, …, Δ - 1}`, with the sign that points towards the middle. The sum
then never leaves the interval, and for a suitable law of the offset it is uniform there.
-/

noncomputable section
namespace LpnToLwe
open Finset

variable {Q Δ R : ℕ} [NeZero Q] [NeZero Δ] {β : ℝ} {χ : Law (ZMod Q)}

variable (Q Δ) in
/-- The uniform law on `{0, …, Δ - 1}`. -/
def interval : Law (ZMod Q) := law fun w : Fin Δ => (w.val : ZMod Q)

/-- The sign that points from `z` to the middle of the interval. -/
def inward (Δ : ℕ) (z : ZMod Q) : ZMod Q := if 2 * z.val < Δ then 1 else -1

omit [NeZero Q] [NeZero Δ] in
theorem inward_mul_self (z : ZMod Q) : inward Δ z * inward Δ z = 1 := by unfold inward; split_ifs <;> simp

theorem mass_interval (hΔ : Δ ≤ Q) (x : ZMod Q) : (interval Q Δ).mass x = if x.val < Δ then 1 / (Δ : ℝ) else 0 := by
  have hit (w : Fin Δ) : (w.val : ZMod Q) = x ↔ w.val = x.val := by
    rw [← (ZMod.val_injective Q).eq_iff, ZMod.val_cast_of_lt (w.2.trans_le hΔ)]
  simp only [interval, Law.mass_def, pr_law, hit]
  split_ifs with h
  · simpa [Fin.ext_iff] using pr_unif_eq (⟨x.val, h⟩ : Fin Δ)
  · exact Law.pr_eq_zero _ fun w => by omega

/-- A short step towards the middle stays in the interval. -/
theorem mass_interval_le (hΔ : Δ ≤ Q) (z : ZMod Q) {e : ZMod Q} (he : 2 * e.val ≤ Δ) :
    (interval Q Δ).mass z ≤ (interval Q Δ).mass (z + inward Δ z * e) := by
  rw [mass_interval hΔ z]
  split_ifs with hz
  · rw [mass_interval hΔ, ite_eq_left]
    unfold inward
    split_ifs
    · rw [one_mul]; have := ZMod.val_add_le z e; omega
    · rw [neg_one_mul, ← sub_eq_add_neg, ZMod.val_sub (by omega)]; omega
  · exact Law.mass_nonneg _ _

/-- **Lemma 11.4**, with `t` terms of the geometric series in place of the fixed point. -/
theorem RareError.exists_offset (h : RareError R β χ) (hβ : 3 * β ≤ 1 / 2) (hR : 2 * R ≤ Δ) (hΔ : Δ ≤ Q) (t : ℕ) :
    ∃ offset : Law (ZMod Q), Close ((3 * β) ^ t) (interval Q Δ) (offset.bind fun z => χ.map (z + inward Δ z * ·)) := by
  have β0 := h.nonneg
  let D := interval Q Δ
  let K (z : ZMod Q) := χ.map (z + inward Δ z * ·)
  -- For each error, a point can be reached from two others.
  have step {f : ZMod Q → ℝ} {B : ℝ} (B0 : 0 ≤ B) (hf : ∀ x, |f x| ≤ B * D.mass x) (x) :
      |defect K f x| ≤ β * (3 * (B * D.mass x)) := by
    refine h.abs_defect_le (move := fun z e => z + inward Δ z * e) (by simp) fun e he => (abs_sub _ _).trans ?_
    have nonneg := mul_nonneg B0 (D.mass_nonneg x)
    have sources : univ.filter (fun z => z + inward Δ z * e = x) ⊆ {x - e, x + e} := fun z hz => by
      rw [← (mem_filter.1 hz).2, inward]
      split_ifs <;> simp
    have each : ∀ z ∈ univ.filter fun z => z + inward Δ z * e = x, |f z| ≤ B * D.mass x := fun z hz =>
      (hf z).trans (mul_le_mul_of_nonneg_left ((mem_filter.1 hz).2 ▸ mass_interval_le hΔ z (by omega)) B0)
    have := (abs_sum_le_sum_abs _ _).trans <| (sum_le_card_nsmul _ _ _ each).trans <|
      nsmul_le_nsmul_left nonneg ((card_le_card sources).trans card_le_two)
    rw [sum_filter, two_nsmul] at this
    linarith [hf x]
  have terms (i : ℕ) : ∀ x, |(defect K)^[i] D.mass x| ≤ (3 * β) ^ i * D.mass x := by
    induction i with
    | zero => simp [abs_of_nonneg (D.mass_nonneg _)]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun x => (step (by positivity) ih x).trans_eq (by ring)
  refine (exists_bind_close K D (r := fun _ => 0) (t := t) (fun _ => le_rfl) sum_const_zero (by positivity) hβ
    fun i _ x => (terms _ x).trans ?_).imp fun _ close => close.mono (by simp)
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [D.mass_nonneg x]) (by positivity)

end LpnToLwe
