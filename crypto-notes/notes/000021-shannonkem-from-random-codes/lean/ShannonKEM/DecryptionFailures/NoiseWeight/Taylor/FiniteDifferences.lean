import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Recursion
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.Recursion
/-! This file defines the iterated finite difference `d V ψ`, taken at the zero string, of a
function `ψ` on bit strings along a list `V` of coordinates. It also defines the correction `Ex c ψ`
that one position contributes, compared with the case of secret vectors with disjoint supports. The
main result, `place`, bounds `d V (Ex c ψ)` from above in terms of upper bounds on the differences
of `ψ` and `-ψ`, provided that `V` has no repetitions and `c` has at most five ones outside `V`. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open Classical Counting Basic NoiseLaw
variable {l : ℕ} {α : Fin l} {c : Fin l → Bit} {V : List (Fin l)} {ψ : (Fin l → Bit) → ℚ} {W W' : ℕ → ℚ}
/-- The sum of two strings of noise bits. -/
def pl (a b : Fin l → Bit) : Fin l → Bit := fun i => a i + b i
/-- The function `ψ` after the bits `c` are flipped. -/
def sh (c : Fin l → Bit) (ψ : (Fin l → Bit) → ℚ) : (Fin l → Bit) → ℚ := fun σ => ψ (pl σ c)
/-- The iterated difference of `ψ` along the coordinates `V`, at the zero string. -/
def d : List (Fin l) → ((Fin l → Bit) → ℚ) → ℚ
  | [], ψ => ψ fun _ => 0
  | α :: V, ψ => d V (sh (unit α) ψ) - d V ψ
theorem sh_sh (a b : Fin l → Bit) : sh a (sh b ψ) = sh (pl a b) ψ := funext fun _ => congrArg ψ (funext fun _ => add_assoc ..)
theorem pl_comm (a b : Fin l → Bit) : pl a b = pl b a := funext fun _ => add_comm ..
theorem sh_zero (h : ∀ i, c i = 0) : sh c ψ = ψ := funext fun _ => congrArg ψ (funext fun i => by rw [pl, h, add_zero])
theorem d_sum {ι : Type} [Fintype ι] : ∀ (V : List (Fin l)) (f : ι → (Fin l → Bit) → ℚ), (d V fun σ => ∑ x, f x σ) = ∑ x, d V (f x)
  | [], _ => rfl
  | α :: V, f => (congr (congrArg _ (d_sum V fun x => sh (unit α) (f x))) (d_sum V f)).trans (Finset.sum_sub_distrib ..).symm
/-- Differences are linear. -/
theorem d_lin (a : ℚ) : ∀ (V : List (Fin l)) (f g : (Fin l → Bit) → ℚ), (d V fun σ => a * f σ + g σ) = a * d V f + d V g
  | [], _, _ => rfl
  | α :: V, f, g => (congr (congrArg _ (d_lin a V (sh (unit α) f) (sh (unit α) g))) (d_lin a V f g)).trans (by rw [d, d]; keep; lin)
theorem d_add (f g : (Fin l → Bit) → ℚ) : (d V fun σ => f σ + g σ) = d V f + d V g := by simpa only [Rat.one_mul] using d_lin 1 V f g
theorem d_zero : (d V fun _ => 0) = 0 := by have := d_add (V := V) (fun _ => 0) fun _ => 0; rw [Rat.add_zero] at this; keep this; lin
theorem d_mul (a : ℚ) (f : (Fin l → Bit) → ℚ) : (d V fun σ => a * f σ) = a * d V f := by simpa only [Rat.add_zero, d_zero] using d_lin a V f fun _ => 0
theorem d_sub (f g : (Fin l → Bit) → ℚ) : (d V fun σ => f σ - g σ) = d V f - d V g := by
  rw [show (fun σ => f σ - g σ) = fun σ => -1 * g σ + f σ from funext fun σ => by keep; lin, d_lin]; keep; lin
/-- Flipping a coordinate of `V` changes the sign of the difference. -/
theorem d_in : ∀ (V : List (Fin l)) ψ, α ∈ V → d V (sh (unit α) ψ) = -d V ψ
  | β :: V, ψ, h => by
    rw [d, d, sh_sh]
    rcases List.mem_cons.1 h with rfl | q
    · rw [sh_zero (c := pl _ _) fun _ => CharTwo.add_self_eq_zero _]; keep; lin
    · rw [pl_comm, ← sh_sh, d_in V _ q, d_in V _ q]; keep; lin
/-- One more one in `c` adds one term to a sum over its ones. -/
theorem grow (h : c α = 0) (g : Fin l → ℚ) : (∑ i, ind (pl (unit α) c i = 1) * g i) = g α + ∑ i, ind (c i = 1) * g i := by
  rw [show g α = ∑ i, if i = α then g α else 0 from ((Fintype.sum_eq_single (f := (fun i => if i = α then g α else 0)) α fun _ q => ite_eq_right q).trans (ite_eq_left rfl)).symm, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun i => ?_
  by_cases q : i = α <;> simp only [pl, unit, q, ite_true, ite_false]
  · rw [h, ind_pos (by decide), ind_neg (by decide)]; keep; lin
  · rw [Rat.zero_add, zero_add]
theorem wt_grow (h : c α = 0) : wt (pl (unit α) c) = wt c + 1 := by
  have := grow h fun _ => 1
  simp only [Rat.mul_one, ← cn_eq] at this
  exact Rat.natCast_inj.1 (this.trans ((Rat.add_comm ..).trans (Nat.cast_succ _).symm))
/-- A string of positive weight is a lighter string with one more one. -/
theorem peel {m : ℕ} (h : wt c = m + 1) : ∃ α c', c' α = 0 ∧ c = pl (unit α) c' ∧ wt c' = m ∧ c α = 1 ∧ ∀ i, c' i = 1 → c i = 1 ∧ i ≠ α := by
  obtain ⟨α, q⟩ : ∃ α, c α = 1 := byContradiction fun z => by rw [show wt c = 0 from Rat.natCast_inj.1 ((cn_eq _).trans (Fintype.sum_eq_zero _ fun x => ind_neg fun y => z ⟨x, y⟩))] at h; omega
  have a : pl (unit α) c α = 0 := by simp only [pl, unit, ite_true, q]; rfl
  have b : c = pl (unit α) (pl (unit α) c) := funext fun i => (by decide : ∀ x y : Bit, y = x + (x + y)) _ _
  have e := wt_grow a
  refine ⟨α, _, a, b, by rw [← b] at e; omega, q, fun i z => ?_⟩
  have y : i ≠ α := fun y => by rw [y, a] at z; exact absurd z (by decide)
  exact ⟨by simpa only [pl, unit, y, ite_false, zero_add] using z, y⟩
/-- Flipping `k` coordinates of `V` multiplies the difference by `(-1) ^ k`. -/
theorem inside : ∀ k (c : Fin l → Bit), wt c = k → (∀ i, c i = 1 → i ∈ V) → d V (sh c ψ) = if k % 2 = 0 then d V ψ else -d V ψ
  | 0, _, h, _ => by rw [sh_zero (wt_zero h)]; rfl
  | k + 1, _, h, m => by
    obtain ⟨α, c, -, rfl, w, a, b⟩ := peel h
    rw [← sh_sh, d_in _ _ (m α a), inside k c w fun i q => m i (b i q).1]
    by_cases q : k % 2 = 0
    · rw [ite_eq_left q, ite_eq_right (by omega)]
    · rw [ite_eq_right q, ite_eq_left (by omega), Rat.neg_neg]
/-- For every `k ≤ p`, the difference of `ψ` along any `u + k` distinct coordinates is at most
`W k`. -/
def Up (ψ : (Fin l → Bit) → ℚ) (W : ℕ → ℚ) (u p : ℕ) : Prop := ∀ k, k ≤ p → ∀ V : List (Fin l), V.Nodup → V.length = u + k → d V ψ ≤ W k
/-- The terms of first order, for flips outside `V`, are at most `W 1` each. -/
theorem near (n : V.Nodup) (m : ∀ i, c i = 1 → i ∉ V) (h : Up ψ W V.length (wt c)) : (∑ i, ind (c i = 1) * d (i :: V) ψ) ≤ wt c * W 1 := by
  rw [wt, cn_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases q : c i = 1
  · exact mul_le_mul_of_nonneg_left (h 1 (cn_pos (p := fun i => c i = 1) q) _ (List.nodup_cons.2 ⟨m i q, n⟩) rfl) (ind_nonneg _)
  · rw [ind_neg q, Rat.zero_mul, Rat.zero_mul]
/-- Newton's expansion for at most five flips outside `V`. The terms of order 0 and 1 are kept, and
`far` bounds the others. -/
theorem outside : ∀ p (c : Fin l → Bit) (V : List (Fin l)) W, wt c = p → p ≤ 5 → V.Nodup → (∀ i, c i = 1 → i ∉ V) → Up ψ W V.length p →
    d V (sh c ψ) ≤ d V ψ + (∑ i, ind (c i = 1) * d (i :: V) ψ) + far W p
  | 0, _, _, _, h, _, _, _, _ => by
    rw [sh_zero (wt_zero h), Fintype.sum_eq_zero _ fun i => by rw [wt_zero h, ind_neg (by decide), Rat.zero_mul]]
    simp only [far, Nat.choose, Rat.natCast_ofNat]; keep; lin
  | p + 1, _, V, W, h, p5, n, m, z => by
    obtain ⟨α, c, e, rfl, w, a, b⟩ := peel h
    have n' := List.nodup_cons.2 ⟨m α a, n⟩
    have m' : ∀ i, c i = 1 → i ∉ α :: V := fun i q r => (List.mem_cons.1 r).elim (b i q).2 (m i (b i q).1)
    have z' : Up ψ (fun k => W (k + 1)) (α :: V).length p := fun k q X r s => z (k + 1) (by omega) X r (by rw [s, List.length_cons]; omega)
    have x1 := outside p c V W w (by omega) n (fun i q => m i (b i q).1) fun k q => z k (by omega)
    have x2 := outside p c _ _ w (by omega) n' m' z'
    have x3 := near n' m' (w ▸ z')
    have x4 := cast_choose_succ p 0
    rw [grow e, ← sh_sh]
    rw [show d (α :: V) (sh c ψ) = d V (sh (unit α) (sh c ψ)) - d V (sh c ψ) from rfl] at x2
    simp only [far, Nat.choose, Rat.natCast_add, Nat.choose_eq_zero_of_lt (n := p) (k := 5) (by omega), Nat.choose_zero_right, Rat.natCast_ofNat, w, Nat.reduceAdd, Rat.zero_add, Rat.mul_one, Rat.one_mul] at x1 x2 x3 x4 ⊢
    rw [x4]
    generalize (∑ i, ind (c i = 1) * d (i :: α :: V) ψ) = y1 at *; generalize (∑ i, ind (c i = 1) * d (i :: V) ψ) = y2 at *
    keep x1 x2 x3; lin
/-- This is the correction that one position adds to the case of secret vectors with disjoint
supports, where `c` indicates which vectors have a one in that position. -/
def Ex (c : Fin l → Bit) (ψ : (Fin l → Bit) → ℚ) : (Fin l → Bit) → ℚ := fun σ => sh c ψ σ - ψ σ - (∑ i, ind (c i = 1) * (sh (unit i) ψ σ - ψ σ))
/-- The correction of one position is at most `spot`, if `p` vectors outside `V` and `k` inside have
a one there. -/
theorem place {p k : ℕ} (n : V.Nodup) (hp : (cn fun i => ¬ i ∈ V ∧ c i = 1) = p) (hk : (cn fun i => i ∈ V ∧ c i = 1) = k) (p5 : p ≤ 5)
    (h : Up ψ W V.length 5) (h' : Up (fun σ => -1 * ψ σ) W' V.length 5) : d V (Ex c ψ) ≤ spot W W' p k := by
  let c0 : Fin l → Bit := fun i => if i ∈ V then 0 else c i
  have m0 (i) : c0 i = 1 ↔ ¬ i ∈ V ∧ c i = 1 := by by_cases q : i ∈ V <;> simp [c0, q]
  have m1 (i) : pl c c0 i = 1 ↔ i ∈ V ∧ c i = 1 := by by_cases q : i ∈ V <;> simp [pl, c0, q, CharTwo.add_self_eq_zero]
  have w0 : wt c0 = p := (cn_congr m0).trans hp
  have e1 := inside (ψ := sh c0 ψ) k _ ((cn_congr m1).trans hk) fun i q => ((m1 i).1 q).1
  rw [sh_sh, show pl (pl c c0) c0 = c from funext fun i => (by decide : ∀ x y : Bit, x + y + y = x) _ _] at e1
  have e2 : d V (Ex c ψ) = d V (sh c ψ) - d V ψ - (-2 * d V ψ * k + ∑ i, ind (c0 i = 1) * d (i :: V) ψ) := by
    rw [← hk, cn_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (d_sub _ _).trans (congr (congrArg _ (d_sub _ _)) ((d_sum V _).trans (Fintype.sum_congr _ _ fun i => ?_)))
    rw [d_mul, d_sub, ind_congr (m0 i), ind_and, ind_and, ind_not, d]
    by_cases q : i ∈ V
    · rw [d_in _ _ q, ind_pos q]; generalize ind _ = y; keep; lin
    · rw [ind_neg q]; generalize ind _ = y; keep; lin
  have x0 := h 0 (by omega) V n rfl
  have o (i) (q : c0 i = 1) := ((m0 i).1 q).1
  rw [e2, e1, spot]
  split
  · have x1 := outside p c0 V W w0 p5 n o fun k q => h k (by omega)
    have x2 := mul_le_mul_of_nonneg_left x0 (Rat.natCast_nonneg (a := k))
    generalize (∑ i, ind (c0 i = 1) * d (i :: V) ψ) = y at *
    keep x1 x2; lin
  · have x1 := outside p c0 V W' w0 p5 n o fun k q => h' k (by omega)
    have x3 := near n o fun k q => h' k (by omega)
    have x2 := mul_le_mul_of_nonneg_left x0 (show (0 : ℚ) ≤ k - 1 by have : ((1 : ℕ) : ℚ) ≤ k := Rat.natCast_le_natCast.2 (by omega); rw [Rat.natCast_ofNat] at this; keep this; lin)
    rw [show d V (sh c0 fun σ => -1 * ψ σ) = -1 * d V (sh c0 ψ) from d_mul _ _] at x1
    simp only [d_mul, show ∀ a b : ℚ, a * (-1 * b) = -1 * (a * b) from fun _ _ => by keep; lin, ← Finset.mul_sum, w0] at x1 x3
    generalize (∑ i, ind (c0 i = 1) * d (i :: V) ψ) = y at *
    keep x1 x2 x3; lin
end ShannonKEM.Slots.Taylor
