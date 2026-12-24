import Quantum.Proof.BaseMean
import Quantum.Proof.ReprogramCoreBase
import Common.Tools.Mean
/-! # Norms of vectors and the move of a quadratic form between two vectors -/
noncomputable section
namespace Vrf.Qrom.Keyed
open Classical Common Quantum Quantum.Form Matrix
open scoped ENNReal
variable {Q α σ ι : Type} {R : Q → Type} {S : Regs}

/-- The squared norm in the extended reals. -/
def nm (ψ : S.Basis → ℂ) : ℝ≥0∞ := .ofReal (mass ψ)
/-- The weight of one basis state. -/
def sq1 (ψ : S.Basis → ℂ) (z : S.Basis) : ℝ≥0∞ := .ofReal (‖ψ z‖ ^ 2)
theorem nm_eq (ψ : S.Basis → ℂ) : nm ψ = ∑ z, sq1 ψ z := ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
theorem nm_ne_top (ψ : S.Basis → ℂ) : nm ψ ≠ ∞ := ENNReal.ofReal_ne_top
@[simp] theorem nm_zero : nm (0 : S.Basis → ℂ) = 0 := by simp [nm]
theorem nm_comm (x y : S.Basis → ℂ) : nm (x - y) = nm (y - x) := congrArg ENNReal.ofReal (mass_sub_comm x y)
@[simp] theorem nm_shift (l v) (x : S.Basis → ℂ) : nm (shift l v x) = nm x := congrArg ENNReal.ofReal (mass_shift l v x)
theorem nm_op [Fintype ι] {op : ι → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (x : S.Basis → ℂ) :
    ∑ i, nm (op i *ᵥ x) = nm x := by
  unfold nm; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _, sum_mass_op h]
/-- The four sides of a quadrilateral bound its diagonals. -/
theorem nm_four (a b c d : S.Basis → ℂ) : nm (d - a) + nm (c - b) ≤ nm (b - a) + nm (d - b) + (nm (c - a) + nm (d - c)) := by
  unfold nm
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;>
    try first | exact mass_nonneg _ | exact add_nonneg (mass_nonneg _) (mass_nonneg _)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold mass
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [Pi.sub_apply, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg ((a z).re - (b z).re - (c z).re + (d z).re), sq_nonneg ((a z).im - (b z).im - (c z).im + (d z).im)]

/-- The weight on the slots of `l` whose inputs meet `D`, slot by slot. -/
def hit (l : Finset (Fin S.K)) (D : S.X → Prop) (ψ : S.Basis → ℂ) : ℝ≥0∞ := ∑ i ∈ l, ∑ z, ind (D (z.1 i)) * sq1 ψ z
/-- Two layers add to the distance of two vectors at most twice their weights where the layers differ. -/
theorem nm_layers (l : Finset (Fin S.K)) (v v' : S.X → S.V) (x y : S.Basis → ℂ) :
    nm (shift l v x - shift l v' y) ≤ nm (x - y) + 2 * hit l (fun a => v a ≠ v' a) x + 2 * hit l (fun a => v a ≠ v' a) y := by
  let H (ψ : S.Basis → ℂ) (z : S.Basis) : ℝ≥0∞ := ∑ i ∈ l, ind (v (z.1 i) ≠ v' (z.1 i)) * sq1 ψ z
  have e (u : S.X → S.V) (ψ) : hit l (fun a => v a ≠ v' a) ψ = ∑ z, H ψ (shiftPerm l u z) := by
    rw [Equiv.sum_comp (shiftPerm l u) (H ψ)]; exact Finset.sum_comm
  rw [e v x, e v' y, ← nm_shift l v (x - y), nm_eq, nm_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : ∀ i ∈ l, v (z.1 i) = v' (z.1 i)
  · refine le_trans (le_of_eq ?_) (le_self_add.trans le_self_add)
    simp only [sq1, shift_sub, Pi.sub_apply, shift_apply_congr l v y hz]
  · push Not at hz
    obtain ⟨i, hi, hh⟩ := hz
    have k (ψ) (u : S.X → S.V) : sq1 ψ (shiftPerm l u z) ≤ H ψ (shiftPerm l u z) :=
      le_trans (by rw [show (shiftPerm l u z).1 = z.1 from rfl, ind, if_pos hh, one_mul])
        (Finset.single_le_sum (f := fun i => ind (v ((shiftPerm l u z).1 i) ≠ v' ((shiftPerm l u z).1 i)) * sq1 ψ (shiftPerm l u z))
          (fun _ _ => zero_le) hi)
    rw [add_assoc]
    refine le_trans ?_ (le_add_left (add_le_add (mul_le_mul_right (k x v) 2) (mul_le_mul_right (k y v') 2)))
    simp only [sq1, Pi.sub_apply, shift_eq, Function.comp]
    generalize x (shiftPerm l v z) = a; generalize y (shiftPerm l v' z) = b
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
/-- If each input is hit with mean weight at most `μ`, the slots are hit with at most `μ` for each slot. -/
theorem hit_le (l : Finset (Fin S.K)) (ψ : S.Basis → ℂ) (L : (ι → ℝ≥0∞) → ℝ≥0∞) (D : ι → S.X → Prop) (μ : ℝ≥0∞)
    (sum : ∀ {κ : Type} (s : Finset κ) (f : κ → ι → ℝ≥0∞), L (fun a => ∑ k ∈ s, f k a) = ∑ k ∈ s, L (f k))
    (mul : ∀ f c, L (fun a => f a * c) = L f * c) (h : ∀ x, L (fun a => ind (D a x)) ≤ μ) :
    L (fun a => hit l (D a) ψ) ≤ l.card * μ * nm ψ := by
  unfold hit
  rw [sum, nm_eq, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => by rw [mul]; exact mul_le_mul_left (h _) _

/-- The price of moving from `x` to `y`. -/
def price (T c : ℝ≥0∞) (x y : S.Basis → ℂ) : ℝ≥0∞ := T * (nm x + nm y) + 2 * c * nm (x - y)
def Tilt (S : Regs) (T c : ℝ≥0∞) : Prop := ∀ x y : S.Basis → ℂ, nm x ≤ nm y + price T c x y
theorem tilt {t : ℝ} (ht : 0 < t) : Tilt S (.ofReal t) (.ofReal (1 / (4 * t))) := fun x y => by
  have a := mass_nonneg x; have b := mass_nonneg y; have c := mass_nonneg (x - y)
  unfold price nm
  rw [← ENNReal.ofReal_add a b, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add b (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Reset.mass_signed x y ht
  rw [show 2 * (1 / (4 * t)) = 1 / (2 * t) by field_simp; norm_num]; linarith
theorem price_comm (T c) (x y : S.Basis → ℂ) : price T c x y = price T c y x := by rw [price, price, add_comm (nm x), nm_comm]
theorem mean_signed (p : PMF ι) {A B : ι → ℝ≥0∞} {u v : ℝ≥0∞} (h : ∀ i ∈ p.support, 2 * A i + u ≤ 2 * B i + v) :
    2 * (∑' i, p i * A i) + u ≤ 2 * (∑' i, p i * B i) + v := by
  have := Common.mean_mono p h
  rwa [mean_add_const, mean_add_const, Common.mean_mul, Common.mean_mul] at this
theorem form_signed {T c} (hT : Tilt S T c) (h : (x : Q) → σ → PMF (R x × σ)) (val) (φ : α × σ → ℝ≥0∞)
    (hφ : ∀ r, φ r = 0 ∨ φ r = 1) {o ok} (t : Tree S Q R α) : ∀ {q d n}, t.Caps o ok q d n → ∀ x y s,
    2 * t.form h val φ x s + nm y ≤ 2 * t.form h val φ y s + (nm x + price T c x y) := by
  induction t with
  | ret a =>
    intro _ _ _ _ x y s
    simp only [Tree.form]
    rcases hφ (a, s) with e | e <;> rw [e]
    · simpa [price_comm T c x] using hT y x
    · have := hT x y
      simp only [one_mul]
      calc 2 * nm x + nm y = nm x + (nm x + nm y) := by ring
        _ ≤ (nm y + price T c x y) + (nm x + nm y) := add_le_add_left this _
        _ = 2 * nm y + (nm x + price T c x y) := by ring
  | draw p k ih => exact fun hc x y s => mean_signed p fun b hb => ih b (hc b hb) x y s
  | ask z k ih => exact fun hc x y s => mean_signed _ fun r _ => ih r.1 (hc.2 _) x y r.2
  | act m op k ih =>
    intro _ _ _ hc x y s
    have := Finset.sum_le_sum (s := Finset.univ) fun o _ => ih o (hc.2 o) (op o *ᵥ x) (op o *ᵥ y) s
    simp only [price, Finset.sum_add_distrib, ← Finset.mul_sum, ← mulVec_sub, nm_op hc.1] at this
    exact this
  | layer l f k ih =>
    intro _ _ _ hc x y s
    have := ih hc.2.2.2 (shift l (fun a => val s (f a)) x) (shift l (fun a => val s (f a)) y) s
    rw [price, ← shift_sub] at this
    simp only [nm_shift] at this
    exact this
theorem halve {A B E u : ℝ≥0∞} (hu : u ≠ ∞) (h : 2 * A + u ≤ 2 * B + (u + 2 * E)) : A ≤ B + E := by
  rw [add_comm u, ← add_assoc, ← mul_add] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 ((ENNReal.add_le_add_iff_right hu).1 h)
end Vrf.Qrom.Keyed
