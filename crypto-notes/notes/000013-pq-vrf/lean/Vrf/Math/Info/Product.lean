import Vrf.Math.Info.KL
/-! # Product spaces: redrawing coordinates, exchangeability and the tensorisation of entropy -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Math.Info
open Finset Real LowerBounds.Entropy
open scoped Classical

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, Fintype (Y i)] {w : (i : ι) → Y i → ℝ}

/-- Independent coordinates. -/
def piW (w : (i : ι) → Y i → ℝ) (x : (i : ι) → Y i) : ℝ := ∏ i, w i (x i)
/-- The mean over independent coordinates. -/
def ex (w : (i : ι) → Y i → ℝ) (f : ((i : ι) → Y i) → ℝ) : ℝ := ∑ x, piW w x * f x
/-- The mean of f at x with the coordinates in s drawn afresh. -/
def part (w : (i : ι) → Y i → ℝ) (s : Finset ι) (f : ((i : ι) → Y i) → ℝ) (x : (i : ι) → Y i) : ℝ :=
  ex w fun z => f (s.piecewise z x)

theorem isProb_piW (hw : ∀ i, IsProb (w i)) : IsProb (piW w) :=
  ⟨fun x => prod_nonneg fun i _ => (hw i).nonneg _, by
    simp only [piW]; rw [← Fintype.prod_sum]; simp [(hw _).sum_one]⟩
variable {f g : ((i : ι) → Y i) → ℝ} {s t : Finset ι}
theorem ex_mono (hw : ∀ i, IsProb (w i)) (h : ∀ x, f x ≤ g x) : ex w f ≤ ex w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ((isProb_piW hw).nonneg x)
theorem ex_const (hw : ∀ i, IsProb (w i)) (c : ℝ) : ex w (fun _ => c) = c := by
  rw [ex, ← sum_mul, (isProb_piW hw).sum_one, one_mul]
theorem ex_nonneg (hw : ∀ i, IsProb (w i)) (h : ∀ x, 0 ≤ f x) : 0 ≤ ex w f := (ex_const hw 0).ge.trans (ex_mono hw h)
theorem ex_le (hw : ∀ i, IsProb (w i)) {c : ℝ} (h : ∀ x, f x ≤ c) : ex w f ≤ c := (ex_mono hw h).trans (ex_const hw c).le
theorem ex_add : ex w (fun x => f x + g x) = ex w f + ex w g := by simp [ex, mul_add, sum_add_distrib]
theorem ex_sub : ex w (fun x => f x - g x) = ex w f - ex w g := by simp [ex, mul_sub, sum_sub_distrib]
theorem ex_mul_left (c : ℝ) : ex w (fun x => c * f x) = c * ex w f := by
  simp only [ex, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem ex_mul_right (c : ℝ) : ex w (fun x => f x * c) = ex w f * c := by simp only [mul_comm _ c, ex_mul_left]
theorem ex_sum {κ : Type*} (S : Finset κ) (F : κ → ((i : ι) → Y i) → ℝ) :
    ex w (fun x => ∑ k ∈ S, F k x) = ∑ k ∈ S, ex w (F k) := by simp only [ex, mul_sum]; rw [sum_comm]
theorem ex_comm (F : ((i : ι) → Y i) → ((i : ι) → Y i) → ℝ) :
    ex w (fun x => ex w (F x)) = ex w fun z => ex w fun x => F x z := by
  simp only [ex, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem ex_ite (E : ((i : ι) → Y i) → Prop) : ex w (fun x => if E x then 1 else 0) = prob (piW w) E := by
  simp [ex, prob]

/-- Two independent vectors may trade their coordinates in s. -/
theorem ex_swap (s : Finset ι) (F : ((i : ι) → Y i) → ((i : ι) → Y i) → ℝ) :
    ex w (fun x => ex w (F x)) = ex w fun x => ex w fun z => F (s.piecewise z x) (s.piecewise x z) := by
  let Ψ : ((i : ι) → Y i) × ((i : ι) → Y i) → ((i : ι) → Y i) × ((i : ι) → Y i) :=
    fun p => (s.piecewise p.2 p.1, s.piecewise p.1 p.2)
  have hΨ : Function.Involutive Ψ := by
    rintro ⟨x, z⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases h : i ∈ s <;> simp [Ψ, piecewise, h]
  simp only [ex, mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hΨ.toPerm]
  refine sum_congr rfl fun p _ => ?_
  have : piW w (s.piecewise p.2 p.1) * piW w (s.piecewise p.1 p.2) = piW w p.1 * piW w p.2 := by
    simp only [piW, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [piecewise, h, mul_comm]
  simp only [Function.Involutive.coe_toPerm, Ψ, ← mul_assoc, this]
/-- **Exchangeability.** A vector, and the vector with its coordinates in s drawn afresh. -/
theorem ex_exchange (s : Finset ι) (F : ((i : ι) → Y i) → ((i : ι) → Y i) → ℝ) :
    ex w (fun x => ex w fun z => F x (s.piecewise z x)) = ex w fun x => ex w fun z => F (s.piecewise z x) x := by
  rw [ex_swap s fun x z => F x (s.piecewise z x)]
  congr 1; funext x; congr 1; funext z; congr 1
  funext i; by_cases h : i ∈ s <;> simp [piecewise, h]
theorem ex_part (hw : ∀ i, IsProb (w i)) (s : Finset ι) : ex w (part w s f) = ex w f := by
  have := ex_exchange (w := w) s fun x _ => f x
  simp only [ex_const hw] at this; exact this.symm
theorem part_congr {x x' : (i : ι) → Y i} (h : ∀ i ∉ s, x i = x' i) : part w s f x = part w s f x' := by
  unfold part; congr 1; funext z; congr 1; funext i; by_cases hi : i ∈ s <;> simp [piecewise, hi, h]
theorem part_piecewise (h : t ⊆ s) (z x : (i : ι) → Y i) : part w s f (t.piecewise z x) = part w s f x :=
  part_congr fun _ hi => piecewise_eq_of_notMem _ _ _ fun hs => hi (h hs)
theorem part_empty (hw : ∀ i, IsProb (w i)) : part w ∅ f = f := by funext x; simp [part, ex_const hw]
theorem part_univ (x : (i : ι) → Y i) : part w univ f x = ex w f := by simp [part]
theorem part_part (hw : ∀ i, IsProb (w i)) (s t : Finset ι) : part w s (part w t f) = part w (s ∪ t) f := by
  funext x
  have := ex_swap (w := w) t fun z _ => f ((s ∪ t).piecewise z x)
  rw [part, part, ← ex_const hw (ex w _)]
  simp only [ex_const hw] at this ⊢
  rw [this]; unfold part
  congr 1; funext z; congr 1; funext z'; congr 1
  funext i; by_cases h : i ∈ t <;> by_cases h' : i ∈ s <;> simp [piecewise, h, h']
theorem part_mono (hw : ∀ i, IsProb (w i)) (h : ∀ x, f x ≤ g x) (x : (i : ι) → Y i) : part w s f x ≤ part w s g x :=
  ex_mono hw fun _ => h _
theorem part_nonneg (hw : ∀ i, IsProb (w i)) (h : ∀ x, 0 ≤ f x) (x : (i : ι) → Y i) : 0 ≤ part w s f x :=
  ex_nonneg hw fun _ => h _
/-- A factor that does not read the coordinates in s comes out of the mean over them. -/
theorem ex_mul_part (hw : ∀ i, IsProb (w i)) (hg : ∀ z x, g (s.piecewise z x) = g x) :
    ex w (fun x => f x * g x) = ex w fun x => part w s f x * g x := by
  rw [← ex_part hw s]; congr 1; funext x; simp only [part, hg, ex_mul_right]
theorem part_pos (hw : ∀ i, IsProb (w i)) (hf : ∀ x, 0 ≤ f x) {x : (i : ι) → Y i} (hx : 0 < piW w x * f x) :
    0 < part w s f x := by
  refine hx.trans_le ?_
  have := single_le_sum (f := fun z => piW w z * f (s.piecewise z x))
    (fun z _ => mul_nonneg ((isProb_piW hw).nonneg z) (hf _)) (mem_univ x)
  rwa [piecewise_same] at this

/-- For the indicator f of a set, the mean over the lines in the directions s of α log (1/α), where α is the measure
of the set on the line. -/
def ent (w : (i : ι) → Y i → ℝ) (s : Finset ι) (f : ((i : ι) → Y i) → ℝ) : ℝ := ex w fun x => f x * -log (part w s f x)

private theorem log_step (hw : ∀ i, IsProb (w i)) (hf : ∀ x, 0 ≤ f x) (a r : ((i : ι) → Y i) → ℝ)
    (h : ∀ x, 0 < piW w x * f x → 0 < r x ∧ a x = log (r x)) (hr : ex w (fun x => f x * r x) ≤ ex w f) :
    ex w (fun x => f x * a x) ≤ 0 := by
  refine le_trans (sum_le_sum fun x _ => ?_ : _ ≤ ∑ x, (piW w x * (f x * r x) - piW w x * f x))
    (by rw [sum_sub_distrib]; exact sub_nonpos.2 hr)
  rcases (mul_nonneg ((isProb_piW hw).nonneg x) (hf x)).eq_or_lt with h0 | h0
  · simp [← mul_assoc, ← h0]
  · have := log_le_sub_one_of_pos (h x h0).1
    simp only [(h x h0).2, ← mul_assoc]; nlinarith
private theorem mul_div_le {a b : ℝ} (hb : 0 ≤ b) : a * (b / a) ≤ b := by
  by_cases h : a = 0
  · simp [h, hb]
  · rw [mul_div_cancel₀ _ h]

/-- Concavity: longer lines have the larger mean. -/
theorem ent_mono (hw : ∀ i, IsProb (w i)) (hf : ∀ x, 0 ≤ f x) (h : t ⊆ s) : ent w t f ≤ ent w s f := by
  have := log_step hw hf (fun x => log (part w s f x) - log (part w t f x)) (fun x => part w s f x / part w t f x)
    (fun x hx => ⟨div_pos (part_pos hw hf hx) (part_pos hw hf hx),
      (log_div (part_pos hw hf hx).ne' (part_pos hw hf hx).ne').symm⟩) (by
      rw [ex_mul_part hw (s := t) fun z x => by rw [part_piecewise h, part_piecewise subset_rfl], ← ex_part (f := f) hw s]
      exact ex_mono hw fun x => mul_div_le (part_nonneg hw hf x))
  rw [ent, ent, ← sub_nonpos, ← ex_sub]
  exact le_of_eq_of_le (by congr 1; funext x; ring) this
theorem ent_univ : ent w univ f = negMulLog (ex w f) := by
  simp only [ent, part_univ, ex_mul_right, negMulLog]; ring
theorem ent_empty (hw : ∀ i, IsProb (w i)) (hf : ∀ x, f x = 0 ∨ f x = 1) : ent w ∅ f = 0 := by
  rw [ent, part_empty hw, ← ex_const hw 0]; congr 1; funext x; rcases hf x with h | h <;> simp [h]

/-- **Tensorisation of entropy**, for the indicator of a set and two sets of directions. -/
theorem ent_union_le (hw : ∀ i, IsProb (w i)) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ent w (s ∪ t) f ≤ ent w s f + ent w t f := by
  have f0 : ∀ x, 0 ≤ f x := fun x => by rcases hf x with h | h <;> simp [h]
  have := log_step hw f0 (fun x => log (part w s f x) + log (part w t f x) - log (part w (s ∪ t) f x))
    (fun x => part w s f x * part w t f x / part w (s ∪ t) f x)
    (fun x hx => by
      have := part_pos (s := s) hw f0 hx
      have := part_pos (s := t) hw f0 hx
      have := part_pos (s := s ∪ t) hw f0 hx
      exact ⟨by positivity, by rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]⟩) (by
      calc _ ≤ ex w fun x => part w s f x * (part w t f x / part w (s ∪ t) f x) := ex_mono hw fun x => by
            have := div_nonneg (part_nonneg (s := t) hw f0 x) (part_nonneg (s := s ∪ t) hw f0 x)
            have := mul_nonneg (part_nonneg (s := s) hw f0 x) this
            rw [mul_div_assoc]; rcases hf x with h | h <;> simp [h, this]
        _ = ex w fun x => part w (s ∪ t) f x * (part w t f x / part w (s ∪ t) f x) := by
            rw [ex_mul_part hw (s := t) fun z x => by rw [part_piecewise subset_rfl, part_piecewise subset_union_right],
              part_part hw, union_comm]
        _ ≤ ex w (part w t f) := ex_mono hw fun x => mul_div_le (part_nonneg hw f0 x)
        _ = _ := ex_part hw t)
  rw [ent, ent, ent, ← ex_add, ← sub_nonpos, ← ex_sub]
  exact le_of_eq_of_le (by congr 1; funext x; ring) this
/-- **Tensorisation of entropy** over groups of directions. -/
theorem ent_biUnion_le {κ : Type*} (hw : ∀ i, IsProb (w i)) (hf : ∀ x, f x = 0 ∨ f x = 1) (S : Finset κ)
    (G : κ → Finset ι) : ent w (S.biUnion G) f ≤ ∑ k ∈ S, ent w (G k) f := by
  induction S using Finset.induction_on with
  | empty => simp [ent_empty hw hf]
  | insert k S hk ih =>
    rw [biUnion_insert, sum_insert hk]
    exact (ent_union_le hw hf).trans (add_le_add le_rfl ih)

end Vrf.Math.Info
