import Majority.SensitivityMoment.MixedFaces
import Majority.SensitivityMoment.Inequalities

/-!
# The weighted score is subadditive

Lemma 6.2. An AND gate gains score only at the tops of mixed faces, and it has a surplus wherever one of its inputs is 0
and hides the sensitivity of the other. The surplus is divided among the mixed faces, and each face gets what its top
needs.
-/

namespace Majority.Moment
open Finset Real

variable {ι : Type} [DecidableEq ι]

/-- Weights on the cube that fall by no more than the factor `θ` in one step. -/
structure SlowlyVarying (θ : ℝ) (w : (ι → Bool) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  step : ∀ x i, θ * w (flipAt i x) ≤ w x

variable [Fintype ι] {δ θ : ℝ} {w : (ι → Bool) → ℝ} {f g : BoolFn ι}

/-- Ψ(f), the sum of s_f^q with the weights `w`. -/
noncomputable def weightedScore (q : ℝ) (w : (ι → Bool) → ℝ) (f : BoolFn ι) : ℝ := ∑ x, w x * (sensitivity f x : ℝ) ^ q

/-! ## Step 1: surplus and deficit at a point -/

/-- Where `g` is 0, the gate does not see the private variables of `f`. -/
noncomputable def surplus (δ : ℝ) (f g : BoolFn ι) (x : ι → Bool) : ℝ :=
  if g x = false then (#(privateTo f g x) : ℝ) ^ (2 + δ) else 0

/-- Where both functions are 1, there is a mixed face for each pair of private variables. -/
noncomputable def deficit (δ : ℝ) (f g : BoolFn ι) (x : ι → Bool) : ℝ :=
  if f x = true ∧ g x = true then #(privateTo f g x) * #(privateTo g f x) * need δ (sensitivity f x) (sensitivity g x) else 0

/-- The three sensitivities, in terms of the private variables and the number `m` of common ones. -/
private theorem count_sensitive (f g : BoolFn ι) (x : ι → Bool) : ∃ m : ℕ,
    sensitivity f x = #(privateTo f g x) + m ∧ sensitivity g x = #(privateTo g f x) + m ∧
    sensitivity (fun x => f x && g x) x ≤ (g x).toNat * #(privateTo f g x) + (f x).toNat * #(privateTo g f x) + m := by
  refine ⟨#{i | f (flipAt i x) ≠ f x ∧ g (flipAt i x) ≠ g x}, ?_⟩
  simp only [sensitivity, privateTo, card_filter, mul_sum, ← sum_add_distrib]
  refine ⟨sum_congr rfl fun i _ => ?_, sum_congr rfl fun i _ => ?_, sum_le_sum fun i _ => ?_⟩ <;>
    by_cases f x <;> by_cases g x <;> by_cases f (flipAt i x) <;> by_cases g (flipAt i x) <;> simp [*]

theorem slack_ge (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f g : BoolFn ι) (x : ι → Bool) :
    (sensitivity (fun x => f x && g x) x : ℝ) ^ (2 + δ) + (surplus δ f g x + surplus δ g f x) ≤
      (sensitivity f x : ℝ) ^ (2 + δ) + (sensitivity g x : ℝ) ^ (2 + δ) + deficit δ f g x := by
  obtain ⟨m, hf, hg, le⟩ := count_sensitive f g x
  refine (add_le_add (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 le) (by linarith)) le_rfl).trans ?_
  simp only [surplus, deficit, hf, hg]
  generalize #(privateTo f g x) = a, #(privateTo g f x) = b
  have superadditive (a : ℕ) := add_rpow_le_rpow_add (p := 2 + δ) a.cast_nonneg m.cast_nonneg (by linarith)
  have top := deficit_le h0 h1 a.cast_nonneg b.cast_nonneg m.cast_nonneg
  cases f x <;> cases g x <;> simp <;> linarith [superadditive a, superadditive b, rpow_nonneg m.cast_nonneg (2 + δ)]

/-! ## Step 2: dividing the surplus -/

/-- A point divides its weighted surplus equally among its private variables. -/
noncomputable def allotment (δ : ℝ) (w : (ι → Bool) → ℝ) (f g : BoolFn ι) (x : ι → Bool) : ℝ :=
  w x * (#(privateTo f g x) : ℝ) ^ (1 + δ)

/-- The edge from a bottom `z` in the direction `i` collects the allotments of its two ends, and divides them equally
among its mixed faces. -/
noncomputable def share (δ : ℝ) (w : (ι → Bool) → ℝ) (f g : BoolFn ι) (z : ι → Bool) (i : ι) : ℝ :=
  (allotment δ w f g z + allotment δ w f g (flipAt i z)) / #(privateTo g f z)

/-- An edge on which `f` changes and `g` is 0 has exactly one end where `f` is 0. -/
private theorem sum_edges (e : (ι → Bool) → ℝ) :
    (∑ z, if f z = false ∧ g z = false then ∑ i ∈ privateTo f g z, (e z + e (flipAt i z)) else 0) =
      ∑ x, if g x = false then ∑ _i ∈ privateTo f g x, e x else 0 := by
  simp only [privateTo, sum_filter, ite_sum_zero]
  rw [sum_comm]
  refine (sum_congr rfl fun i _ => ?_).trans sum_comm
  let upper (x : ι → Bool) : ℝ := if f x = true ∧ g x = false ∧ f (flipAt i x) = false ∧ g (flipAt i x) = false then e x else 0
  refine add_right_cancel (b := ∑ x, upper x) ?_
  conv_rhs => rw [← sum_flipAt i upper]
  simp only [← sum_add_distrib, upper, flipAt_flipAt]
  refine sum_congr rfl fun x _ => ?_
  cases f x <;> cases g x <;> cases f (flipAt i x) <;> cases g (flipAt i x) <;> simp

/-- **Inequality (6.3).** The faces get no more than there is. -/
theorem shares_le_surplus (h0 : 0 ≤ δ) (hw : ∀ x, 0 ≤ w x) (hf : Monotone f) (hg : Monotone g) :
    faceSum f g (fun z i _ => share δ w f g z i) ≤ ∑ x, w x * surplus δ f g x := by
  have nonneg (x) : 0 ≤ allotment δ w f g x := mul_nonneg (hw x) (by positivity)
  rw [faceSum_by_bottom hf hg]
  refine (sum_le_sum fun z _ => ?_).trans
    ((sum_edges (f := f) (g := g) (allotment δ w f g)).trans (sum_congr rfl fun x _ => ?_)).le
  · split_ifs
    · refine sum_le_sum fun i _ => ?_
      rw [sum_const, nsmul_eq_mul, share, mul_div_left_comm]
      exact mul_le_of_le_one_right (add_nonneg (nonneg _) (nonneg _)) (div_self_le_one _)
    · rfl
  · rw [sum_const, nsmul_eq_mul, surplus, allotment, show 2 + δ = 1 + (1 + δ) by ring,
      rpow_one_add' (y := 1 + δ) (Nat.cast_nonneg _) (by positivity)]
    split_ifs <;> ring

/-! ## Step 3: each face gets enough -/

variable {z : ι → Bool} {i j : ι}

private theorem Mixed.share_ge (m : Mixed f g z i j) (h : Admissible δ θ) (hw : SlowlyVarying θ w) (hf : Monotone f)
    (hg : Monotone g) :
    θ ^ 2 * w (flipAt j (flipAt i z)) *
        (((#(privateTo f g z) : ℝ) ^ (1 + δ) + (sensitivity f (flipAt j (flipAt i z)) : ℝ) ^ (1 + δ)) / #(privateTo g f z)) ≤
      share δ w f g z i := by
  have two_steps : θ ^ 2 * w (flipAt j (flipAt i z)) ≤ θ * w (flipAt i z) := by
    rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hw.step _ j) h.θ_pos.le
  rw [← mul_div_assoc, mul_add]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (two_steps.trans (hw.step z i)) (by positivity)
  · exact mul_le_mul (two_steps.trans (mul_le_of_le_one_left (hw.nonneg _) h.θ_le_one))
      (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (m.sensitivity_top_le hf hg)) (by linarith [h.half_le]))
      (by positivity) (hw.nonneg _)

private theorem Mixed.counts_pos (m : Mixed f g z i j) :
    0 < (sensitivity f (flipAt j (flipAt i z)) : ℝ) ∧ 0 < (#(privateTo f g z) : ℝ) :=
  ⟨Nat.cast_pos.2 (card_pos.2 ⟨i, by rw [mem_filter, m.top.1, flipAt_comm i j]; simp [m.right]⟩),
    Nat.cast_pos.2 (card_pos.2 ⟨i, by simp [mem_privateTo, m.bottom, m.left]⟩)⟩

theorem Mixed.need_le_shares (m : Mixed f g z i j) (h : Admissible δ θ) (hw : SlowlyVarying θ w) (hf : Monotone f)
    (hg : Monotone g) :
    let top := flipAt j (flipAt i z)
    w top * need δ (sensitivity f top) (sensitivity g top) ≤ share δ w f g z i + share δ w g f z j := by
  have left := m.share_ge h hw hf hg
  have right := m.symm.share_ge h hw hg hf
  have enough := h.need_le m.counts_pos.1 m.symm.counts_pos.1 m.counts_pos.2 m.symm.counts_pos.2
  rw [flipAt_comm i j] at right enough
  exact (mul_le_mul_of_nonneg_left enough (hw.nonneg _)).trans (le_of_eq_of_le (by ring) (add_le_add left right))

/-! ## The two gates -/

/-- **Lemma 6.2,** for AND. -/
theorem weightedScore_and_le (h : Admissible δ θ) (hw : SlowlyVarying θ w) (hf : Monotone f) (hg : Monotone g) :
    weightedScore (2 + δ) w (fun x => f x && g x) ≤ weightedScore (2 + δ) w f + weightedScore (2 + δ) w g := by
  have h0 : 0 ≤ δ := by linarith [h.half_le]
  let needs (x : ι → Bool) : ℝ := w x * need δ (sensitivity f x) (sensitivity g x)
  have covered := calc ∑ x, w x * deficit δ f g x
    _ = faceSum f g fun z i j => needs (flipAt j (flipAt i z)) := by
      rw [faceSum_by_top hf hg]
      refine sum_congr rfl fun x _ => ?_
      simp only [deficit, needs, sum_const, nsmul_eq_mul]
      split_ifs <;> ring
    _ ≤ faceSum f g fun z i j => share δ w f g z i + share δ w g f z j :=
      faceSum_mono fun _ _ _ m => m.need_le_shares h hw hf hg
    _ ≤ ∑ x, w x * surplus δ f g x + ∑ x, w x * surplus δ g f x :=
      faceSum_add_swap.trans_le (add_le_add (shares_le_surplus h0 hw.nonneg hf hg) (shares_le_surplus h0 hw.nonneg hg hf))
  have pointwise := sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_left (slack_ge h0 h.le_one f g x) (hw.nonneg x)
  simp only [mul_add, sum_add_distrib] at pointwise
  unfold weightedScore
  linarith

/-- **Lemma 6.2,** for OR, by passing to the dual functions. -/
theorem weightedScore_or_le (h : Admissible δ θ) (hw : SlowlyVarying θ w) (hf : Monotone f) (hg : Monotone g) :
    weightedScore (2 + δ) w (fun x => f x || g x) ≤ weightedScore (2 + δ) w f + weightedScore (2 + δ) w g := by
  have compl_flipAt (i) (x : ι → Bool) : (flipAt i x)ᶜ = flipAt i xᶜ := funext fun j => by by_cases e : j = i <;> simp [e]
  have monotone {f : BoolFn ι} (hf : Monotone f) : Monotone fun x => !f xᶜ := (compl_anti.comp_monotone hf).comp compl_anti
  have dual (f : BoolFn ι) : weightedScore (2 + δ) w f = weightedScore (2 + δ) (fun x => w xᶜ) fun x => !f xᶜ :=
    (compl_bijective.sum_comp _).symm.trans (sum_congr rfl fun x _ => by simp [sensitivity, compl_flipAt])
  rw [dual f, dual g, dual]
  simp only [Bool.not_or]
  exact weightedScore_and_le h ⟨fun _ => hw.nonneg _, fun x i => compl_flipAt i x ▸ hw.step _ i⟩ (monotone hf) (monotone hg)

end Majority.Moment
