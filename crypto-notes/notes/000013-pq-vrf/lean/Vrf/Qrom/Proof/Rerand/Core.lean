import Vrf.Qrom.Proof.Rerand.Tables
import Quantum.Proof.HideTop
/-! # One-way to hiding in additive form, at a host with a state and routines of several calls

The induction is that of `Quantum.Textbook.core`, with the weights of `Quantum.Hiding`. -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Matrix Reset Hiding
open Textbook (M M_op M_shift Leaf layer_step part_eq)
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type} {S : Regs}

theorem core {K L a b a' b' : ℝ≥0∞} (leaf : Leaf S K L a b a' b') (H : Bool → (x : Q) → σ → PMF (R x × σ))
    (val : Bool → σ → Prog Q R S.V → S.V) {bad : σ → Q → Prop} {φ : α × σ → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1)
    (hH : ∀ s x, ¬ bad s x → H true x s = H false x s) (j : Bool) {o ok} (t : Tree S Q R α) :
    ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (s : σ) (c : ℝ), 0 < c → t.Caps o ok q d n →
    t.form (H j) (val j) φ u s + (a * M u + b * M w) ≤
      K * (t.form (H !j) (val !j) φ w s + lost (H false) (val false) bad t (cond j w u) s) + (a' * M u + b' * M w) +
      L * (.ofReal ((c + d) / c * mass (u - w)) + .ofReal (4 * (c + d)) *
        hits (H false) (val false) (fun s f => val true s f ≠ val false s f) t (cond j w u) s) := by
  have far (u w : S.Basis → ℂ) (c : ℝ) (hc : 0 < c) (d : ℕ) (y) : L * M (u - w) ≤ L * (.ofReal ((c + d) / c * mass (u - w)) + y) :=
    mul_le_mul_right (le_add_right (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (mass_nonneg _)
      ((le_div_iff₀ hc).2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))))) _
  induction t with
  | ret y => exact fun u w s c hc _ => (leaf.2 _ (hφ (y, s)) u w).trans (add_le_add (by simp [Tree.form, lost, M]) (far u w c hc _ _))
  | draw p k ih =>
    intro q d n u w s c hc h
    simp only [Tree.form, lost, hits]
    rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
      ← psum_const p (ENNReal.ofReal ((c + d) / c * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u w s c hc (h y hy)
  | ask x k ih =>
    intro q d n u w s c hc h
    by_cases hx : bad s x
    · have top : _ ≤ M u := Quantum.form_le_mass (H j) (val j) h hφ u s
      have low : M (cond j w u) ≤ lost (H false) (val false) bad (.ask x k) (cond j w u) s := by
        simp only [lost, if_pos hx]; exact le_self_add
      cases j
      · have := leaf.2 0 zero_le u w
        simp only [zero_mul, mul_zero, zero_add] at this
        rw [add_assoc]
        exact add_le_add (top.trans ((le_add_left low).trans (le_mul_of_one_le_left' leaf.1)))
          (this.trans (add_le_add_right (far u w c hc _ _) _))
      · have := leaf.2 1 le_rfl u w
        simp only [one_mul] at this
        exact (add_le_add_left top _).trans (this.trans (add_le_add (add_le_add_left
          (mul_le_mul_right (le_add_left low) _) _) (far u w c hc _ _)))
    · have e1 : H j x s = H false x s := by cases j <;> simp [hH s x hx]
      have e2 : H (!j) x s = H false x s := by cases j <;> simp [hH s x hx]
      simp only [Tree.form, lost, hits, if_neg hx, zero_add, e1, e2]
      set p := H false x s
      rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
        ← psum_const p (ENNReal.ofReal ((c + d) / c * mass (u - w)))]
      simp only [← wsum_add, ← wsum_mul]
      exact wsum_le fun r _ => ih _ u w _ c hc (h.2 _)
  | act m op k ih =>
    intro q d n u w s c hc h
    have hs (i) : op i *ᵥ cond j w u = cond j (op i *ᵥ w) (op i *ᵥ u) := by cases j <;> rfl
    simp only [Tree.form, lost, hits, hs]
    rw [Puncture.ofReal_op h.1 (by positivity) u, ← M_op h.1 u, ← M_op h.1 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ s c hc (h.2 i)
  | layer l f k ih =>
    intro q d n u w s c hc h
    have key := ih (shift l (fun x => val j s (f x)) u) (shift l (fun x => val (!j) s (f x)) w) s (c + 1) (by linarith) h.2.2.2
    have hs : cond j (shift l (fun x => val (!j) s (f x)) w) (shift l (fun x => val j s (f x)) u) =
        shift l (fun x => val false s (f x)) (cond j w u) := by cases j <;> rfl
    have hd : c + 1 + ((d - 1 : ℕ) : ℝ) = c + d := by rw [Nat.cast_sub h.2.2.1]; push_cast; ring
    rw [hs, hd, M_shift, M_shift] at key
    refine key.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    rw [hits, mul_add (ENNReal.ofReal (4 * (c + d))), ← add_assoc]
    refine add_le_add_left ((layer_step l _ _ (fun x => val true s (f x)) u w (cond j w u)
      (fun y => ∃ i ∈ l, val true s (f (y i)) ≠ val false s (f (y i))) (fun z hz i hi => ?_) hc (by positivity) ?_).trans
      (add_le_add_right (mul_le_mul_right ?_ _) _)) _
    · have := not_not.1 fun r => hz ⟨i, hi, r⟩
      cases j <;> simp [this]
    · cases j <;> simp only [cond, Bool.not_true, Bool.not_false, shift_sub] <;> abel
    · rw [part_eq]
      simp only [Hiding.part]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun z _ => by split_ifs <;> positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      convert part_exists_le l (fun x => val true s (f x) ≠ val false s (f x)) (cond j w u)
end Vrf.Qrom.Rerand
