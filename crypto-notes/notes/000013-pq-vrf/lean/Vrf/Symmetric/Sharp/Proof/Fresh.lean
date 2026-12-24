import Vrf.Symmetric.Ideal.Proof.Gap
/-! # A uniform permutation takes a new entry with chance at least 1/N -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Sharp
open Classical Common Vrf.Core Function Fintype
open scoped ENNReal
variable {X : Type} [Fintype X]

def Fits (L : List (X × X)) (P : Equiv.Perm X) : Prop := ∀ e ∈ L, P e.1 = e.2
/-- The mean of f on the permutations that fit L, times their share. -/
def upon (L : List (X × X)) (f : Equiv.Perm X → ℝ≥0∞) : ℝ≥0∞ := mean (unif (Equiv.Perm X)) fun P => ind (Fits L P) * f P
def wt (L : List (X × X)) : ℝ≥0∞ := upon L fun _ => 1
def New (L : List (X × X)) (e : X × X) : Prop := ∀ x ∈ L, x.1 ≠ e.1 ∧ x.2 ≠ e.2
theorem wt_nil : wt ([] : List (X × X)) = 1 := by simp [wt, upon, Fits]
theorem upon_congr {L : List (X × X)} {f f' : Equiv.Perm X → ℝ≥0∞} (h : ∀ P, Fits L P → f P = f' P) : upon L f = upon L f' :=
  by unfold upon; congr 1; funext P; by_cases c : Fits L P; exacts [by rw [h P c], by rw [ind_neg c, zero_mul, zero_mul]]
theorem upon_sum {L : List (X × X)} (e : X → X × X) (π : Equiv.Perm X → X) (he : ∀ P w, P (e w).1 = (e w).2 ↔ π P = w)
    (f : X → Equiv.Perm X → ℝ≥0∞) : ∑ w, upon (e w :: L) (f w) = upon L fun P => f (π P) P := by
  simp only [upon, ← mean_sum]
  refine congrArg _ (funext fun P => (Finset.sum_eq_single (π P) (fun w _ n => ?_) (by simp)).trans ?_)
  · rw [ind_neg fun h => n ((he P w).1 (h _ List.mem_cons_self)).symm, zero_mul]
  · congr 2; simp [Fits, he]
variable [Nonempty X]
theorem wt_new {L : List (X × X)} {e : X × X} (h : New L e) : wt L ≤ card X * wt (e :: L) := by
  have := upon_sum (L := L) (fun w => (e.1, w)) (· e.1) (fun _ _ => Iff.rfl) fun _ _ => 1
  rw [wt, ← this, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [wt, upon, upon, ← mean_unif_equiv (Equiv.mulLeft (Equiv.swap w e.2)) fun P => ind (Fits (e :: L) P) * 1]
  refine mean_mono _ fun P _ => mul_le_mul_left (ind_mono fun c x hx => ?_) _
  have a : P e.1 = w := c _ List.mem_cons_self
  rcases List.mem_cons.1 hx with rfl | hx
  · simp [a]
  · have b := c x (.tail _ hx)
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, b]
    exact Equiv.swap_apply_of_ne_of_ne (fun q => (h x hx).1 (P.injective (b.trans (q.trans a.symm)))) (h x hx).2
/-- One uniform answer w against the answer of P, where the entry e w is new but for ℓ answers. -/
theorem fresh {L : List (X × X)} (e : X → X × X) (π : Equiv.Perm X → X) (he : ∀ P w, P (e w).1 = (e w).2 ↔ π P = w)
    {ℓ c : ℝ≥0∞} (old : mean (unif X) (fun w => ind (¬ New L (e w))) ≤ ℓ) {I : X → ℝ≥0∞} (hI : ∀ w, I w ≤ 1) {R : X → Equiv.Perm X → ℝ≥0∞}
    (h : ∀ w, wt (e w :: L) * I w ≤ upon (e w :: L) (R w) + wt (e w :: L) * c) :
    wt L * mean (unif X) I ≤ (upon L fun P => R (π P) P) + wt L * (c + ℓ) := by
  have one (w) : wt L * I w ≤ card X * (wt (e w :: L) * I w) + wt L * ind (¬ New L (e w)) := by
    by_cases n : New L (e w)
    · exact le_add_right (by rw [← mul_assoc]; exact mul_le_mul_left (wt_new n) _)
    · exact le_add_left (by rw [ind_pos n]; exact mul_le_mul_right (hI w) _)
  rw [← mean_mul, mul_add, ← add_assoc]
  refine (mean_mono _ fun w _ => one w).trans ?_
  rw [mean_add, mean_mul, mean_mul]
  refine add_le_add ?_ (mul_le_mul_right old _)
  rw [mean_unif, ENNReal.mul_div_cancel (by simp) (by simp), ← upon_sum e π he, show wt L = _ from (upon_sum e π he fun _ _ => 1).symm,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w _ => h w
theorem old_le (L : List (X × X)) (f : X × X → X) : mean (unif X) (fun w => ind (∃ x ∈ L, f x = w)) ≤ L.length / card X :=
  (mean_mono _ fun w _ => Qrom.Modes.ind_list L fun x => f x = w).trans (by
    rw [Qrom.Modes.mean_list _ _ fun x w => ind (f x = w), div_eq_mul_inv]
    exact Qrom.Modes.list_le _ fun x _ => by simp only [eq_comm (a := f x)]; rw [mean_ind_eq, unif_apply])
/-- A list of n uniform blocks. -/
def draws (X : Type) [Fintype X] [Nonempty X] : ℕ → PMF (List X)
  | 0 => .pure []
  | n + 1 => (unif X).bind fun w => (draws X n).map (w :: ·)
theorem draws_length {n} : ∀ ω ∈ (draws X n).support, ω.length = n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    intro ω h
    obtain ⟨w, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨l, hl, e⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [← e, List.length_cons, ih l hl]
end Vrf.Symmetric.Sharp
